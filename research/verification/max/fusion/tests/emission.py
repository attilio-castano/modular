"""Follow a checked MAP candidate to CPU Mojo text, stopping before JIT.

The downstream checks here are diagnostics. They add no rules to the
kernel and never authorize a transformation.
"""

from __future__ import annotations

import re
import shutil
import subprocess
from hashlib import sha256
from pathlib import Path

from live import check
from map_compiler import FUSE, LOCAL, controls, optimizer_env


def _emit(
    tool: str, checker: Path | None, before: bytes, request: bytes
) -> subprocess.CompletedProcess[bytes]:
    """Restore builtin primitives after checking the compact graph."""
    env = optimizer_env()
    flags = [FUSE]
    if checker:
        sources = ",".join(request.decode("ascii").split())
        flags = [
            "--map-checked-reduction-fusion",
            f"--map-fusion-checker={checker}",
            f"--map-fusion-request={sources}",
        ]
    return subprocess.run(
        [
            tool,
            LOCAL,
            "--mlir-disable-threading",
            *flags,
            "--mogg-import-packages",
            "--map-outline-structured-kernel-bodies",
            "--map-to-mogg",
            "--mogg-pipeline",
            "--mogg-to-mgp",
            "--mgp-pipeline=dump-mojo-text=true",
            "-",
            "-o",
            "-",
        ],
        input=before,
        env=env,
        capture_output=True,
        timeout=120,
    )


def _diagnose(
    source: bytes,
    model: bytes,
    *,
    inputs: bytes,
    outputs: bytes,
    wrong_field: bool,
) -> None:
    """Pin the displayed cast, two CPU dispatches and actual output tuple."""
    check(
        source.startswith(b"import builtin_primitives.primitives\n"),
        "missing CPU source",
    )
    casts = re.findall(
        rb"Cast\.elementwise\[out_dtype = DType.int64\]\(\w+\.(acc_\w+)\.slice",
        source,
    )
    expected = [b"acc_indices"] + ([b"acc_values"] if wrong_field else [])
    check(casts == expected, "emitted field selection changed")
    args = re.findall(
        rb"mogg\.compiled\.call @__reduce_arg_max_cast\w*_async\(%arg(\d+),",
        model,
    )
    check(
        len(args) == 2 and b"".join(args) == inputs, "different CPU arguments"
    )
    check(
        model.count(b"mef.output %arg0, ") == 1
        and b"mef.output %arg0, " + outputs + b" : !mef.chain" in model,
        "different CPU result tuple",
    )


def _store(folder: Path, source: bytes, model: bytes) -> dict[str, str]:
    """Retain only the model excerpt, omitting megabytes of declarations."""
    start = model.index(b"  mgp.model @narrow ")
    end = model.index(b"\n  }\n", start) + 5
    (folder / "generated.mojo.txt").write_bytes(source)
    (folder / "model.txt").write_bytes(model[start:end])
    return {
        "mojo_sha256": sha256(source).hexdigest(),
        "full_ir_sha256": sha256(model).hexdigest(),
    }


def exercise(
    tool: str, checker: Path, captured: Path, destination: Path
) -> dict[str, dict[str, str]]:
    """Check the emitted evidence and ordinary source in the same invocation."""
    destination.mkdir()
    records = {}
    for name, inputs, outputs in (
        ("f32", b"45", b"%3, %6, %3"),
        ("si32", b"45", b"%3, %6, %3"),
        ("si32-sources", b"54", b"%6, %3, %6"),
        ("si32-new-request", b"45", b"%3, %6, %6"),
    ):
        folder = destination / name
        shutil.copytree(captured / name, folder)
        before = (folder / "before.mlir").read_bytes()
        request = (folder / "caller.request").read_bytes()
        plain = _emit(tool, None, before, request)
        checked = _emit(tool, checker, before, request)
        markers = (
            b"VF3_GRAPH "
            + (folder / "projection.graph").read_bytes()
            + b"VF3_PROOF "
            + (folder / "evidence.proof").read_bytes()
        )
        check(
            plain.returncode == checked.returncode == 0
            and plain.stdout == checked.stdout
            and checked.stderr == markers + plain.stderr,
            f"{name} pre-JIT drift {checked.stderr[-240:]!r}",
        )
        _diagnose(
            plain.stderr,
            plain.stdout,
            inputs=inputs,
            outputs=outputs,
            wrong_field=False,
        )
        records[name] = _store(
            folder, checked.stderr[len(markers) :], checked.stdout
        )

    # A different graph can reuse exactly the same generated kernel.
    integer = [
        values for name, values in records.items() if name.startswith("si32")
    ]
    check(
        len({v["mojo_sha256"] for v in integer}) == 1
        and len({v["full_ir_sha256"] for v in integer}) == 3,
        "expected common kernel source and distinct downstream graphs",
    )

    normal = captured / "si32"
    q = (normal / "caller.request").read_bytes()
    (bad,) = [
        old
        for key, old, _ in controls(
            "si32",
            (normal / "before.mlir").read_bytes(),
            (normal / "after.mlir").read_bytes(),
        )
        if key == "both-score"
    ]
    ordinary = _emit(tool, None, bad, q)
    check(ordinary.returncode == 0, "expected the type-correct control to emit")
    _diagnose(
        ordinary.stderr,
        ordinary.stdout,
        inputs=b"45",
        outputs=b"%3, %6, %3",
        wrong_field=True,
    )
    negative = destination / "ordinary-only-score-control"
    negative.mkdir()
    records[negative.name] = _store(negative, ordinary.stderr, ordinary.stdout)
    for key, old in (
        ("both-score", bad),
        (
            "si32-both-wrong",
            (captured / "si32-new-request/before.mlir").read_bytes(),
        ),
    ):
        stopped = _emit(tool, checker, old, q)
        check(
            stopped.returncode == 1
            and not stopped.stdout
            and b"checked reduction fusion refused: replay refused"
            in stopped.stderr
            and b"VF3_PROOF " not in stopped.stderr
            and stopped.stderr.count(b"VF3_REFUTATION ") == 2
            and b"import builtin_primitives" not in stopped.stderr,
            key + " reached CPU emission",
        )
    print(
        "PASS four identical pre-JIT outputs and two blocked emissions",
        flush=True,
    )
    return records

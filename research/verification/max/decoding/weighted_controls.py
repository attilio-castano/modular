"""Challenge just the stored si64 field or sentinel in complete modules."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path

from lowering import Module
from program_edits import edit_body, score_fields


def exercise(root: Path, reader: Path, producer: Path) -> None:
    """Propose a denial from a graph, replay it against the full bytes."""

    def verify(*args: str | Path, blocked: str = "") -> bytes:
        result = subprocess.run(
            [reader, *args], cwd=root, capture_output=True, timeout=30
        )
        if blocked:
            if (
                result.returncode != 1
                or result.stdout
                or blocked.encode() not in result.stderr.splitlines()
            ):
                raise AssertionError((args, result.stderr[:200]))
        elif result.returncode:
            raise AssertionError((args, result.stderr[:200]))
        return result.stdout

    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        changed = tmp / "edited.mlir"
        graph = tmp / "edited.graph"
        denial = tmp / "denial"
        for name, proof in (("chain", "block"), ("direct-chain", "restored")):
            original = root / f"{name}.mlir"
            module = Module.read(original.read_bytes())
            base = verify("--project", original, "scan.mlir").split()
            for old, new, slot in (
                ("(SIMD[DType.bool, w](-1))", "(SIMD[DType.bool, w](0))", 4),
                (
                    "oc, rebind[SIMD[param____7.dtype, params.emit_tile_width]](var_____4.acc_indices.",
                    "oc, rebind[SIMD[param____7.dtype, params.emit_tile_width]](var_____4.acc_values.",
                    5,
                ),
            ):
                raw = edit_body(module, old, new)
                changed.write_bytes(raw)
                projected = verify("--project", changed, "scan.mlir")
                flags = score_fields(
                    Module.read(raw), "__static_reshape_slice_[0-9a-f]+"
                )
                expected = base.copy()
                expected[slot] = b"0"
                if (
                    projected.split() != expected
                    or tuple(map(int, expected[4:6])) != flags
                ):
                    raise AssertionError(("wrong field changed", name, slot))
                graph.write_bytes(projected)
                denial.write_bytes(
                    subprocess.check_output(
                        [producer, "--refute-count", graph, "one.request"],
                        cwd=root,
                        timeout=30,
                    )
                )
                verify(
                    "--release",
                    changed,
                    "scan.mlir",
                    "previous.mlir",
                    "one.request",
                    f"{proof}.handoff",
                    blocked="invalid_evidence",
                )
                receipt = verify(
                    "--refute-count",
                    changed,
                    "scan.mlir",
                    "one.request",
                    denial,
                )
                if not receipt.startswith(b"REFUTED 1 "):
                    raise AssertionError(receipt)
                good = subprocess.run(
                    [
                        reader,
                        "--refute-count",
                        original,
                        "scan.mlir",
                        "one.request",
                        denial,
                    ],
                    cwd=root,
                    capture_output=True,
                    timeout=30,
                )
                if good.returncode != 1 or not good.stdout.startswith(
                    b"BLOCKED "
                ):
                    raise AssertionError(
                        "denial accepted after restoring the original"
                    )
            # The other ArgMax is the logits operator. That field is outside
            # the two permitted substitutions, even though it looks similar.
            changed.write_bytes(
                edit_body(
                    module,
                    "out_dtype = DType.int64](var_____4.acc_indices.",
                    "out_dtype = DType.int64](var_____4.acc_values.",
                )
            )
            verify(
                "--release",
                changed,
                "scan.mlir",
                "previous.mlir",
                "one.request",
                f"{proof}.handoff",
                blocked="unsupported",
            )
    print("PASS four weighted refutations and two unrelated ArgMax controls")

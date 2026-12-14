"""Small live MO/MAP fixtures, before the trusted typed projection.

Only the compiled pass decides the observed site bindings. Python submits
cases, checks the returned bytes and inspects pass continuation.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
from collections.abc import Iterator
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[3]
CAPTURES = json.loads((HERE / "examples/map.json").read_text())
PASS = "--map-checked-reduction-fusion"
FUSE = "--map-fuse-reductions"
LOCAL = "--mlir-print-local-scope"


def optimizer_env() -> dict[str, str]:
    env = os.environ.copy()
    out = ROOT / "bazel-bin"
    kernels = out / "max/kernels/src/graph_compiler"
    env["MODULAR_MOJO_MAX_IMPORT_PATH"] = (
        f"{kernels},{kernels}/builtin_primitives,{out}/Mojo/stdlib/std"
    )
    return env


def optimize(tool: str, module: bytes, *passes: str) -> bytes:
    result = subprocess.run(
        [tool, *passes, "-", "-o", "-"],
        input=module,
        env=optimizer_env(),
        capture_output=True,
        timeout=120,
    )
    if result.returncode or not result.stdout:
        raise RuntimeError(result.stderr[:900].decode(errors="replace"))
    return result.stdout


def recorded(label: str, module: bytes) -> None:
    if sha256(module).hexdigest() != CAPTURES[label]:
        raise ValueError("compiler capture drift: " + label)


def compact(text: str) -> str:
    """Keep the whole graph and its two imported declarations."""
    graphs = re.findall(r"(?ms)^  mo\.graph @narrow\(.*?^  \}$", text)
    decls = re.findall(
        r"(?m)^  mogg\.kernel\.decl @builtin_kernels\.(?:monoids\.ArgMax|elementwise\.Cast) .*$",
        text,
    )
    if len(graphs) != 1 or len(decls) != 2:
        raise ValueError("unexpected module")
    return "module {\n" + "\n".join(graphs + decls) + "\n}\n"


def graph(inputs: int, sites: list[int], outputs: list[int]) -> bytes:
    """Create the original MO graph without evidence or a caller request."""
    tensor = "!mo.tensor<[4, 16], f32>"
    wide = "!mo.tensor<[4, 1], si64>"
    args = ", ".join(f"%x{i}: {tensor}" for i in range(inputs))
    types = ", ".join([wide] * len(outputs))
    lines = [f"mo.graph @narrow({args}) -> ({types}) {{"]
    for i, source in enumerate(sites):
        lines.append(
            f"  %r{i} = mo.reduce.arg_max(%x{source}) [axis = 1] "
            f": ({tensor}) -> {wide}"
        )
    values = ", ".join(f"%r{i}" for i in outputs)
    lines.extend([f"  mo.output {values} : {types}", "}", ""])
    return "\n".join(lines).encode("ascii")


def lower_sized(tool: str, module: bytes, score: str = "f32") -> bytes:
    """Use the actual narrowing pattern and evidence-enabled MAP lowering."""
    narrowed = optimize(tool, module, "--mo-symbolic-optimize")
    return _to_map(tool, narrowed, score)


def _to_map(tool: str, narrowed: bytes, score: str) -> bytes:
    result = optimize(
        tool,
        narrowed.replace(b"f32", score.encode("ascii")),
        "--mogg-import-packages",
        "--mo-to-map=emit-fold-evidence",
        LOCAL,
    )
    return compact(result.decode("utf-8")).encode("utf-8")


def lower(tool: str) -> dict[str, bytes]:
    narrowed = (
        optimize(
            tool, graph(2, [0, 1], [0, 1, 0]), "--mo-symbolic-optimize"
        ).rstrip(b"\n")
        + b"\n"
    )
    recorded("narrowed", narrowed)
    return {score: _to_map(tool, narrowed, score) for score in ("f32", "si32")}


def invoke(
    tool: str,
    checker: Path | None,
    module: bytes,
    *,
    request: str | None = None,
) -> subprocess.CompletedProcess[bytes]:
    """Run fusion and its continuation in the same process, with IR tracing."""
    args = [] if checker is None else [f"--map-fusion-checker={checker}"]
    if request is not None:
        args.append(f"--map-fusion-request={request}")
    return subprocess.run(
        [
            tool,
            *args,
            PASS,
            "--canonicalize",
            LOCAL,
            "--mlir-disable-threading",
            "--mlir-print-ir-before=map-checked-reduction-fusion,canonicalize",
            "--mlir-print-ir-after=map-checked-reduction-fusion",
            "-",
            "-o",
            "-",
        ],
        input=module,
        capture_output=True,
        timeout=120,
    )


def trace(stderr: bytes) -> list[tuple[str, bytes]]:
    """Extract complete modules in pass order. Reject unfamiliar dump headers."""
    events = []
    for dump in stderr.split(b"// -----// IR Dump ")[1:]:
        title, _, body = dump.partition(b"\n")
        module, end, _ = body.partition(b"\n}\n")
        if not module.startswith(b"module {\n") or not end:
            raise ValueError("incomplete module in pass trace")
        if b": map-checked-reduction-fusion " in title:
            if title.startswith(b"Before "):
                stage = "original"
            elif title.startswith(b"After "):
                stage = "refused" if b" Failed:" in title else "committed"
            else:
                raise ValueError(title)
        elif title.startswith(b"Before ") and b": canonicalize" in title:
            stage = "continuation"
        else:
            raise ValueError(title)
        events.append((stage, module + end))
    return events


def startup_control(
    tool: str,
    checker: Path | None,
    before: bytes,
    message: bytes,
    *,
    request: str | None = None,
) -> None:
    """Initialization failures must occur before either pass runs."""
    result = invoke(tool, checker, before, request=request)
    if (
        result.returncode != 1
        or result.stdout
        or message not in result.stderr
        or trace(result.stderr)
    ):
        raise AssertionError(
            f"expected {message!r}, got {result.stderr[:400]!r}"
        )
    print("stopped before fusion", message.decode(), flush=True)


def exchange_sources(before: bytes) -> bytes:
    """Swap the row inputs and compensate at the widened output uses."""
    for prefix in (b"inputs  (%arg", b"map.load %arg"):
        for old, new in ((b"0", b"tmp"), (b"1", b"0"), (b"tmp", b"1")):
            before = edit(before, prefix + old, prefix + new)
    return edit(before, b"mo.output %1, %3, %1", b"mo.output %3, %1, %3")


def edit(text: bytes, old: bytes, new: bytes) -> bytes:
    """Change the first occurrence in a disposable control."""
    if old not in text:
        raise ValueError(f"missing control operand {old!r}")
    return text.replace(old, new, 1)


def exchange_casts(before: bytes) -> bytes:
    """Exchange the two cast producers and compensate at all three uses."""
    for prefix in (b"inputs  (", b"map.load "):
        for a, b in ((b"%0", b"%tmp"), (b"%2", b"%0"), (b"%tmp", b"%2")):
            before = edit(before, prefix + a, prefix + b)
    return edit(before, b"mo.output %1, %3, %1", b"mo.output %3, %1, %3")


def controls(
    score: str, before: bytes, after: bytes
) -> Iterator[tuple[str, bytes, bytes]]:
    """Change a returned source or select the wrong, same-typed field."""
    wrong = edit(before, b"mo.output %1, %3, %1", b"mo.output %1, %3, %3")
    repeat = edit(after, b"mo.output %0, %1, %0", b"mo.output %0, %1, %1")
    yield "both-wrong", wrong, repeat
    if score == "si32":
        stored = edit(before, b" = %acc_indices :", b" = %acc_values :")
        cast = edit(
            after, b"Cast(%arg4, %acc_indices)", b"Cast(%arg4, %acc_values)"
        )
        yield (
            "both-score",
            edit(stored, b"i32: 0, 1>", b"i32: 1, 0>"),
            edit(cast, b"i32: 1, 0, 1>", b"i32: 0, 0, 1>"),
        )

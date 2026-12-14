"""Lower a graph with an existing optimizer, stopping at the JIT input.

Keep the entire module. The local-scope printer omits the resource bytes.
Only the resource referred to by the compiled load is inspected as code.
"""

from __future__ import annotations

import os
import re
import subprocess
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path

from max_source import ROOT


@dataclass(frozen=True)
class Module:
    raw: bytes
    model: str
    code: str
    envelope: str

    @classmethod
    def read(cls, raw: bytes) -> Module:
        if (
            raw.count(b"  mgp.model ") != 1
            or raw.count(b'"mogg.compiled.load"') != 1
        ):
            raise ValueError("expected one model and one compiled load")
        start = raw.index(b"  mgp.model @rejection ")
        end = raw.index(b"\n  }\n", start) + 5
        model = raw[start:end].decode()
        (length,) = re.findall(
            r"value = dense_resource<mojo> : !M.array<(\d+)xui8>", model
        )
        (resource,) = re.finditer(rb'\n      mojo: "0x([0-9A-Fa-f]+)"\n', raw)
        payload = bytes.fromhex(resource[1].decode("ascii"))
        if (
            resource.start() < end
            or payload[:4] != b"\x01\0\0\0"
            or int(length) != len(payload) - 4
        ):
            raise ValueError("incorrect Mojo resource framing")
        code = payload[4:].decode()
        # Preserve all surrounding aliases, primitive declarations and metadata.
        fragments = (
            raw[:start],
            raw[end : resource.start(1)],
            raw[resource.end(1) :],
        )
        envelope = sha256(
            b"".join(sha256(f).digest() for f in fragments)
        ).hexdigest()
        return cls(raw, model, code, envelope)

    def describe(self) -> dict[str, int | str | list[str]]:
        """Exploratory counts. An async call is not a GPU launch."""
        execute = self.model.split("  } execute ")[1]
        dispatches = [s for s in execute.splitlines() if " dispatch(" in s]
        return {
            "module": sha256(self.raw).hexdigest(),
            "program": sha256(self.code.encode()).hexdigest(),
            "dispatches": len(dispatches),
            "cpu_dispatches": sum(
                'device = #M.device_ref<"cpu"' in s for s in dispatches
            ),
            "gpu_dispatches": sum(
                'device = #M.device_ref<"gpu"' in s for s in dispatches
            ),
            "range_calls": self.code.count(".Range.execute["),
            "rowwise_calls": self.code.count("._rowwise["),
            "scan_calls": self.code.count(".Struct_first_rejected.execute["),
            "argmax_types": sorted(
                {
                    f"{score} -> {index}"
                    for score, index in re.findall(
                        r"\.ArgMax\[dtype = DType\.(\w+), index_dtype = DType\.(\w+)",
                        self.code,
                    )
                }
            ),
        }


OUT = ROOT / "bazel-bin"
KERNELS = OUT / "max/kernels/src/graph_compiler"
STDLIB = OUT / "Mojo/stdlib/std"


def packages() -> dict[str, str]:
    """Record local compiled packages available on the explicit import path."""
    return {
        p.relative_to(OUT).as_posix(): sha256(p.read_bytes()).hexdigest()
        for directory in (KERNELS, STDLIB)
        for p in sorted(directory.rglob("*.mojoc"))
    }


def lower(tool: Path, graph: str) -> Module:
    """Emit textual pre-JIT code using the packages from this checkout."""
    env = os.environ.copy()
    env["MODULAR_MOJO_MAX_IMPORT_PATH"] = (
        f"{KERNELS},{KERNELS}/builtin_primitives,{STDLIB}"
    )
    pipeline = "--gc-pipeline-pre-jit=dump-mojo-text=true"
    result = subprocess.run(
        [
            tool,
            pipeline,
            "--mlir-disable-threading",
            "-",
            "-o",
            "-",
        ],
        capture_output=True,
        input=graph.encode(),
        env=env,
        timeout=120,
    )
    if result.returncode:
        raise ValueError(
            f"mo-opt failed ({result.returncode}): {result.stderr[:700]!r}"
        )
    module = Module.read(result.stdout)
    if result.stderr != module.code.encode() + b"\n":
        raise ValueError("pre-JIT dump differs from loaded Mojo resource")
    return module

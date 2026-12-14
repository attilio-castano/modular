"""Collect independent timings. Durations are local observations only."""

from __future__ import annotations

import json
import statistics
import subprocess
import sys
import time
from pathlib import Path

TRIALS = 9
ROOTS = {"count": 6, "tokens": 12, "driver": 32, "handoff": 42, "marker": 13}
COLUMNS = (
    "roots",
    "nodes",
    "bytes",
    "construction_ns",
    "serialization_ns",
    "observation_ns",
    "goals_ns",
    "framing_ns",
    "kernel_ns",
    "in_memory_ns",
)


def measure(root: Path, native: Path, verifier: Path) -> dict:
    """One untimed warm-up per group followed by nine timed checks."""
    rows = subprocess.check_output(
        [native], cwd=root, timeout=90, text=True
    ).splitlines()
    claims = {}
    for name, roots in ROOTS.items():
        samples = [
            dict(zip(COLUMNS, map(int, row.split()[1:]), strict=True))
            for row in rows
            if row.startswith(name + " ")
        ]
        if len(samples) != TRIALS + 1 or any(
            s["roots"] != roots
            or s["nodes"] != samples[0]["nodes"]
            or s["bytes"] != samples[0]["bytes"]
            or s["in_memory_ns"] != sum(s[k] for k in COLUMNS[5:-1])
            for s in samples
        ):
            raise ValueError("inconsistent measurements for " + name)
        claims[name] = {
            key: statistics.median(s[key] for s in samples[1:])
            for key in COLUMNS
        }
    candidate = (root / "scan.mlir").read_bytes()
    handoff = claims["handoff"]
    if (root / "handoff.proof").stat().st_size != handoff["bytes"]:
        raise ValueError("timing input is different from the checked proof")
    whole = {}
    for flags, label in (
        (["--check", "handoff"], "process_check_ns"),
        (["--release"], "process_release_ns"),
    ):
        times = []
        for _ in range(TRIALS + 1):
            start = time.perf_counter_ns()
            output = subprocess.check_output(
                [
                    verifier,
                    *flags,
                    "chain.mlir",
                    "scan.mlir",
                    "previous.mlir",
                    "one.request",
                    "handoff.proof",
                ],
                cwd=root,
                timeout=30,
            )
            times.append(time.perf_counter_ns() - start)
            receipt = f"VERIFIED handoff 42 {handoff['nodes']}\n".encode()
            if output != (receipt if flags[0] == "--check" else candidate):
                raise AssertionError("wrong output during measurement")
        whole[label] = statistics.median(times[1:])
    return {"samples": TRIALS, "claims": claims, **whole}


if __name__ == "__main__":
    print(json.dumps(measure(*(Path(arg).absolute() for arg in sys.argv[1:]))))

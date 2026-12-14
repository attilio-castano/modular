"""Rebuild edited compiler inputs from the local bundle. Proof replay is Mojo."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

PROGRAMS = ("chain", "direct-chain", "scan", "direct")


def rebuild(original: bytes, case: dict) -> bytes:
    """Apply the two small byte edits from last to first, preserving offsets."""
    data = original
    for offset, before, after in reversed(case["patch"]):
        if offset < 0 or not data.startswith(before.encode(), offset):
            raise ValueError("unexpected base module")
        data = data[:offset] + after.encode() + data[offset + len(before) :]
    if hashlib.sha256(data).hexdigest() != case["module"]:
        raise ValueError("edited program differs from the measured one")
    return data


def replay(root: Path, reviewer: Path, inspector: Path) -> None:
    folder = root / "edits"
    programs = [(root / f"{name}.mlir").read_bytes() for name in PROGRAMS]
    request = root.parent / "examples/one.request"
    next_batch = root / "previous.mlir"

    def release(
        pair: list[Path], batch: Path, proof: Path, *, blocked: bool = False
    ) -> None:
        result = subprocess.run(
            [reviewer, "--release", *pair, batch, request, proof],
            capture_output=True,
            timeout=30,
        )
        if blocked:
            if (
                result.returncode != 1
                or result.stdout
                or b"invalid_evidence" not in result.stderr.splitlines()
            ):
                raise ValueError(
                    "expected invalid evidence and no emitted bytes"
                )
        elif result.returncode or result.stdout != pair[1].read_bytes():
            raise ValueError("expected the exact submitted program")

    positive = negative = guarded = 0
    cases = json.loads((folder / "index.json").read_text())
    if len({case["module"] for case in cases}) != 150 or Counter(
        case["source"] for case in cases
    ) != dict(zip(PROGRAMS, (44, 31, 44, 31), strict=True)):
        raise ValueError("expected 150 distinct edits to four modules")
    with tempfile.TemporaryDirectory() as tmp:
        edited = Path(tmp) / "edited.mlir"
        original = [root / "chain.mlir", root / "scan.mlir"]
        handoff = root / "handoff.proof"
        release(original, next_batch, handoff)
        before = next_batch.read_bytes()
        call = b"@__primitive_15_async(%arg13, %25)"
        if before.count(call) != 1:
            raise ValueError("expected a unique shape read")
        edited.write_bytes(before.replace(call, call.replace(b"13", b"12")))
        release(original, edited, handoff, blocked=True)
        subprocess.run(
            [reviewer, "--refute-width", edited, root / "generated.refutation"],
            check=True,
            stdout=subprocess.PIPE,
            timeout=30,
        )
        print("PASS exact handoff, one-byte change refuted, no bytes released")
        for i, case in enumerate(cases):
            key = PROGRAMS.index(case["source"])
            edited.write_bytes(rebuild(programs[key], case))
            pair = original.copy()
            side = key // 2
            pair[side] = edited
            if "field" not in case:
                release(pair, next_batch, folder / f"{i}.handoff")
                positive += 1
                continue
            out = subprocess.check_output(
                [
                    inspector,
                    "--refute",
                    str(side),
                    str(case["field"]),
                    *pair,
                    next_batch,
                    request,
                    folder / f"{i}.refutation",
                ],
                timeout=30,
            )
            if out != b"refuted 1\n":
                raise ValueError("missing store denial")
            negative += 1
            if case["conditional"]:
                out = subprocess.check_output(
                    [
                        inspector,
                        "--condition",
                        str(side),
                        *pair,
                        request,
                        folder / f"{i}.proof",
                    ],
                    timeout=30,
                )
                if out != b"verified 16\n":
                    raise ValueError("missing conditional theorem")
                release(pair, next_batch, folder / f"{i}.proof", blocked=True)
                guarded += 1
    if (positive, negative, guarded) != (12, 138, 12):
        raise ValueError("incomplete experiment")
    print(
        f"PASS {positive} exact releases, {negative} store denials, "
        f"{guarded} exact guards withheld at release"
    )


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(
            "usage: python3 replay_edits.py REVIEW_BLOCK INSPECT_STORE"
        )
    replay(
        Path("programs"),
        Path(sys.argv[1]).resolve(),
        Path(sys.argv[2]).resolve(),
    )

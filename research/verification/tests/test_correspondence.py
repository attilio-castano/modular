"""Cross-check the native, producer-free reader against local mo-opt.

Supply complete fixtures, focused handoff evidence and a scoped reader. The
reader alone decides whether to release candidate bytes. The optimizer is
a calibration instrument for these specific representation changes.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import tempfile
from pathlib import Path


def rename(raw: bytes) -> bytes:
    """Give *every* execute-region local a fresh textual name."""
    start = raw.index(b"\n  } execute (")
    end = raw.index(b"\n  }\n", start + 5)
    block = re.sub(rb"%(\d+)", rb"%local_\1", raw[start:end])
    changed = raw[:start] + block + raw[end:]
    if changed == raw:
        raise AssertionError("no SSA names were changed")
    return changed


def edit(raw: bytes, old: bytes, new: bytes) -> bytes:
    if raw.count(old) != 1 or old == new:
        raise AssertionError(("lost control", old))
    return raw.replace(old, new)


def exercise(root: Path, reader: Path, tool: Path) -> None:
    """Compare output identity, then challenge one binding at a time."""
    root, reader, tool = (p.resolve(strict=True) for p in (root, reader, tool))

    def canonical(raw: bytes) -> bytes:
        result = subprocess.run(
            [tool, "-"], input=raw, capture_output=True, check=True, timeout=30
        )
        if not result.stdout:
            raise AssertionError("no optimizer output")
        return result.stdout

    def call(*args: str | Path, blocked: str = "") -> bytes:
        r = subprocess.run(
            [reader, *args], cwd=root, capture_output=True, timeout=30
        )
        if blocked:
            if (
                r.returncode != 1
                or r.stdout
                or blocked.encode() not in r.stderr.splitlines()
            ):
                raise AssertionError((args, r.returncode, r.stderr[:300]))
        elif r.returncode:
            raise AssertionError((args, r.returncode, r.stderr[:300]))
        return r.stdout

    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        paths = {}
        for name in (
            "previous",
            "generated",
            "current",
            "chain",
            "scan",
            "direct-chain",
            "direct",
            "wrong-position",
        ):
            raw = (root / f"{name}.mlir").read_bytes()
            renamed = rename(raw)
            if canonical(raw) != canonical(renamed):
                raise AssertionError(("compiler disagrees on renaming", name))
            paths[name] = work / f"{name}.mlir"
            paths[name].write_bytes(renamed)
        a, b, c = (paths[k] for k in ("chain", "scan", "previous"))
        for left, right, proof in (
            ("chain", "scan", "block"),
            ("chain", "direct", "direct"),
            ("direct-chain", "scan", "restored"),
            ("direct-chain", "direct", "both_direct"),
        ):
            args = [paths[left], paths[right]]
            if call("--project", *args) != call(
                "--project", f"{left}.mlir", f"{right}.mlir"
            ):
                raise AssertionError(("changed observation", proof))
            if (
                call(
                    "--release",
                    *args,
                    c,
                    "one.request",
                    f"{proof}.handoff",
                )
                != paths[right].read_bytes()
            ):
                raise AssertionError(("lost candidate identity", proof))
        for name in ("current", "generated"):
            call(
                "--release",
                a,
                b,
                paths[name],
                "one.request",
                "block.handoff",
                blocked="invalid_evidence",
            )
            if not call(
                "--refute-width", paths[name], f"{name}.refutation"
            ).startswith(b"REFUTED 1 "):
                raise AssertionError(("lost width refutation", name))
        if not call(
            "--refute-position",
            a,
            paths["wrong-position"],
            "one.request",
            "position.refutation",
        ).startswith(b"REFUTED 1 "):
            raise AssertionError("lost position refutation")
        # Exchanging buffers with compatible types must not pass simply
        # because the graph still contains the original dimension read.
        holds = 0
        for name, old, new in (
            ("previous", b"%25 =", b"%24 ="),
            ("previous", b"%25 =", b"%unbound ="),
            ("previous", b"(%26, %25, %27,", b"(%26, %19, %27,"),
            ("previous", b"(%26, %25, %27,", b"(%20, %25, %27,"),
            ("previous", b"%28, %25, %27,", b"%28, %19, %27,"),
            ("previous", b"%28, %25, %27,", b"%28, %25, %19,"),
            ("previous", b"%31#1, %30#1 :", b"%30#1, %31#1 :"),
            ("previous", b"(%arg13, %25)", b"(%arg11, %25)"),
            ("previous", b"(%arg13, %25)", b"(%arg13, %19)"),
            ("current", b"(%arg10, %19)", b"(%arg13, %19)"),
            ("scan", b"%9, %5#11, %5#6,", b"%9, %5#9, %5#6,"),
            ("scan", b"%29, %30, %27 :", b"%30, %29, %27 :"),
            ("scan", b"%31#1, %29,", b"%31#0, %29,"),
            (
                "direct",
                b"%5#8, %5#10, %5#11, %28)",
                b"%5#1, %5#10, %5#11, %28)",
            ),
            ("direct", b"%9, %5#8, %5#7, %28)", b"%9, %5#1, %5#7, %28)"),
        ):
            changed = edit((root / f"{name}.mlir").read_bytes(), old, new)
            mutant = work / "changed.mlir"
            mutant.write_bytes(rename(changed))
            next_module = name in ("previous", "current")
            call(
                "--release",
                a,
                b if next_module else mutant,
                mutant if next_module else c,
                "one.request",
                "direct.handoff" if name == "direct" else "block.handoff",
                blocked="unsupported",
            )
            holds += 1
        print(
            f"PASS {len(paths)} compiler-confirmed renamings, 4 exact emissions,"
            f" 3 checked denials and {holds} unsupported rewires"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("reader", type=Path)
    parser.add_argument("optimizer", type=Path)
    args = parser.parse_args()
    exercise(args.bundle, args.reader, args.optimizer)

"""Challenge claim choice, evidence substitution and exact-byte publication."""

from __future__ import annotations

import argparse
import subprocess
import tempfile
from pathlib import Path

GATHERS = (
    ("chain", "scan", "select/select"),
    ("chain", "direct", "select/direct"),
    ("direct-chain", "scan", "direct/select"),
    ("direct-chain", "direct", "direct/direct"),
)
ROOTS = {"count": 6, "tokens": 12, "driver": 32, "handoff": 42, "marker": 13}


def exercise(root: Path, reader: Path, producer: Path, work: Path) -> None:
    root, reader, producer = (
        p.resolve(strict=True) for p in (root, reader, producer)
    )
    request = "one.request"
    denials = 0

    def run(*args: str | Path, denied: str = "") -> bytes:
        nonlocal denials
        result = subprocess.run(args, cwd=root, capture_output=True, timeout=30)
        if denied:
            if (
                result.returncode != 1
                or result.stdout
                or denied.encode() not in result.stderr.splitlines()
            ):
                raise AssertionError(
                    (args, result.returncode, result.stderr[:300])
                )
            denials += 1
        elif result.returncode:
            raise AssertionError((args, result.returncode, result.stderr[:300]))
        return result.stdout

    def propose(name: str, pair: str = "") -> Path:
        args = [producer, "--claim", name]
        if pair:
            args.append(pair)
        if name != "marker":
            args.append(request)
        proposal = run(*args)
        if proposal != run(*args):
            raise AssertionError(("unstable proposal", name, pair))
        target = work / (name + pair.replace("/", "-") + ".proof")
        target.write_bytes(proposal)
        return target

    def verify(
        name: str, proof: Path, *programs: str, denied: str = ""
    ) -> None:
        args = [reader, "--check", name, *programs]
        if name != "marker":
            args.append(request)
        receipt = run(*args, proof, denied=denied)
        nodes = proof.read_bytes().split(maxsplit=3)[1]
        if (
            not denied
            and receipt
            != f"VERIFIED {name} {ROOTS[name]} ".encode() + nodes + b"\n"
        ):
            raise AssertionError((args, receipt))

    invalid = "invalid_evidence"
    pair = ["chain.mlir", "scan.mlir"]
    joined = [*pair, "previous.mlir"]
    proofs = {name: propose(name) for name in ROOTS}
    for name in ROOTS:
        inputs = (
            [] if name == "marker" else joined if name == "handoff" else pair
        )
        for other, proof in proofs.items():
            verify(
                name, proof, *inputs, denied="" if name == other else invalid
            )
        if name != "handoff":
            run(
                reader,
                "--release",
                *joined,
                request,
                proofs[name],
                denied=invalid,
            )

    combinations = [propose("handoff", form) for _, _, form in GATHERS]
    for i, (a, b, _) in enumerate(GATHERS):
        args = [f"{a}.mlir", f"{b}.mlir", "previous.mlir", request]
        for j, evidence in enumerate(combinations):
            output = run(
                reader,
                "--release",
                *args,
                evidence,
                denied="" if i == j else invalid,
            )
            if i == j and output != (root / args[1]).read_bytes():
                raise AssertionError(("candidate bytes changed", b))

    # The same count and token proofs work for this candidate. A stale
    # position still blocks publication and admits a constructive denial.
    wrong = ["chain.mlir", "wrong-position.mlir"]
    for name in ("count", "tokens"):
        verify(name, proofs[name], *wrong)
    verify("driver", proofs["driver"], *wrong, denied=invalid)
    run(
        reader,
        "--release",
        *wrong,
        "previous.mlir",
        request,
        proofs["handoff"],
        denied=invalid,
    )
    for label in ("generated", "current"):
        run(
            reader,
            "--release",
            *pair,
            label + ".mlir",
            request,
            proofs["handoff"],
            denied=invalid,
        )
        run(
            reader,
            "--release",
            *joined,
            request,
            label + ".refutation",
            denied=invalid,
        )
    for payload in (b"", b"0 0\n", b"1\n", b"0", b"0\n0\n"):
        path = work / "changed.request"
        path.write_bytes(payload)
        run(
            reader,
            "--release",
            *joined,
            path,
            proofs["handoff"],
            denied="unsupported",
        )
    good = proofs["handoff"].read_bytes()
    for payload in (
        good[:-1],
        good + good,
        good + b"0",
        good[:12],
        b"2" + good[1:],
    ):
        path = work / "changed.proof"
        path.write_bytes(payload)
        run(reader, "--release", *joined, request, path, denied=invalid)
    for args in (
        ["--check", "unknown", *pair],
        ["--check", "handoff", *pair],
        ["--check", "driver", *joined],
        ["--check", "marker", *pair],
        ["--release", *pair],
        ["--release", "driver", *joined],
        ["--emit", *pair],
        ["--emit-handoff", *joined],
    ):
        run(reader, *args, request, proofs["handoff"], denied="unsupported")
    print(f"PASS 5 claims, 4 exact releases and {denials} closed refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("reader", type=Path)
    parser.add_argument("producer", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exercise(args.bundle, args.reader, args.producer, Path(tmp))

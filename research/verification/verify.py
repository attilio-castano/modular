"""Run the native Mojo experiment. All code and inputs stay local."""

from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from zipfile import BadZipFile

from distribution import (
    BLOCK,
    CORE,
    DECODING,
    FUSION,
    HERE,
    INSPECT,
    MAP,
    MATH,
    MAX,
    ROOT,
    archive,
    copy_modules,
    digest,
    inventory,
    stage,
)


def size(folder: Path) -> dict[str, int]:
    """Count the physical files and lines available in each clean build."""
    files = list(folder.glob("*.mojo"))
    return {
        "files": len(files),
        "lines": sum(len(p.read_bytes().splitlines()) for p in files),
    }


class Run:
    """Keep compiled binaries outside the distributed sources."""

    def __init__(self, root: Path, mojo: str, complete: bool):
        self.work = root
        self.build_env = os.environ.copy()
        self.output = root / "results"
        self.tour = self.output / "native-max"
        self.output.mkdir()
        self.mojo = str(Path(mojo).absolute())
        self.timings: dict[str, int] = {}
        self.report: dict = {
            "mojo": subprocess.check_output(
                [mojo, "--version"], text=True
            ).strip(),
            "machine": platform.machine(),
            "mode": "modules" if complete else "projections",
            "build_ns": self.timings,
        }
        stage(self.tour, complete=complete)

    def build(self, source: Path, name: str, *flags: str | Path) -> Path:
        target = self.work / name
        start = time.perf_counter_ns()
        subprocess.run(
            [self.mojo, "build", source.name, *flags, "-o", target],
            cwd=source.parent,
            env=self.build_env,
            check=True,
            timeout=240,
        )
        self.timings[name] = time.perf_counter_ns() - start
        return target

    def readers(self) -> None:
        """Compile each independent reader before running the producer."""
        readers = [
            ("map", "replay", MAP),
            ("block", "review_block", BLOCK),
        ]
        if self.report["mode"] == "modules":
            readers.append(("store", "inspect_store", INSPECT))
        sizes = {"tour": size(self.tour)}
        for folder, source, groups in readers:
            isolated = self.work / folder
            copy_modules(isolated, *groups)
            self.build(isolated / f"{source}.mojo", source)
            sizes[source] = size(isolated)
            if any(
                p.stem.endswith(("_proof", "_proofs"))
                or p.stem in ("construct", "prove", "certify", "slicing")
                for p in isolated.glob("*.mojo")
            ):
                raise AssertionError(
                    "producer leaked into independent verifier"
                )
        self.report["mojo_source"] = sizes
        replay = self.work / "replay"
        for args, expected in (
            (["si32.graph", "aba.request", "si32.proof"], b"ACCEPTED 29"),
            (
                [
                    "--refute",
                    "candidate",
                    "0",
                    "both-score.graph",
                    "aba.request",
                    "both-score.refutation",
                ],
                b"REFUTED candidate output 0",
            ),
        ):
            receipt = subprocess.check_output(
                [replay, *args], cwd=self.tour / "examples", timeout=30
            )
            if not receipt.startswith(expected):
                raise AssertionError(receipt)
        print(
            "PASS producer-free MAP and block builds, route and denial replay",
            flush=True,
        )

    def tests(self) -> None:
        """Check the core and both sets of theorems without importing MAX."""
        first = self.build(self.tour / "first_proof.mojo", "first_proof")
        subprocess.run([first], cwd=self.tour, check=True, timeout=30)
        for name, includes in (
            ("core", [CORE]),
            ("mathematics", [CORE, MATH]),
            ("admission", [CORE, MAX]),
            ("fusion", [CORE, MAX, MATH, FUSION]),
            ("decoding", [CORE, MAX, MATH, DECODING]),
        ):
            src = (
                MAX / name / "tests/suite.mojo"
                if name in ("fusion", "decoding")
                else HERE / "tests" / f"test_{name}.mojo"
            )
            flags = [arg for folder in includes for arg in ("-I", folder)]
            client = self.build(src, "test_" + name, *flags)
            subprocess.run(
                [client], cwd=src.parent.parent, check=True, timeout=180
            )

    def finish(self, dest: Path | None) -> None:
        program = self.build(self.tour / "demo.mojo", "tour")
        subprocess.run([program], cwd=self.tour, check=True, timeout=60)
        target = self.output / "native-max.zip"
        archive(self.tour, target)
        edits = (
            self.report["calibration"]["edits_sha256"]
            if self.report["mode"] == "modules"
            else None
        )
        bundle = inventory(target, edits)
        self.report["bundle"] = bundle
        self.report["kernel"] = digest(self.tour / "kernel.mojo")
        (self.output / "report.json").write_text(
            json.dumps(self.report, indent=2, sort_keys=True) + "\n"
        )
        if dest:
            shutil.copytree(self.output, dest)
            print("Local sources and report", dest)
        print("PASS native-max.zip", bundle["archive"], flush=True)


def compare_archive(checksum: str, original: str) -> None:
    """Pin the article edition separately from the recorded compiler run."""
    # Only the packaged README, showcase.html and their manifest changed.
    article = "bb4848ef99febb4057de09ee355e759b527021fa6697984addd8aedc4d6e0833"
    if checksum == original:
        print("PASS exact native-max.zip", checksum)
    elif checksum == article:
        print("PASS exact article edition of native-max.zip", checksum)
    else:
        raise ValueError("data matched but source or ZIP bytes changed")


def compare(run: Path) -> None:
    """Compare a saved compiler run without compiling or trusting its manifest."""

    def stable(items: dict) -> dict:
        return {
            k: v
            for k, v in items.items()
            if not k.endswith("_ns") and k != "peak_bytes"
        }

    expected = json.loads(
        (HERE / "measurements.json").read_text(), object_hook=stable
    )
    actual = json.loads((run / "report.json").read_text(), object_hook=stable)
    if actual["mode"] != "modules":
        raise ValueError("comparison requires a saved --compiler run")
    bundle = inventory(
        run / "native-max.zip", expected["calibration"]["edits_sha256"]
    )
    if bundle != actual.pop("bundle"):
        raise ValueError("report does not describe this archive")
    baseline = expected.pop("bundle")
    checksum = bundle.pop("archive")
    original = baseline.pop("archive")
    if bundle != baseline:
        raise ValueError("compiler inputs or proof data changed")
    print("PASS", bundle["data_files"], "data files including the edit index")
    changed = sorted(
        k
        for k in expected.keys() | actual.keys()
        if k not in expected or k not in actual or expected[k] != actual[k]
    )
    if changed:
        raise ValueError(f"changed report fields {changed}")
    print("PASS stable observations and toolchain")
    compare_archive(checksum, original)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mojo", default=os.getenv("MOJO", "mojo"))
    parser.add_argument(
        "--out",
        type=Path,
        help="keep sources, archive and report in a new directory",
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--cpu",
        action="store_true",
        help="also exercise installed MAX and checkout code on CPU",
    )
    mode.add_argument(
        "--compiler",
        action="store_true",
        help="include CPU, live MAP transactions and whole pre-JIT modules",
    )
    mode.add_argument(
        "--compare",
        type=Path,
        metavar="DIR",
        help="check a saved compiler run against measurements.json without Mojo or MAX",
    )
    parser.add_argument(
        "--mo-opt",
        type=Path,
        default=Path(
            os.getenv(
                "MO_OPT",
                str(ROOT / "bazel-bin/GraphCompiler/tools/mo-opt/mo-opt"),
            )
        ),
    )
    args = parser.parse_args()
    if args.compare:
        if args.out:
            parser.error("--compare only reads a saved run")
        try:
            compare(args.compare)
        except (BadZipFile, KeyError, OSError, TypeError, ValueError) as error:
            parser.error(str(error))
        return
    if args.compiler and not args.mo_opt.is_file():
        parser.error("--compiler needs an existing evidence-enabled --mo-opt")
    if args.out and args.out.exists():
        parser.error("--out must be a new directory")
    mojo = shutil.which(args.mojo)
    if not mojo:
        parser.error("put an installed Mojo on PATH or specify --mojo")
    os.environ.pop("MODULAR_MOJO_MAX_IMPORT_PATH", None)
    os.environ["MODULAR_TELEMETRY_ENABLED"] = "false"
    os.environ["MODULAR_CRASH_REPORTING_ENABLED"] = "false"
    with tempfile.TemporaryDirectory(prefix="native-max-") as directory:
        run = Run(Path(directory), mojo, args.compiler)
        run.readers()
        run.tests()
        if args.cpu or args.compiler:
            import experiments

            # Capture with the checkout optimizer before the installed CPU
            # runtime initializes its own compiler state.
            if args.compiler:
                experiments.compiler(run, args.mo_opt.absolute())
            experiments.cpu(run)
        run.finish(args.out)


if __name__ == "__main__":
    main()

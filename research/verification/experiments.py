"""Local MAX observations, kept outside the portable Mojo checker."""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import time
from importlib.metadata import version
from pathlib import Path
from typing import TYPE_CHECKING

from distribution import CORE, DECODING, FUSION, HERE, MATH, MAX, digest

if TYPE_CHECKING:
    from verify import Run

sys.path.insert(0, str(DECODING))


def cpu(run: Run) -> None:
    import test_driver_cpu

    def build(source: Path, name: str, include: Path) -> Path:
        return run.build(source, name, "-I", include)

    run.report["installed"] = {
        p: version(p) for p in ("max", "numpy", "pydantic", "PyYAML")
    }
    source = test_driver_cpu.check_scan(run.work, build)
    _monoids(run)
    run.report["cpu"] = test_driver_cpu.run(source)


def _monoids(run: Run) -> None:
    """Calibrate both production reductions. Make the tie rule observable."""
    from max_source import KERNELS

    original = (run.work / "monoids.mojo").read_text()
    if original.count("val_padded.gt(") != 1:
        raise ValueError("ambiguous ArgMax comparison")
    for label, text in (
        ("reductions", original),
        ("tie_mutant", original.replace("val_padded.gt(", "val_padded.ge(")),
    ):
        source = run.work / (label + "_source")
        source.mkdir()
        (source / "monoids.mojo").write_text(text)
        client = run.build(
            FUSION / "tests/test_monoids.mojo",
            label,
            "-I",
            source,
            "-I",
            FUSION,
            "-I",
            CORE,
            "-I",
            KERNELS,
        )
        if label == "reductions":
            subprocess.run([client], check=True, timeout=60)
        else:
            bad = subprocess.run([client], capture_output=True, timeout=60)
            if bad.returncode != 1 or not all(
                part in bad.stderr
                for part in (b"AssertionError", b"left: 15", b"right: 0")
            ):
                raise AssertionError("missed changed comparison on tied values")
    print("PASS tie edit detected by index 15 versus 0", flush=True)


def _fusion(run: Run, tool: Path) -> None:
    paths = sys.path.copy()
    try:
        sys.path.insert(0, str(FUSION / "tests"))
        import emission
        import live
        from compare import Gate, controls, exhaustive
    finally:
        sys.path[:] = paths

    suffix = ".dylib" if sys.platform == "darwin" else ".so"
    shared = ["-I", CORE, "-I", MAX, "-I", MATH, "--emit", "shared-lib"]
    library = run.build(FUSION / "fusion.mojo", "admission" + suffix, *shared)
    capture = run.build(
        FUSION / "fusion.mojo",
        "capture" + suffix,
        *shared,
        "-D",
        "VF_CAPTURE=true",
    )
    gate = Gate(library)
    controls(gate)
    run.report["oracle"] = exhaustive(gate)
    live_data = run.work / "transactions"
    run.report["map"] = live.exercise(
        str(tool),
        capture,
        run.work / "replay",
        live_data,
        gate,
    )
    run.report["emission"] = emission.exercise(
        str(tool), capture, live_data, run.work / "emitted"
    )
    shutil.copytree(live_data / "si32", run.tour / "transaction")


def _capture(run: Run, tool: Path, root: Path) -> None:
    """Lower the four drivers and the three next-batch callers from MAX."""
    import graphs
    import lowering
    import overlap
    import program_edits

    graphs.check_dispatch()
    drivers = {}
    for direct, names in (
        (False, ("chain", "scan")),
        (True, ("direct-chain", "direct")),
    ):
        dims = ("batch_size", "num_steps")
        pair = graphs.driver(*dims, graphs.greedy(*dims), direct=direct)
        drivers.update(zip(names, pair, strict=True))
    captures = {}
    for name, graph in {**drivers, **overlap.programs()}.items():
        start = time.perf_counter_ns()
        try:
            module = lowering.lower(tool, graph)
        except ValueError as error:
            raise ValueError(f"pre-JIT capture failed for {name}") from error
        elapsed = time.perf_counter_ns() - start
        captures[name] = {**module.describe(), "capture_ns": elapsed}
        (root / f"{name}.mlir").write_bytes(module.raw)
        if name == "scan":
            (root / "wrong-position.mlir").write_bytes(
                program_edits.wrong_position(module).raw
            )
            before = "Add.elementwise[dtype = DType.int64](var_____6, SIMD[DType.int64, width](1))"
            (root / "raw.mlir").write_bytes(
                program_edits.edit_body(
                    module, before, before.replace("var_____6", "var_____5")
                )
            )
    if captures["previous"]["program"] != captures["generated"]["program"]:
        raise AssertionError("width substitution changed the embedded program")
    run.report["pre_jit"] = captures
    run.report["mojoc"] = lowering.packages()
    print(
        f"PASS {len(captures)} fresh pre-JIT captures, identical embedded Mojo across the width edit",
        flush=True,
    )


def _evidence(run: Run, root: Path, producer: Path) -> None:
    """Generate the evidence locally. Only copy tested payloads into the tour."""
    from driver_oracle import projection
    from lowering import Module

    reader = run.work / "review_block"
    examples = run.tour / "examples"
    request = examples / "one.request"
    shutil.copyfile(request, root / request.name)
    for key in ("generated", "current"):
        (root / f"{key}.refutation").write_bytes(
            subprocess.check_output(
                [producer, "--refute-width", key], timeout=30
            )
        )
    for name, pair in (
        ("block", "select/select"),
        ("direct", "select/direct"),
        ("restored", "direct/select"),
        ("both_direct", "direct/direct"),
    ):
        (root / f"{name}.handoff").write_bytes(
            subprocess.check_output(
                [producer, "--claim", "handoff", pair, request], timeout=30
            )
        )
    (root / "position.refutation").write_bytes(
        subprocess.check_output(
            [
                producer,
                "--refute-position",
                examples / "wrong_position.graph",
                request,
            ],
            timeout=30,
        )
    )

    def check(*args: str | Path) -> bytes:
        return subprocess.check_output([reader, *args], cwd=root, timeout=30)

    # Cross-check the native SSA walk with a separately implemented reader.
    # The Python result never supplies a proposition or authorizes release.
    for a in ("chain.mlir", "direct-chain.mlir"):
        for b in ("scan.mlir", "direct.mlir"):
            expected = projection(
                Module.read((root / a).read_bytes()),
                Module.read((root / b).read_bytes()),
            )
            if check("--project", a, b) != expected.encode():
                raise AssertionError(("disagreeing driver projections", a, b))
    print("PASS independent reading of all four driver pairs", flush=True)
    for scan, record in (
        ("scan", "driver_dynamic"),
        ("wrong-position", "wrong_position"),
    ):
        if (
            check("--project", "chain.mlir", scan + ".mlir")
            != (examples / (record + ".graph")).read_bytes()
        ):
            raise AssertionError(f"recorded observations changed for {scan}")
    hint = root / "raw.graph"
    hint.write_bytes(check("--project", "chain.mlir", "raw.mlir"))
    for scan, name, args in (
        ("scan", "handoff.proof", ["--claim", "handoff"]),
        ("raw", "raw.proof", ["--adapt", "handoff", hint]),
    ):
        (root / name).write_bytes(
            subprocess.check_output([producer, *args, request], timeout=30)
        )
        output = check(
            "--release",
            "chain.mlir",
            scan + ".mlir",
            "previous.mlir",
            request,
            name,
        )
        if output != (root / (scan + ".mlir")).read_bytes():
            raise AssertionError("the release changed bytes")
    check(
        "--refute-position",
        "chain.mlir",
        "wrong-position.mlir",
        request,
        "position.refutation",
    )
    for choice in ("current", "generated"):
        check("--refute-width", choice + ".mlir", choice + ".refutation")
    programs = run.tour / "programs"
    programs.mkdir()
    for path in (
        "chain.mlir",
        "scan.mlir",
        "direct-chain.mlir",
        "direct.mlir",
        "wrong-position.mlir",
        "raw.mlir",
        "previous.mlir",
        "current.mlir",
        "generated.mlir",
        "handoff.proof",
        "raw.proof",
        "position.refutation",
        "current.refutation",
        "generated.refutation",
    ):
        shutil.copyfile(root / path, programs / path)


def compiler(run: Run, tool: Path) -> None:
    # The installed MAX Python package sets its own kernel search path.
    # Run the typed MAP pass against the checkout before importing MAX.
    _fusion(run, tool)
    import weighted_controls

    run.report["mo_opt"] = digest(tool)
    root = run.work / "drivers"
    root.mkdir()
    _capture(run, tool, root)
    producer = run.build(run.tour / "certify.mojo", "certify")
    verifier = run.work / "review_block"
    _evidence(run, root, producer)
    weighted_controls.exercise(root, verifier, producer)
    test = HERE / "tests"
    observations_client = run.build(
        test / "test_stores.mojo", "stores", "-I", run.work / "block"
    )
    inspector = run.work / "inspect_store"
    proposer = run.build(
        test / "store_proofs.mojo", "store_proofs", "-I", run.tour
    )
    edits = run.tour / "programs/edits"
    observations = {}
    for script, *args in (
        ("test_correspondence", tool),
        ("test_contracts", producer),
        (
            "test_stores",
            observations_client,
            producer,
            inspector,
            proposer,
            edits,
        ),
    ):
        receipt = subprocess.check_output(
            [
                sys.executable,
                "-B",
                test / f"{script}.py",
                root,
                verifier,
                *args,
            ],
            text=True,
            timeout=240,
        )
        print(receipt, end="", flush=True)
        observations[script] = receipt.strip()
    receipt = subprocess.check_output(
        [sys.executable, "-B", "replay_edits.py", verifier, inspector],
        cwd=run.tour,
        text=True,
        timeout=180,
    )
    print(receipt, end="", flush=True)
    observations["replay_edits"] = receipt.strip()
    observations["edits_sha256"] = digest(edits / "index.json")
    run.report["calibration"] = observations
    timing = run.build(test / "cost.mojo", "cost", "-I", run.tour)
    report = json.loads(
        subprocess.check_output(
            [
                sys.executable,
                "-B",
                test / "measure_claims.py",
                root,
                timing,
                verifier,
            ],
            timeout=120,
        )
    )
    run.report["timing"] = report
    print(
        f"PASS handoff medians across {report['samples']} samples, "
        f"{report['claims']['handoff']['kernel_ns'] / 1e6:.1f} ms kernel, "
        f"{report['process_release_ns'] / 1e6:.1f} ms complete release",
        flush=True,
    )

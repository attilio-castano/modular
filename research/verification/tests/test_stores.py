"""Independently interpret the small straight-line generated decisions.

This test never uses the reader's operand table to compute a result. It
follows local definitions in the loaded Mojo text, including intermediate
stores and reloads in split gathers. Argument roles and load order are the
reviewed ABI. These finite comparisons are calibration, not a proof of MAX.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from pathlib import Path

from replay_edits import rebuild

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "max/decoding"))
from lowering import Module
from program_edits import edit_body, function_body

FULL = "__static_reshape_[0-9a-f]+"
PREFILL = "__static_broadcast_to"
COUNT = "__static_reshape_a9e5fc4153a7e99a"
COMMIT = "__static_reshape_dd34d1869bc2486b"
# Load types in textual order, including the two inputs of Equal.
LOADS = {
    FULL: "biiluu",
    PREFILL: "b",
    COUNT: "biil",
    COMMIT: "buiilu",
}
VALUE = re.compile(r"\bvar_____(\d+)\b|SIMD\[DType.int64, width\]\(([01])\)")
ROWS = tuple(itertools.product((0, 3), (0, 1), (0, 1, 4), (1, 3), (5,)))


def instructions(body: str) -> Iterator[tuple[str, list[re.Match[str]]]]:
    for m in re.finditer(r"(?m)^.*var_____\d+.*$", body):
        line = m[0]
        store = "simd_store_into_tensor_pointer" in line
        start = m.start() if store else m.start() + line.index(" = ")
        if store:
            op = "Store"
        elif "simd_load_from_tensor_pointer" in line:
            op = "Load"
        else:
            (op,) = re.findall(r"\.elementwise\.(\w+)\.elementwise", line)
        yield op, list(VALUE.finditer(body, start, m.end()))


def alternatives(body: str, name: str) -> Iterator[tuple[int, int, str]]:
    """Try every earlier register of the same modeled type, plus literals."""
    types: list[str] = []
    loads = iter(LOADS[name])
    for op, args in instructions(body):
        if op == "Load":
            types.append(next(loads))
            continue
        if op != "Equal" and not (op == "Store" and name == COUNT):
            for match in args:
                if match[2] is not None:
                    changes = [str(1 - int(match[2]))]
                    slot = 2
                else:
                    slot = 1
                    n = int(match[1])
                    changes = [
                        str(i)
                        for i, t in enumerate(types)
                        if t == types[n] and i != n
                    ]
                a, b = match.span(slot)
                for value in changes:
                    yield a, b, value
        if op != "Store":
            types.append(
                {"Equal": "b", "Or": "b", "Cast": "u"}.get(
                    op, types[int(args[-1][1])] if args[-1][1] else "l"
                )
            )


def run(body: str, *loads: int) -> list[int]:
    registers: list[int] = []
    memory: list[int] = []
    stream = iter(loads)
    for op, args in instructions(body):
        a = [registers[int(v[1])] if v[1] else int(v[2]) for v in args]
        if op == "Store":
            (value,) = a
            memory.append(value)
        elif op == "Load":
            registers.append(next(stream))
        elif op == "Equal":
            registers.append(int(a[0] == a[1]))
        elif op == "Or":
            registers.append(a[0] | a[1])
        elif op == "Select":
            registers.append(a[1] if a[0] else a[2])
        elif op == "Add":
            registers.append(a[0] + a[1])
        elif op == "Cast":
            registers.append(a[0] % (1 << 32))
        else:
            raise ValueError(op)
    if list(stream):
        raise AssertionError("unused loads")
    return memory


def observe(functions: dict[str, str], row: tuple[int, ...]) -> list[int]:
    steps, dummy, raw, prompt, prior = row
    prefill, hits, width = int(steps == 0), 4 if dummy else 2, 4
    if FULL in functions:
        return run(functions[FULL], prefill, hits, width, raw, prompt, prior)
    (flag,) = run(functions[PREFILL], prefill)
    (count,) = run(functions[COUNT], flag, hits, width, raw)
    commit, position = run(
        functions[COMMIT], flag, prompt, hits, width, count, prior
    )
    return [flag, count, commit, count, position]


def variants(
    m: Module, split: bool
) -> Iterator[tuple[bytes, dict[str, str], dict]]:
    functions = {
        name: function_body(m, name)
        for name in ((PREFILL, COUNT, COMMIT) if split else (FULL,))
    }
    yield m.raw, functions, {}
    # Retain the actual byte edits instead of a second copy of each 4 MB
    # module. Verify reconstruction against the entire altered input.
    length = str(len(m.code.encode()))
    key = b"dense_resource<mojo> : !M.array<"
    size = m.raw.index(key + length.encode()) + len(key)
    start = m.raw.index(m.code.encode().hex().upper().encode())
    for name, body in functions.items():
        for a, b, new in alternatives(body, name):
            changed = body[:a] + new + body[b:]
            raw = edit_body(m, body, changed)
            offset = start + 2 * (
                m.code.encode().index(body.encode()) + len(body[:a].encode())
            )
            case = {
                "module": hashlib.sha256(raw).hexdigest(),
                "function": name,
                "instruction": body[:a].splitlines()[-1].strip()
                + body[a:].splitlines()[0],
                "from": body[a:b],
                "to": new,
                "patch": [
                    [size, length, str(int(length) + len(new) - (b - a))],
                    [
                        offset,
                        body[a:b].encode().hex().upper(),
                        new.encode().hex().upper(),
                    ],
                ],
            }
            if rebuild(m.raw, case) != raw:
                raise AssertionError("lost program edit")
            yield raw, {**functions, name: changed}, case


def counterexample(samples: list, expected: list) -> tuple[list[int], bool]:
    """Prefer a witness outside the positive-step, absent, non-unit case."""
    witnesses = []
    for row, actual, reference in zip(ROWS, samples, expected, strict=True):
        steps, absent, _, prompt, _ = row
        for j, (left, right) in enumerate(zip(actual, reference, strict=True)):
            if left != right:
                witnesses.append(
                    (
                        bool(steps and absent and prompt != 1),
                        [j, *row, left, right],
                    )
                )
    restricted, witness = min(witnesses)
    return witness, restricted


def exercise(
    root: Path,
    reader: Path,
    checker: Path,
    producer: Path,
    inspector: Path,
    proposer: Path,
    folder: Path,
    work: Path,
) -> None:
    edited = work / "edited.mlir"
    records = []
    cases = []
    folder.mkdir()
    counts = {}
    changed = released = adapted = 0
    hint = work / "projected.graph"
    attempt = work / "adapted.proof"
    request = root / "one.request"

    def prove(
        paths: list[Path],
        name: str,
        side: int,
        case: dict,
        witness: list[int],
        condition: bool,
    ) -> None:
        evidence = (
            folder / f"{len(cases)}.{'proof' if condition else 'refutation'}"
        )
        proposal = [proposer, hint, str(side)]
        if not condition:
            proposal.extend(map(str, witness))
        evidence.write_bytes(subprocess.check_output(proposal, timeout=30))

        def check(
            pair: list[Path], target: int, field: int
        ) -> subprocess.CompletedProcess:
            cmd = [
                inspector,
                "--condition" if condition else "--refute",
                str(target),
            ]
            if not condition:
                cmd.append(str(field))
            cmd.extend(pair)
            if not condition:
                cmd.append(root / "previous.mlir")
            return subprocess.run(
                [*cmd, request, evidence], capture_output=True, timeout=30
            )

        field = case["field"]
        result = check(paths, side, field)
        expected = b"verified 16\n" if condition else b"refuted 1\n"
        if result.returncode or result.stdout != expected:
            raise AssertionError((name, witness, result.stderr[-300:]))
        corrected = paths.copy()
        corrected[side] = root / (name + ".mlir")
        # The opposite program and the prefill store remain correct.
        # A denial for the chosen observation must not transfer to either.
        substitutions = [(corrected, side, field), (paths, 1 - side, field)]
        if not condition:
            if field == 0:
                raise AssertionError("edits never alter the prefill flag")
            substitutions.append((paths, side, 0))
        for pair, other, slot in substitutions:
            wrong = check(pair, other, slot)
            if (
                wrong.returncode != 1
                or wrong.stdout
                or b"unproved observation" not in wrong.stderr
            ):
                raise AssertionError(("misbound proof", name, other, slot))

    def release(paths: list[Path], evidence: Path) -> bool:
        result = subprocess.run(
            [
                reader,
                "--release",
                *paths,
                root / "previous.mlir",
                request,
                evidence,
            ],
            capture_output=True,
            timeout=30,
        )
        if not result.returncode:
            if result.stdout != paths[1].read_bytes():
                raise AssertionError("candidate identity")
            return True
        if (
            result.returncode != 1
            or result.stdout
            or b"invalid_evidence" not in result.stderr.splitlines()
        ):
            raise AssertionError(
                ("unexpected disposition", result.stderr[:250])
            )
        return False

    proof = work / "handoff.proof"
    reference = []
    for side, pair in enumerate(
        (("chain", "direct-chain"), ("scan", "direct"))
    ):
        for split, name in enumerate(pair):
            original = Module.read((root / (name + ".mlir")).read_bytes())
            count = 0
            gather = (
                ("select/direct" if side else "direct/select")
                if split
                else "select/select"
            )
            proof.write_bytes(
                subprocess.check_output(
                    [
                        producer,
                        "--claim",
                        "handoff",
                        gather,
                        root / "one.request",
                    ],
                    timeout=30,
                )
            )
            for raw, functions, case in variants(original, bool(split)):
                edited.write_bytes(raw)
                paths = [root / "chain.mlir", root / "scan.mlir"]
                paths[side] = edited
                words = subprocess.check_output(
                    [reader, "--project", *paths], timeout=30
                )
                line = [*map(int, words.split()), side]
                samples = [observe(functions, row) for row in ROWS]
                if not reference:
                    reference = samples
                for row, output in zip(ROWS, samples, strict=True):
                    line.extend((*row, *output))
                records.append(line)
                differs = samples != reference
                changed += differs
                fixed = release(paths, proof)
                if fixed != (count == 0):
                    raise AssertionError(
                        ("unexpected fixed proof", name, count)
                    )
                released += fixed
                # The proposal may use a hint. Only the verifier reads the
                # complete program and chooses the required propositions.
                hint.write_bytes(words)
                attempt.write_bytes(
                    subprocess.check_output(
                        [producer, "--adapt", "handoff", hint, request],
                        timeout=30,
                    )
                )
                success = release(paths, attempt)
                if success == differs:
                    raise AssertionError(
                        ("unexpected adapted proof", name, count, differs)
                    )
                if count:
                    case["source"] = name
                    if differs:
                        witness, conditional = counterexample(
                            samples, reference
                        )
                        case.update(
                            field=witness[0],
                            row=witness[1:6],
                            actual=witness[6],
                            expected=witness[7],
                            conditional=conditional,
                        )
                        prove(paths, name, side, case, witness, False)
                        if conditional:
                            prove(paths, name, side, case, witness, True)
                    else:
                        shutil.copyfile(
                            attempt, folder / f"{len(cases)}.handoff"
                        )
                    cases.append(case)
                adapted += success
                count += 1
            counts[name] = count
    if counts != {"chain": 45, "scan": 45, "direct-chain": 32, "direct": 32}:
        raise AssertionError(("changed calibration coverage", counts))
    if (changed, released, adapted) != (138, 4, 16):
        raise AssertionError(("changed decisions", changed, released, adapted))
    guarded = sum(c.get("conditional", False) for c in cases)
    if len(cases) != 150 or guarded != 12:
        raise AssertionError("changed guard coverage")
    (folder / "index.json").write_text(json.dumps(cases, indent=2) + "\n")
    table = work / "rows"

    def check(data: list[list[int]], expected: int) -> bytes:
        table.write_text(
            "".join(" ".join(map(str, row)) + "\n" for row in data)
        )
        result = subprocess.run(
            [checker, table], capture_output=True, timeout=30
        )
        if result.returncode != expected or (
            expected and b"store disagreement" not in result.stderr
        ):
            raise AssertionError(
                (expected, result.returncode, result.stderr[:250])
            )
        return result.stdout

    total = len(records) * len(ROWS) * 5
    if check(records, 0) != f"MATCH {total}\n".encode():
        raise AssertionError("missing observations")
    records[-1][-1] += 1
    check(records[-1:], 1)
    print(
        f"PASS {counts} decision programs, {total} store comparisons and a disagreement control. "
        f"{changed} distinguishable, {released} fixed proofs, {adapted} adapted proofs accepted. "
        f"{changed} store refutations, {guarded} exact conditions, {changed + guarded} original-program substitutions refused"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("reader", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("producer", type=Path)
    parser.add_argument("inspector", type=Path)
    parser.add_argument("proposer", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        exercise(
            args.bundle,
            args.reader,
            args.checker,
            args.producer,
            args.inspector,
            args.proposer,
            args.output,
            Path(folder),
        )

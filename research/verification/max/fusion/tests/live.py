"""Run the real opt-in fusion transaction, inspect its trace and replay proofs."""

from __future__ import annotations

import itertools
import re
import subprocess
from pathlib import Path

from compare import Gate, expected_refusals, projection
from map_compiler import (
    FUSE,
    LOCAL,
    controls,
    exchange_casts,
    exchange_sources,
    graph,
    invoke,
    lower,
    lower_sized,
    optimize,
    recorded,
    startup_control,
    trace,
)

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
ABA = [0, 1, 0]
IDENTITY = [0, 1]
REVERSE = [1, 0]


def line(words: list[int]) -> bytes:
    """Encode an expectation without inspecting compiler text."""
    return (" ".join(map(str, words)) + "\n").encode("ascii")


def check(condition: bool, description: str) -> None:
    if not condition:
        raise AssertionError(description)


def _records(stderr: bytes, prefix: bytes) -> list[bytes]:
    return [
        s[len(prefix) :] + b"\n"
        for s in stderr.splitlines()
        if s.startswith(prefix)
    ]


def exercise(
    tool: str,
    library: Path,
    replay: Path,
    work: Path,
    direct: Gate,
) -> dict[str, int]:
    """Require identical publication on success or untouched input on failure."""
    totals = dict(published=0, rolled_back=0, startup=0, refuted=0)
    work.mkdir()

    def transaction(
        name: str,
        before: bytes,
        goal: list[int],
        words: list[int] | None,
        failure: bytes = b"",
        *,
        captured: str = "",
        expected_after: bytes | None = None,
        raw: bytes | None = None,
        disputed: int | None = None,
    ) -> None:
        after = optimize(tool, before, FUSE, LOCAL)
        check(before != after, name + " did not exercise fusion")
        if expected_after is not None:
            check(after == expected_after, name + " unexpected ordinary fusion")
        request = ",".join(map(str, goal))
        run = invoke(
            tool, library, before if raw is None else raw, request=request
        )
        graphs = _records(run.stderr, b"VF3_GRAPH ")
        proofs = _records(run.stderr, b"VF3_PROOF ")
        denials = _records(run.stderr, b"VF3_REFUTATION ")
        events = trace(run.stderr)
        check(
            graphs == ([] if words is None else [line(words)]),
            f"{name} unexpected projection {graphs!r} {run.stderr[-300:]!r}",
        )
        if disputed is not None:
            check(len(denials) == 2, name + " missing refutation")
            index = str(disputed)
            for side, denial in zip(
                ("original", "candidate"), denials, strict=True
            ):
                prefix = f"{side} {index} ".encode()
                check(denial.startswith(prefix), name + " unexpected target")
                proof = denial[len(prefix) :]
                if name == "both-score":
                    check(
                        graphs == [(EXAMPLES / "both-score.graph").read_bytes()]
                        and proof
                        == (EXAMPLES / "both-score.refutation").read_bytes(),
                        "recorded counterexample changed",
                    )
                folder = work / f"{name}-{side}"
                folder.mkdir()
                (folder / "pair").write_bytes(graphs[0])
                (folder / "request").write_bytes(line(goal))
                (folder / "proof").write_bytes(proof)
                result = subprocess.run(
                    [
                        replay,
                        "--refute",
                        side,
                        index,
                        "pair",
                        "request",
                        "proof",
                    ],
                    check=True,
                    capture_output=True,
                    cwd=folder,
                    timeout=30,
                )
                check(
                    result.stdout
                    == f"REFUTED {side} output {index}\n".encode(),
                    name + " negative replay",
                )
                totals["refuted"] += 1
        else:
            check(not denials, name + " spurious refutation")
        if failure:
            check(
                run.returncode == 1
                and not proofs
                and not run.stdout
                and b"checked reduction fusion refused: " + failure
                in run.stderr
                and events == [("original", before), ("refused", before)],
                f"{name} expected rollback for {failure!r}, got {run.stderr[-300:]!r}",
            )
            totals["rolled_back"] += 1
            return
        check(
            run.returncode == 0
            and len(proofs) == 1
            and run.stdout == optimize(tool, after, "--canonicalize", LOCAL)
            and events
            == [
                ("original", before),
                ("committed", after),
                ("continuation", after),
            ],
            name + " publication or continuation mismatch",
        )
        saved = work / name
        saved.mkdir()
        artifacts = {
            "before.mlir": before,
            "after.mlir": after,
            "projection.graph": graphs[0],
            "caller.request": line(goal),
            "evidence.proof": proofs[0],
        }
        for key, contents in artifacts.items():
            (saved / key).write_bytes(contents)
        if captured:
            for suffix, contents in (
                ("graph", graphs[0]),
                ("proof", proofs[0]),
            ):
                check(
                    contents
                    == (EXAMPLES / f"{captured}.{suffix}").read_bytes(),
                    f"{name} recorded {suffix} changed",
                )
            check(
                line(goal) == (EXAMPLES / "aba.request").read_bytes(),
                "caller file changed",
            )
        result = subprocess.run(
            [
                replay,
                saved / "projection.graph",
                saved / "caller.request",
                saved / "evidence.proof",
            ],
            check=True,
            capture_output=True,
            timeout=30,
        )
        roots = 7 + 8 * before.count(b"map.iter.rowwise") + 2 * len(goal)
        check(
            result.stdout == f"ACCEPTED {roots} closed judgments\n".encode(),
            name + " independent replay",
        )
        totals["published"] += 1
        print(
            f"PASS {name} · published and replayed {roots} judgments",
            flush=True,
        )

    for score, before in lower(tool).items():
        tag = int(score == "si32")
        recorded(score + "-before", before)
        after = optimize(tool, before, FUSE, LOCAL)
        recorded(score + "-after", after)

        def pair(
            x: list[int] = IDENTITY,
            p: list[int] = IDENTITY,
            b: list[int] = ABA,
            y: list[int] = IDENTITY,
            a: list[int] = ABA,
            score_tag: int = tag,
        ) -> list[int]:
            data = projection(x, p, b, y, a, 2)
            data[3] = score_tag
            return data

        transaction(
            score, before, ABA, pair(), captured=score, expected_after=after
        )
        swapped = [1, 0, 1]
        transaction(
            score + "-sources",
            exchange_sources(before),
            ABA,
            pair(x=REVERSE, b=swapped, y=REVERSE, a=swapped),
        )
        transaction(
            score + "-casts",
            exchange_casts(before),
            ABA,
            pair(p=REVERSE, b=swapped),
        )
        alternate = [0, 1, 1]
        check(
            line(alternate) == (EXAMPLES / "abb.request").read_bytes(),
            "alternate caller file changed",
        )
        transaction(
            score + "-request",
            before,
            alternate,
            pair(),
            b"replay refused",
            disputed=2,
        )
        missing = before.replace(b", map.fold_owners = array<i32: 0, 1>", b"")
        transaction(
            score + "-no-owners", missing, ABA, None, b"unsupported MAP pair"
        )
        for name, old, new in controls(score, before, after):
            if name == "both-wrong":
                abb = [0, 1, 1]
                words = pair(b=abb, a=abb)
                transaction(
                    score + "-both-wrong",
                    old,
                    ABA,
                    words,
                    b"replay refused",
                    disputed=2,
                    expected_after=new,
                )
                transaction(
                    score + "-new-request", old, abb, words, expected_after=new
                )
            if name == "both-score":
                words = pair()
                words[6:9] = [0, 1, 0]
                words[13:15] = [0, 0]
                transaction(
                    "both-score",
                    old,
                    ABA,
                    words,
                    b"replay refused",
                    disputed=0,
                    expected_after=new,
                )
                # Separate pair of real modules. The unmodified original and
                # the fused output of an edited input did not run together.
                candidate = pair()
                candidate[13:15] = words[13:15]
                check(
                    optimize(tool, new, LOCAL) == new,
                    "edited candidate IR rejected",
                )
                with expected_refusals():
                    direct.require(candidate, ABA, 3)

    for k, n in [(2, 24), (12, 24), (32, 64), (64, 128), (1, 256)]:
        ids = list(range(k))
        q = [i % k for i in range(n)]
        before = lower_sized(tool, graph(k, ids, q))
        words = projection(ids, ids, q, ids, q, k)
        words[3] = 0
        failure = b"proof budget exhausted" if n == 256 else b""
        transaction(f"{k}-sites-{n}-outputs", before, q, words, failure)
    for invalid in ("", "0,,2", "-1,2", "2147483648"):
        startup_control(
            tool,
            library,
            before,
            b"invalid --map-fusion-request",
            request=invalid,
        )
        totals["startup"] += 1
    check(
        totals
        == dict(
            published=12,
            rolled_back=8,
            startup=4,
            refuted=10,
        ),
        "incomplete transaction suite",
    )
    print("PASS live transactions", totals)
    first = totals
    totals = dict.fromkeys(first, 0)
    # Independent expectations for nontrivial cast order, repeated outputs,
    # and an unused input. The pass receives raw SSA, not our gold projection.
    sources = [3, 0, 2]
    outputs = [0, 2, 1, 2, 0]
    wanted = [3, 2, 0, 2, 3]
    for score in ("si32", "f32"):
        sites = list(range(3))
        base = lower_sized(tool, graph(4, sources, outputs), score)
        chunks = re.split(
            rb"(?=^    (?:%\d+ = map.iter\.|mo\.output ))",
            base,
            flags=re.MULTILINE,
        )
        header, *ops, end = chunks
        check(
            len(ops) == 6 and end.startswith(b"    mo.output "),
            "unexpected MAP layout",
        )
        for order in itertools.permutations(sites):
            # Reorder complete casts without touching their operand names.
            # The returned values now refer to different cast ordinals.
            raw = (
                header
                + b"".join(ops[::2] + [ops[2 * i + 1] for i in order])
                + end
            )
            raw = raw.replace(b"%acc_indices", b"%chosen").replace(
                b'loc("<stdin>"', b'loc("other.mojo"'
            )
            printed = optimize(tool, raw, LOCAL)
            refs = [order.index(i) for i in outputs]
            words = projection(sources, order, refs, sources, outputs, 4)
            words[3] = int(score == "si32")
            label = score + "-order-" + "".join(map(str, order))
            transaction(label, printed, wanted, words, raw=raw)
            bad = [*wanted[:-1], 1]
            transaction(
                label + "-stale",
                printed,
                bad,
                words,
                b"replay refused",
                raw=raw,
                disputed=4,
            )

    # These attributes or coordinates change even though the intended
    # caller order and (in several cases) every tensor type are identical.
    original = (work / "si32/before.mlir").read_bytes()
    owner = b"map.fold_owners = array<i32: 0, 1>"
    for label, old, new in (
        ("ownership", owner, b"map.fold_owners = array<i32: 1, 0>"),
        ("field-only", b"= %acc_indices :", b"= %acc_values :"),
        ("coordinate", b"map.load %arg0[%arg5]", b"map.load %arg0[%arg4]"),
        ("shape", b"4, 16", b"4, 17"),
        (
            "declaration",
            b'dtype = #kgen.param.decl.ref<"out_dtype">',
            b'dtype = #kgen.param.decl.ref<"dtype">',
        ),
    ):
        check(old in original, label + " lost its edit")
        raw = original.replace(old, new)
        transaction(
            label,
            optimize(tool, raw, LOCAL),
            ABA,
            None,
            b"unsupported MAP pair",
            raw=raw,
        )
    # Both fields claim ownership. The typed reader exposes the conflict,
    # while the observed route itself is fine and must not be refuted.
    raw = original.replace(owner, b"map.fold_owners = array<i32: 1, 1>")
    words = projection(IDENTITY, IDENTITY, ABA, IDENTITY, ABA, 2)
    words[7] = words[20] = 1
    transaction(
        "duplicate-owner",
        optimize(tool, raw, LOCAL),
        ABA,
        words,
        b"replay refused",
        raw=raw,
    )
    check(
        totals == dict(published=12, rolled_back=18, refuted=24, startup=0),
        "incomplete MAP correspondence tests",
    )
    print("PASS additional typed MAP correspondence", totals)
    return {key: first[key] + totals[key] for key in first}

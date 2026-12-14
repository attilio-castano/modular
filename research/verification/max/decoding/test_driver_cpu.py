"""Run the installed MAX CPU engine on the checkout's graph-building code.

Use independent inputs for the checked-out scan's results. No GPU kernel is
registered or executed by this fixture. Compare both paths to a scalar oracle.
"""

from __future__ import annotations

import subprocess
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace

import block
import max_source
import numpy as np
import overlap
import test_response
from max.driver import CPU, Buffer
from max.dtype import DType
from max.engine import InferenceSession
from max.graph import DeviceRef, Graph, TensorType, TensorValue, ops
from max_source import bind, metrics


def _decisions(
    module: SimpleNamespace,
    raw: TensorValue,
    scan: TensorValue,
    drafts: TensorValue,
    recovery: TensorValue,
    bonus: TensorValue,
    offsets: TensorValue,
    pre: TensorValue,
    dummy: TensorValue | None = None,
    packed: int | None = None,
    logits: TensorValue | None = None,
    lengths: TensorValue | None = None,
) -> list[TensorValue]:
    batch = block.batch_inputs(drafts, offsets, pre, dummy, packed, lengths)
    ordinary = (
        block.accept(module, batch, logits, fold=True)
        if logits is not None
        else module.verdict(batch, drafts.device, raw, recovery, bonus)
    )
    candidate = module.verdict(batch, drafts.device, scan, recovery, bonus)
    return [
        raw,
        *block.observations(module, batch, ordinary),
        *block.observations(module, batch, candidate),
    ]


def _graph(rows: int, width: int, packed: int | None, amd: bool) -> Graph:
    module = bind(ops, driver=True, amd=amd)
    cpu = DeviceRef.CPU()

    def tensor(dtype: DType, *shape: int | str) -> TensorType:
        return TensorType(dtype, list(shape), device=cpu)

    # MAX 26.6 rejects the statically unit ArgMax axis after concatenating
    # a sentinel to a [B,0] mask. Exercise a real zero-width input through
    # a symbolic step dimension. The checkout's optimizer is tested separately.
    steps = width or "num_steps"
    inputs = [
        tensor(DType.bool, rows, steps),
        tensor(DType.int64, rows),
        tensor(DType.int64, rows, steps),
        tensor(DType.int64, rows, steps),
        tensor(DType.int64, rows, 1),
        tensor(DType.uint32, rows + 1),
        tensor(DType.uint32, rows),
        tensor(DType.bool, rows),
    ]
    with Graph("decision", input_types=inputs) as graph:
        mask, scan, drafts, recovery, bonus, offsets, pre, dummy = (
            value.tensor for value in graph.inputs
        )
        raw = ops.squeeze(
            module._find_first_rejected(mask, cpu, rows, fold_index_glue=True),
            axis=-1,
        )
        results = _decisions(
            module,
            raw,
            scan,
            drafts,
            recovery,
            bonus,
            offsets,
            pre,
            dummy if packed is not None or width == 0 else None,
            None if packed is None else packed * rows,
        )
        graph.output(*results)
    return graph


def _case(
    session: InferenceSession,
    binary: Path,
    width: int,
    packed: int | None,
    amd: bool,
) -> int:
    rows = 2 << width
    encoding = np.arange(rows) % (1 << width)
    mask = ((encoding[:, None] >> np.arange(width)) & 1).astype(np.bool_)
    all_results = subprocess.check_output(
        [binary, str(width)], text=True, timeout=30
    )
    scan = np.array(all_results.splitlines(), dtype=np.int64)[encoding]
    expected = np.array(
        [next((i for i, bit in enumerate(m) if bit), width) for m in mask],
        dtype=np.int64,
    )
    dummy = np.arange(rows) >= rows // 2
    drafts = np.full(mask.shape, 42, dtype=np.int64)
    if width:
        drafts[~dummy, 0] = 99
    # Disjoint columns and rows expose a wrong gather or cross-request alias.
    recovery = (
        np.arange(rows * width, dtype=np.int64).reshape(rows, width) + 100
    )
    bonus = (np.arange(rows, dtype=np.int64) + 100000)[:, None].copy()
    prompt = 1 + np.arange(rows, dtype=np.uint32) % 5
    offsets = np.concatenate(([0], np.cumsum(prompt))).astype(np.uint32)
    pre = np.arange(rows, dtype=np.uint32) * 17
    prefill = np.full(rows, (packed if packed is not None else width) == 0)
    valid = ~(prefill | dummy)
    count = np.where(valid, expected, 0)
    next_token = np.concatenate((recovery, bonus), axis=1)[
        np.arange(rows), count
    ]
    commit = np.where(valid, count + 1, prompt).astype(np.uint32)
    expected_fields = (count, next_token, commit, pre + commit, prefill)
    model = session.load(_graph(rows, width, packed, amd))

    def execute(indices: np.ndarray) -> list[np.ndarray]:
        arrays = (mask, indices, drafts, recovery, bonus, offsets, pre, dummy)
        values = model.execute(*(Buffer.from_numpy(a) for a in arrays))
        return [v.to_numpy().copy() for v in values]

    results = execute(scan)
    np.testing.assert_array_equal(scan, expected, strict=True)
    for got, wanted in zip(
        results, (expected, *expected_fields, *expected_fields), strict=True
    ):
        np.testing.assert_array_equal(got, wanted, strict=True)

    if width == 7 and packed is None:
        # Score for [F,T,F,F,F,T,F] is in range, yet means "accept all".
        i = 34
        corrupt = scan.copy()
        corrupt[i] = 7
        trial = execute(corrupt)
        for field, wanted in enumerate((7, bonus[i, 0], 8, pre[i] + 8)):
            if trial[6 + field][i] != wanted or trial[1 + field][i] == wanted:
                raise AssertionError(
                    f"control did not change observation {field}"
                )
        print(
            "score control",
            [(int(trial[j][i]), int(trial[j + 5][i])) for j in range(1, 5)],
        )
    return rows


def check_scan(work: Path, build: Callable[..., Path]) -> Path:
    """Compile the extracted production decision and a missing-break control."""
    fixture = max_source.cpu_fixture(work)
    source = build(fixture, "cpu_source", max_source.KERNELS)
    subprocess.run([source], check=True, timeout=60)
    mutant = build(
        max_source.cpu_fixture(work, remove_break=True),
        "no_break",
        max_source.KERNELS,
    )
    negative = subprocess.run([mutant], capture_output=True, timeout=60)
    if negative.returncode != 1 or b"AssertionError" not in negative.stderr:
        raise AssertionError("removing break did not trigger scan checks")
    print("PASS missing-break control", flush=True)
    return source


def run(binary: Path) -> dict[str, object]:
    """Exercise both gather expressions, both sources for dummy and step count."""
    session = InferenceSession(devices=[CPU()])
    cases = [(7, None), (7, 0), (7, 7), (1, None), (0, None)]
    total = 0
    for amd in (False, True):
        for width, packed in cases:
            total += _case(session, binary, width, packed, amd)
            print(
                "PASS CPU driver",
                width,
                packed,
                "short gather",
                amd,
                flush=True,
            )
    responses, carried = greedy(session, binary)
    report: dict[str, object] = {
        "driver_rows": total,
        "overlap": carried,
        "greedy_rows": 128,
        "response_trials": responses,
        "clip_control": test_response.control(),
        "budgeted_rows": budgeted(session, binary),
        "marker": {str(n): marker(session, n) for n in (1, 7)},
    }
    report["mixed_batch"] = mixed_batch(session)
    return report


def greedy(
    session: InferenceSession, binary: Path
) -> tuple[int, dict[str, object]]:
    """Run the actual greedy sampler from logits through a one-device decision."""
    module = bind(ops, driver=True)
    cpu = DeviceRef.CPU()
    types = [
        TensorType(dtype, shape, device=cpu)
        for dtype, shape in (
            (DType.int64, [4, 7]),
            (DType.float32, [32, 256]),
            (DType.int64, [4]),
            (DType.uint32, [5]),
            (DType.uint32, [4]),
        )
    ]
    with Graph("greedy", input_types=types) as graph:
        drafts, logits, scan, offsets, pre = (v.tensor for v in graph.inputs)
        k, r, b = module.greedy_acceptance_sampler(
            drafts, logits, rows=4, fold_index_glue=True
        )
        results = _decisions(
            module, k, scan, drafts, r, b, offsets, pre, logits=logits
        )
        graph.output(r, b, *results)
    model = session.load(graph)
    raw = subprocess.check_output([binary, "7"], text=True, timeout=30)
    counts = np.array(raw.splitlines(), dtype=np.int64)
    targets = 50 + np.arange(32, dtype=np.int64).reshape(4, 8)
    scores = np.full((32, 256), -1, dtype=np.float32)
    scores[np.arange(32), targets.ravel()] = 1
    # Row 2 of masks 32..35 is the running example. Its prior is 578.
    prior = (32 + np.arange(4, dtype=np.uint32)) * 17
    inputs = np.arange(5, dtype=np.uint32)
    trials = 0
    carried: list[tuple[overlap.Batch, overlap.Batch]] = []
    for i in range(0, 128, 4):
        bits = np.arange(i, i + 4)
        mask = (bits[:, None] >> np.arange(7)) & 1
        proposals = targets[:, :7] + mask
        chosen = counts[bits]
        arrays = proposals, scores, chosen, inputs, prior
        output = model.execute(*(Buffer.from_numpy(a) for a in arrays))
        first = np.argmax(
            np.concatenate((mask, np.ones((4, 1))), axis=1), axis=1
        )
        token = targets[np.arange(4), first]
        commit = (first + 1).astype(np.uint32)
        decision = (
            first,
            token,
            commit,
            prior + commit,
            np.zeros(4, dtype=np.bool_),
        )
        expected = (targets[:, :7], targets[:, 7:], first, *decision, *decision)
        for got, want in zip(output, expected, strict=True):
            np.testing.assert_array_equal(got.to_numpy(), want, strict=True)

        observations: list[overlap.Batch] = []
        for at in (3, 8):
            observations.append(
                (
                    prior,
                    proposals,
                    output[at].to_numpy().copy(),
                    output[at + 1].to_numpy().copy(),
                    output[at + 3].to_numpy().copy(),
                )
            )
            trials += test_response.check(
                proposals,
                targets,
                output[at].to_numpy(),
                output[at + 1].to_numpy(),
            )
        carried.append((observations[0], observations[1]))
    if trials != 2 * 128 * 9 * 9:
        raise AssertionError("incomplete response sweep")
    print(
        "PASS greedy logits through block positions and responses, 128 masks and",
        trials,
        "stop trials",
    )
    report, trims = overlap.exercise(session, carried)
    report["next_decision"] = after_trim(session, trims)
    return trials, report


def budgeted(session: InferenceSession, binary: Path) -> int:
    """Exhaust every rejection mask and verification length on real rows."""
    module = bind(ops, driver=True)
    cpu = DeviceRef.CPU()
    width = 7
    words = np.arange(1 << width)
    patterns = np.tile(words, width + 1)
    budgets = np.repeat(np.arange(width + 1, dtype=np.int32), len(words))
    rows = len(patterns)
    types = [
        TensorType(dtype, shape, device=cpu)
        for dtype, shape in (
            (DType.int64, [rows, width]),
            (DType.float32, [rows * (width + 1), 256]),
            (DType.int32, [rows]),
            (DType.int64, [rows]),
            (DType.uint32, [rows + 1]),
            (DType.uint32, [rows]),
            (DType.bool, [rows]),
        )
    ]
    with Graph("budgeted", input_types=types) as graph:
        drafts, logits, lengths, scan, offsets, pre, dummy = (
            v.tensor for v in graph.inputs
        )
        masked = module.unverified_draft_placeholders(drafts, lengths)
        k, recovery, bonus = module.greedy_acceptance_sampler(
            masked, logits, rows=rows, fold_index_glue=True
        )
        decisions = _decisions(
            module,
            k,
            scan,
            drafts,
            recovery,
            bonus,
            offsets,
            pre,
            dummy,
            int(budgets.sum()),
            logits,
            lengths,
        )
        # Deliberate mistake. Zero is a perfectly legal target token.
        changed = ops.where(masked == -1, 0, masked)
        wrong = module._find_first_rejected(
            ops.not_equal(changed, recovery), cpu, rows, fold_index_glue=True
        )
        graph.output(masked, recovery, bonus, wrong, *decisions)
    model = session.load(graph)
    ids = np.arange(width)
    mask = (patterns[:, None] >> ids) & 1
    target = np.tile(np.arange(width + 1, dtype=np.int64), (rows, 1))
    # Distinct recovery columns and bonus, with token 0 at the budget boundary.
    target = (target - budgets[:, None]) % (width + 1)
    logits = np.full((target.size, 256), -1, dtype=np.float32)
    logits[np.arange(target.size), target.ravel()] = 1
    drafts = target[:, :-1] + mask
    actual_mask = np.where(ids < budgets[:, None], drafts, -1)
    after_mask = ((actual_mask != target[:, :-1]) << ids).sum(axis=1)
    table = subprocess.check_output([binary, str(width)], text=True, timeout=30)
    scan = np.array(table.splitlines(), dtype=np.int64)[after_mask]
    prior = np.arange(rows, dtype=np.uint32) * 13
    no_proposals = np.zeros(rows, dtype=np.bool_)
    offsets = np.arange(rows + 1, dtype=np.uint32)
    inputs = drafts, logits, budgets, scan, offsets, prior, no_proposals
    results = model.execute(*(Buffer.from_numpy(v) for v in inputs))
    masked, recover, bonus, wrong, *observations = [
        r.to_numpy() for r in results
    ]
    np.testing.assert_array_equal(masked, actual_mask, strict=True)
    np.testing.assert_array_equal(recover, target[:, :-1], strict=True)
    np.testing.assert_array_equal(bonus, target[:, -1:], strict=True)
    # Independent oracle limits the original prefix before considering
    # masked placeholders. It does not reduce the modified comparisons.
    first = np.argmax(
        np.column_stack((mask, np.ones(rows, dtype=np.int64))), axis=1
    )
    kept = np.minimum(first, budgets)
    next_token = target[np.arange(rows), kept]
    commit = (kept + 1).astype(np.uint32)
    decision = (kept, next_token, commit, prior + commit, no_proposals)
    np.testing.assert_array_equal(scan, kept, strict=True)
    for got, want in zip(
        observations, (kept, *decision, *decision), strict=True
    ):
        np.testing.assert_array_equal(got, want, strict=True)
    for i, k in enumerate(kept):
        sequence = np.append(drafts[i, :k], observations[2][i])
        np.testing.assert_array_equal(sequence, target[i, : k + 1], strict=True)
    # An otherwise matching row can accept exactly one unverified position.
    across = (first >= budgets) & (budgets < width)
    np.testing.assert_array_equal(wrong, (kept + across)[:, None], strict=True)
    wrong_rows = int(np.count_nonzero(wrong[:, 0] > budgets))
    if wrong_rows != 254:
        raise AssertionError("the legal placeholder control changed")
    print(
        "PASS greedy budget and target prefix on",
        rows,
        "rows. Token-zero control exceeded",
        wrong_rows,
        "budgets",
    )
    return rows


def _marker_graph(rows: int, n: int) -> Graph:
    module = bind(ops, driver=True)
    cpu = DeviceRef.CPU()
    types = [
        TensorType(dtype, shape, device=cpu)
        for dtype, shape in (
            (DType.int64, [rows, n]),
            (DType.float32, [rows * (n + 1), 256]),
            (DType.uint32, [rows + 1]),
            (DType.uint32, [rows]),
            (DType.bool, [rows]),
        )
    ]
    with Graph("marker", input_types=types) as graph:
        drafts, logits, offsets, pre, flag = (v.tensor for v in graph.inputs)
        detected = module.rows_without_proposals(
            drafts, drafts.shape[1], cpu, padded=False
        )
        k, _, _ = module.greedy_acceptance_sampler(drafts, logits, rows=rows)
        fields = [detected, k]
        for supplied in (None, flag):
            batch = block.batch_inputs(drafts, offsets, pre, supplied)
            result = block.accept(module, batch, logits, fold=False)
            fields.extend(block.observations(module, batch, result))
        graph.output(*fields)
    return graph


def marker(session: InferenceSession, n: int) -> dict[str, object]:
    """Compare the token-based flag to explicit provenance on one-token decodes.

    The precomputed false flag is a counterfactual on genuine proposal rows.
    Today's per-row graph also derives its precomputed flag from the tokens.
    """
    magic = bind(ops, driver=True).MAGIC_DRAFT_TOKEN_ID
    if magic != 42:
        raise AssertionError("review the marker example")
    patterns = 1 << n
    rows = 2 * patterns
    model = session.load(_marker_graph(rows, n))
    # Every rejection pattern on the sentinel row and on a near miss.
    ids = np.full((rows, n), magic, dtype=np.int64)
    ids[patterns:, -1] -= 1
    mismatch = (np.arange(rows)[:, None] >> np.arange(n)) & 1
    targets = np.column_stack(
        (np.where(mismatch, magic + 1, ids), np.full(rows, 88, np.int64))
    )
    scores = np.full((targets.size, 256), -1, dtype=np.float32)
    scores[np.arange(targets.size), targets.ravel()] = 1
    prior = 100 + np.arange(rows, dtype=np.uint32)
    real = np.zeros(rows, dtype=np.bool_)
    inputs = ids, scores, np.arange(rows + 1, dtype=np.uint32), prior, real
    outputs = model.execute(*(Buffer.from_numpy(a) for a in inputs))
    absent, raw, *actual = [v.to_numpy().copy() for v in outputs]
    first = np.argmax(np.column_stack((mismatch, np.ones(rows))), axis=1)
    all_magic = np.arange(rows) < patterns
    np.testing.assert_array_equal(absent, all_magic, strict=True)
    np.testing.assert_array_equal(raw, first, strict=True)
    sample = []
    for j, count in enumerate((np.where(all_magic, 0, first), first)):
        token = targets[np.arange(rows), count]
        commit = (count + 1).astype(np.uint32)
        want = count, token, commit, prior + commit, real
        observed = actual[j * 5 : (j + 1) * 5]
        for a, b in zip(observed, want, strict=True):
            np.testing.assert_array_equal(a, b, strict=True)
        for i, k in enumerate(count):
            prefix = np.append(ids[i, :k], observed[1][i])
            np.testing.assert_array_equal(
                prefix, targets[i, : k + 1], strict=True
            )
        sample.append([int(v[0]) for v in observed[:4]])
    slower = int(np.count_nonzero(actual[2] < actual[7]))
    if slower != patterns // 2:
        raise AssertionError("changed marker progress")
    print(
        "PASS all-marker prefix at width",
        n,
        "with inferred vs explicit real row",
        sample,
    )
    return {
        "rows": rows,
        "shorter": slower,
        "inferred": sample[0],
        "explicit_real": sample[1],
    }


def after_trim(
    session: InferenceSession, trims: overlap.Trims
) -> dict[str, object]:
    """Follow row 2 to row 0 when four requests become five or six.

    The next batch has one unmapped pad at row 1. Remaining rows resumed
    with proposals that miss on the first token. Compare the absence
    decision both in the driver and when counting host verifications.
    """
    module = bind(ops, driver=True)
    scope = {"MAGIC_DRAFT_TOKEN_ID": module.MAGIC_DRAFT_TOKEN_ID}
    exec(compile(metrics(), "<checkout acceptance metrics>", "exec"), scope)
    host = SimpleNamespace(**scope)
    report = {}
    for n, pairs in trims.items():
        rows = {1: 6, 4: 5}[n]
        model = session.load(_marker_graph(rows, n))
        moved = [42, 127, 128, 129][:n]
        target = np.tile([42, 88, 89, 90, 91][: n + 1], (rows, 1))
        scores = np.full((target.size, 256), -1, np.float32)
        scores[np.arange(target.size), target.ravel()] = 1
        offsets = np.arange(rows + 1, dtype=np.uint32)
        if len(pairs) != 2:
            raise AssertionError("missing earlier decision")
        for ids, prior, absence in pairs:
            np.testing.assert_array_equal(absence, np.arange(rows) == 1)
            np.testing.assert_array_equal(prior, [580, *range(201, 200 + rows)])
            np.testing.assert_array_equal(ids[:2], [moved, [42] * n])
            inputs = ids, scores, offsets, prior, absence
            outputs = model.execute(*(Buffer.from_numpy(x) for x in inputs))
            detected, raw, *both = [v.to_numpy() for v in outputs]
            np.testing.assert_array_equal(raw, [1, 1] + [0] * (rows - 2))
            inferred = host.missing(ids, rows)
            np.testing.assert_array_equal(detected, inferred)
            step = {"rows": rows, "drafts": moved, "raw": int(raw[0])}
            for i, mode in enumerate(("inferred", "explicit")):
                count, token, length, position, prefill = both[
                    5 * i : 5 * i + 5
                ]
                keep = int(i == 1 or n > 1)
                np.testing.assert_array_equal(count, [keep] + [0] * (rows - 1))
                np.testing.assert_array_equal(
                    token, [target[0, keep]] + [42] * (rows - 1)
                )
                np.testing.assert_array_equal(length, 1 + count)
                np.testing.assert_array_equal(position, prior + length)
                np.testing.assert_array_equal(prefill, np.zeros(rows, np.bool_))
                # Passing a real-row bit to the graph alone leaves the host
                # blind to its extra accepted token at width one.
                current = host.measure(ids, rows, inferred, count)
                supplied = host.measure(ids, rows, absence.tolist(), count)
                zeros = [0] * (n - 1)
                if current != (4, [int(n > 1), *zeros]) or supplied != (
                    rows - 1,
                    [keep, *zeros],
                ):
                    raise AssertionError(
                        ("verification accounting", current, supplied)
                    )
                step[mode] = {
                    "tokens": [*ids[0, :keep].tolist(), int(token[0])],
                    "position": int(position[0]),
                    "token_metrics": current,
                    "flag_metrics": supplied,
                    "response_trials_per_driver": test_response.check(
                        ids, target, count, token
                    ),
                }
            if report.setdefault(str(n), step) != step:
                raise AssertionError("previous drivers diverged after trimming")
        for mode in ("inferred", "explicit"):
            trial = report[str(n)][mode]
            verified, accepted = trial[
                "token_metrics" if mode == "inferred" else "flag_metrics"
            ]
            print(
                f"PASS {rows} rows, width {n}, {mode} on CPU and host.",
                f"Tokens {trial['tokens']}, position {trial['position']},",
                f"first proposal accepted {accepted[0]}/{verified}",
            )
    return report


def _mixed_graph(rows: int, n: int, prefill: bool) -> Graph:
    """Use the checkout's greedy decision. Build two counterfactual commits."""
    module = bind(ops, driver=True)
    cpu = DeviceRef.CPU()
    types = [
        TensorType(dtype, shape, device=cpu)
        for dtype, shape in (
            (DType.int64, [rows, n]),
            (DType.float32, [rows * (n + 1), 256]),
            (DType.uint32, [rows + 1]),
            (DType.uint32, [rows]),
        )
    ]
    with Graph(
        "mixed_prefill" if prefill else "mixed", input_types=types
    ) as graph:
        drafts, logits, offsets, prior = (v.tensor for v in graph.inputs)
        batch = block.batch_inputs(
            drafts, offsets, prior, packed=0 if prefill else None
        )
        original = block.accept(module, batch, logits, fold=False)
        absent = module.rows_without_proposals(
            drafts, drafts.shape[1], cpu, padded=False
        )
        raw, _, _ = module.greedy_acceptance_sampler(drafts, logits, rows=rows)
        prompt = (offsets[1:] - offsets[:-1]).rebind([rows])
        # Edit 1 moves the increment before clamping. Edit 2 bypasses
        # the absent-row select while retaining the outer prefill guard.
        early = ops.where(
            original.is_prefill,
            prompt,
            ops.where(absent, prompt, (raw + 1).cast(DType.uint32)),
        )
        short = ops.where(
            original.is_prefill,
            prompt,
            (original.num_accepted + 1).cast(DType.uint32),
        )
        observations = list(block.observations(module, batch, original))
        for lengths in (early, short):
            changed = SimpleNamespace(**vars(original))
            changed.commit_lengths = lengths
            observations.extend(block.observations(module, batch, changed)[2:4])
        graph.output(absent, raw, *observations)
    return graph


def mixed_batch(session: InferenceSession) -> dict[str, object]:
    """Check the precise absent-row condition at the MAX acceptance boundary."""
    n = 3
    # Four raw counts. For each, four no-proposal lengths and a real decode.
    counts = np.repeat(np.arange(n + 1, dtype=np.int64), 5)
    rows = len(counts)
    absent = np.arange(rows) % 5 < 4
    prompt = np.tile(np.array([1, 2, 3, 4, 1], np.uint32), n + 1)
    offsets = np.cumsum(np.insert(prompt, 0, 0), dtype=np.uint32)
    prior = np.full(rows, 5, np.uint32)
    drafts = np.full((rows, n), 50, np.int64)
    drafts[absent] = 42
    targets = np.column_stack(
        (
            drafts + (np.arange(n) >= counts[:, None]),
            np.full(rows, 88, np.int64),
        )
    )
    scores = np.full((targets.size, 256), -1, np.float32)
    scores[np.arange(targets.size), targets.ravel()] = 1
    report = {}
    for prefill in (False, True):
        model = session.load(_mixed_graph(rows, n, prefill))
        inputs = drafts, scores, offsets, prior
        outputs = model.execute(*(Buffer.from_numpy(a) for a in inputs))
        values = [v.to_numpy().copy() for v in outputs]
        accepted = np.where(absent | prefill, 0, counts)
        commits = np.where(absent | prefill, prompt, accepted + 1).astype(
            np.uint32
        )
        short = prompt if prefill else (accepted + 1).astype(np.uint32)
        expected = (
            absent,
            counts,
            accepted,
            targets[np.arange(rows), accepted],
            commits,
            prior + commits,
            np.full(rows, prefill),
            commits,
            prior + commits,
            short,
            prior + short,
        )
        for got, want in zip(values, expected, strict=True):
            np.testing.assert_array_equal(got, want, strict=True)
        guard = prefill | ~absent | (prompt == 1)
        np.testing.assert_array_equal(
            values[5] == values[10], guard, strict=True
        )
        report["prefill" if prefill else "mixed"] = dict(
            rows=rows,
            differing_positions=int(np.count_nonzero(~guard)),
            positions_at_prompt_three=[int(values[j][2]) for j in (5, 8, 10)],
        )
    print("PASS MAX CPU mixed-batch guard", report, flush=True)
    return report

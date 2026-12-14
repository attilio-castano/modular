"""Exercise one MAX overlap transition for a carried, active request.

Read the checkout's graph builder. The local MAX 26.6 package has the
older name for skip-OOB scatter. Use that name on CPU and restore the
checkout registration before passing the graph to mo-opt.
"""

from __future__ import annotations

import itertools
import json
import re
import runpy
import subprocess
import sys
from collections.abc import Iterator, Sequence
from types import SimpleNamespace
from typing import Any, Generic, NamedTuple, TypeVar

import max_source
import numpy as np
from max.driver import Buffer
from max.dtype import DType
from max.engine import InferenceSession
from max.graph import (
    BufferType,
    DeviceRef,
    Dim,
    Graph,
    SymbolicDim,
    TensorType,
    TensorValue,
    ops,
)
from row_flags import ProposalFlags

SCATTER = "gather_scatter.scatter_nd.skip_oob_indices"
INSTALLED = "mo.scatter_nd.skip_neg_indices"


def _devices(**kw: TensorValue) -> None:
    if any(x.device != kw["input"].device for x in kw.values()):
        raise ValueError("mixed scatter devices")


def bind() -> SimpleNamespace:
    scatter, graph, host = max_source.overlap()
    tree = SimpleNamespace(
        **runpy.run_path(str(max_source.PACKAGE / "tree.py"))
    )
    scope = dict(
        np=np,
        ops=ops,
        tree=tree,
        Generic=Generic,
        Sequence=Sequence,
        _Tensor=TypeVar("_Tensor"),
        _Buffer=TypeVar("_Buffer"),
        DType=DType,
        Dim=Dim,
        TensorType=TensorType,
        TensorValue=TensorValue,
        BufferType=BufferType,
        SymbolicDim=SymbolicDim,
        Graph=Graph,
        DeviceRef=DeviceRef,
        assert_same_device=_devices,
        _shape_to_scalar=max_source.bind(ops, driver=True)._shape_to_scalar,
    )
    exec(
        compile(scatter.replace(SCATTER, INSTALLED), "<scatter>", "exec"), scope
    )
    scope["kernels"] = SimpleNamespace(
        scatter_nd_skip_oob_indices=scope["scatter_nd_skip_oob_indices"]
    )
    exec(compile(graph + "\n" + host, "<reviewed overlap path>", "exec"), scope)
    return SimpleNamespace(
        **{k: v for k, v in scope.items() if k != "__builtins__"}
    )


def _graph(module: SimpleNamespace, device: DeviceRef) -> Graph:
    # Capacity eight. The three symbolic widths are independent at the
    # call site. Our CPU case verifies seven and generates eight.
    return module.build_realize_future_token_graph(
        devices=[device], enable_dp=0, num_speculative_tokens=8
    )


def programs() -> dict[str, str]:
    """Only the shape read for rollback changes in the two negative controls."""
    graph = _graph(bind(), DeviceRef.GPU())
    raw = graph.module.mlir_module.asm(print_generic_op_form=True)
    if (
        raw.count(INSTALLED) != 4
        or raw.count('"realize_future_token_graph"') != 1
    ):
        raise ValueError("unexpected scatter registration or module")
    # The existing capture reader uses the fixture name rejection.
    raw = raw.replace(INSTALLED, SCATTER).replace(
        '"realize_future_token_graph"', '"rejection"'
    )
    raw, total = re.subn(
        r'"rmo\.mo\.range"(\([^)]+\)) <\{outputParamDecls = #kgen<param.decls\[\]>\}>',
        r'"mo.range"\1',
        raw,
    )
    raw += "\n"
    slot = "shape = #mosh<ape[prev_num_draft_tokens]>"
    if total != 3 or raw.count(slot) != 1:
        raise ValueError("unexpected width selection")
    return {
        name: raw.replace(slot, f"shape = #mosh<ape[{dim}]>")
        for name, dim in (
            ("previous", "prev_num_draft_tokens"),
            ("current", "num_draft_tokens"),
            ("generated", "gen_num_draft_tokens"),
        )
    }


def _routes() -> Iterator[dict[int, int]]:
    """All nonempty partial one-to-one maps between four old and four new rows."""
    for count in range(1, 5):
        for prev in itertools.combinations(range(4), count):
            for curr in itertools.permutations(range(4), count):
                yield dict(zip(prev, curr, strict=True))


def _context(i: int, processed: int) -> SimpleNamespace:
    return SimpleNamespace(
        request_id=i,
        tokens=SimpleNamespace(processed_length=processed, generated_length=1),
        spec_decoding_state=SimpleNamespace(maybe_accepted_draft_tokens=[]),
    )


# Prior position, proposals, accepted count, next token and block position
# for four real rows on each side. Keep the CPU computation's own values.
Batch = tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]


# Complete current draft, position and experimental flag buffers. Each
# scheduled width has inputs from both versions of the previous driver.
Trims = dict[int, list[tuple[np.ndarray, np.ndarray, np.ndarray]]]


class _Staged(NamedTuple):
    forward: np.ndarray
    backward: np.ndarray
    tokens: np.ndarray
    offsets: np.ndarray
    cache: np.ndarray
    expected_tokens: np.ndarray
    expected_cache: np.ndarray


def _stage(
    src: SimpleNamespace, previous: Batch, rows: int, mapping: dict[int, int]
) -> _Staged:
    """Compare MAX's optimistic host inputs and row maps with request IDs."""
    prior, drafts, _, token, position = previous
    old_rows = len(prior)
    old = [_context(r, int(prior[r]) + 1) for r in range(old_rows)]
    curr = [_context(old_rows + r, 200 + r) for r in range(rows)]
    for r, c in mapping.items():
        state = old[r].spec_decoding_state
        state.maybe_accepted_draft_tokens = src.in_flight_draft_placeholders(
            old[r], drafts.shape[1]
        )
        curr[c] = old[r]
    pc = np.empty(old_rows, np.int64)
    cp = np.empty(rows, np.int64)
    src.maps(
        SimpleNamespace(inputs=SimpleNamespace(flat_batch=old)),
        SimpleNamespace(flat_batch=curr),
        pc,
        cp,
    )
    forward = np.full(old_rows, src._OOB_IDX, np.int64)
    backward = np.full(rows, src._OOB_IDX, np.int64)
    staged = np.empty(rows, np.uint32)
    for c, ctx in enumerate(curr):
        src.stage(ctx, staged, c)
    tokens = np.arange(rows, dtype=np.int64)
    offsets = np.arange(rows + 1, dtype=np.uint32)
    expected_tokens = tokens.copy()
    expected_cache = 200 + np.arange(rows, dtype=np.uint32)
    for r, c in mapping.items():
        forward[r], backward[c] = c, r
        expected_tokens[c] = token[r]
        expected_cache[c] = position[r]
        if staged[c] != prior[r] + 1 + drafts.shape[1]:
            raise AssertionError("placeholder count changed")
    np.testing.assert_array_equal(pc, forward, strict=True)
    np.testing.assert_array_equal(cp, backward, strict=True)
    return _Staged(
        pc, cp, tokens, offsets, staged, expected_tokens, expected_cache
    )


def exercise(
    session: InferenceSession, batches: list[tuple[Batch, Batch]]
) -> tuple[dict[str, Any], Trims]:
    """Check realized tokens, trimmed drafts, and cache lengths across calls."""
    src = bind()
    model = session.load(_graph(src, DeviceRef.CPU()))
    # Counterfactual input for the next step, outside the captured modules.
    flags = ProposalFlags(session, src)
    missing = np.full(4, src._OOB_IDX, np.int64)
    flags.check(missing, missing)
    routes = list(_routes())
    widths = (0, 1, 4, 7, 8)
    runs = carried = preserved = 0
    if len(batches) != 32 or len(routes) != 208:
        raise AssertionError("incomplete overlap cases")
    policy = json.loads(
        subprocess.check_output(
            [sys.executable, "-B", max_source.HERE / "width_probe.py"],
            timeout=30,
        )
    )
    if policy != [[4, 7, 8], [5, 4, 8], [6, 1, 8]]:
        raise AssertionError(("changed width policy", policy))
    old_rows, n, g = policy[0]
    # Sweep four-row permutations with rotating masks. Separately follow
    # the same request at two larger batch sizes chosen by MAX policy.
    cases = [
        (i % len(batches), old_rows, route, widths)
        for i, route in enumerate(routes)
    ]
    cases.extend((8, b, {2: 0}, (w,)) for b, w, _ in policy[1:])
    witness = []
    trims: Trims = {w: [] for _, w, _ in policy[1:]}
    for case, rows, mapping, checks in cases:
        scheduled = rows != old_rows
        for j, previous in enumerate(batches[case]):
            prior, drafts, count, token, _ = previous
            if drafts.shape != (old_rows, n):
                raise AssertionError(
                    "previous verifier did not use the policy width"
                )
            host = _stage(src, previous, rows, mapping)
            pc, cp = host.forward, host.backward
            if j == 0 and not scheduled:
                flags.check(pc, cp)
            # In the scheduled example row 0 receives the carried drafts,
            # row 1 stays empty and the other rows resume with saved IDs.
            # Set the flags before writing any token slots.
            missing_seed = np.arange(rows) < (2 if scheduled else 3)
            missing_source = np.zeros(old_rows, np.bool_)
            absent = flags.transfer(pc, cp, missing_seed, missing_source)
            generated = 110 + np.arange(old_rows * g, dtype=np.int64).reshape(
                old_rows, g
            )
            # A genuine proposal, followed by 127, 128, ...
            generated[2, 0] = 42
            for w in checks:
                seed = np.full((rows, w), 42, np.int64)
                seed[~missing_seed] = 70 + np.arange(w)
                trimmed = src._host_mirror_realized_drafts(seed, pc, generated)
                args = [
                    pc,
                    cp,
                    host.tokens,
                    host.offsets,
                    token,
                    seed,
                    host.cache,
                    generated,
                    drafts,
                    count,
                ]
                outputs = model.execute(*(Buffer.from_numpy(v) for v in args))
                for got, want in zip(
                    outputs,
                    (host.expected_tokens, trimmed, host.expected_cache),
                    strict=True,
                ):
                    np.testing.assert_array_equal(
                        got.to_numpy(), want, strict=True
                    )
                if scheduled:
                    # One token of this mixed generated row is
                    # indistinguishable from padding.
                    trims[w].append(
                        (
                            outputs[1].to_numpy().copy(),
                            outputs[2].to_numpy().copy(),
                            absent,
                        )
                    )
                    if j == 0 and w == 4:
                        # Rebind only the shape used for the signed adjustment.
                        # Capture the absolute positions on the same request
                        # as the handoff example, row 2 moving to row 0.
                        if int(prior[2]) != 578 or int(count[2]) != 1:
                            raise AssertionError("unexpected scheduled row")
                        for size in (n, w, g):
                            probe = args.copy()
                            probe[8] = np.zeros((old_rows, size), np.int64)
                            out = model.execute(
                                *(Buffer.from_numpy(v) for v in probe)
                            )
                            witness.append(int(out[2].to_numpy()[0]))
                    continue
                runs += 1
                carried += len(mapping)
                preserved += rows - len(mapping)
    if flags.cases != 209 * 256:
        raise AssertionError("incomplete flag transfers")
    print("PASS MAX Boolean scatter against inverse map", flags.cases)
    if witness != [580, 583, 579]:
        raise AssertionError(("rollback witness", witness))
    print(
        "PASS one-device CPU overlap",
        runs,
        "transitions,",
        carried,
        "carried rows,",
        preserved,
        "preserved rows. Scheduled positions",
        witness,
        flush=True,
    )
    return {
        "transitions": runs,
        "carried": carried,
        "preserved": preserved,
        "routes": len(routes),
        "flag_cases": flags.cases,
        "policy": policy,
        "widths": list(widths),
        "relative_position": [x - 578 for x in witness],
        "scheduled_position": witness,
        "installed_scatter": INSTALLED,
    }, trims

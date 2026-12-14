"""Prototype a Boolean no-proposal input alongside the existing overlap graph.

A previous step knows which rows it actually drafted. Each current row
starts with saved drafts or an empty slot. Route that knowledge using the
same map as the proposals. Neither the token IDs nor a GPU readback are
needed to define this operation. Only the CPU fixture calls it here.
"""

from __future__ import annotations

from types import SimpleNamespace

import numpy as np
from max.driver import Buffer
from max.dtype import DType
from max.engine import InferenceSession, Model
from max.graph import DeviceRef, Graph, TensorType, ops


def _graph(src: SimpleNamespace, *, sweep: bool = False) -> Graph:
    device = DeviceRef.CPU()
    # One Boolean per row. The wide version batches 256 independent tests.
    flags = TensorType(DType.bool, [4, 256] if sweep else [4], device=device)
    destination = (
        flags
        if sweep
        else TensorType(DType.bool, ["curr_batch_size"], device=device)
    )
    route = TensorType(DType.int64, [4], device=device)
    with Graph("absence", input_types=[destination, flags, route]) as graph:
        seed, previous, destinations = (x.tensor for x in graph.inputs)
        graph.output(
            src.kernels.scatter_nd_skip_oob_indices(
                input=seed,
                updates=previous,
                indices=ops.unsqueeze(destinations, axis=-1),
            )
        )
    return graph


def _run(
    model: Model,
    forward: np.ndarray,
    backward: np.ndarray,
    seed: np.ndarray,
    source: np.ndarray,
) -> np.ndarray:
    carried = backward >= 0
    expected = seed.copy()
    expected[carried] = source[backward[carried]]
    inputs = (seed, source, forward)
    (out,) = model.execute(*(Buffer.from_numpy(x) for x in inputs))
    observed = out.to_numpy().copy()
    np.testing.assert_array_equal(observed, expected, strict=True)
    return observed


class ProposalFlags:
    """Compare forward scatter with lookup by the inverse request map."""

    def __init__(self, session: InferenceSession, src: SimpleNamespace):
        self.single = session.load(_graph(src))
        self.sweep = session.load(_graph(src, sweep=True))
        bits = (np.arange(256) >> np.arange(8)[:, None]) & 1
        self.seeds, self.sources = np.split(bits.astype(np.bool_), 2)
        self.cases = 0

    def check(self, forward: np.ndarray, backward: np.ndarray) -> None:
        """Include skipped, padded, resumed and genuinely drafted rows."""
        _run(self.sweep, forward, backward, self.seeds, self.sources)
        self.cases += self.seeds.shape[1]

    def transfer(
        self,
        forward: np.ndarray,
        backward: np.ndarray,
        seed: np.ndarray,
        source: np.ndarray,
    ) -> np.ndarray:
        """Route a single Boolean per row, true for no proposals."""
        return _run(self.single, forward, backward, seed, source)

"""Check the native admission gate against a finite, independent oracle."""

from __future__ import annotations

import ctypes
import itertools
import os
from collections.abc import Iterator, Sequence
from contextlib import contextmanager
from pathlib import Path

Word = ctypes.c_int32
Vector = Sequence[int]


@contextmanager
def expected_refusals() -> Iterator[None]:
    """Mute native refusal messages during serial checks. Keep exceptions."""
    saved = os.dup(2)
    try:
        with open(os.devnull, "wb") as null:
            os.dup2(null.fileno(), 2)
        yield
    finally:
        os.dup2(saved, 2)
        os.close(saved)


class Gate:
    """Call one operator-selected local library on borrowed i32 vectors."""

    def __init__(self, path: Path):
        lib = ctypes.CDLL(str(path.resolve(strict=True)))
        self.check = lib.max_fusion_typed_v3
        self.check.argtypes = [ctypes.POINTER(Word), ctypes.c_int64] * 2
        self.check.restype = Word
        if lib.max_fusion_theorem_v1() != 1:
            raise AssertionError("missing universal judgments")

    def require(self, words: Vector, goal: Vector, expected: int) -> None:
        data = (Word * len(words))(*words)
        request = (Word * len(goal))(*goal)
        result = self.check(data, len(words), request, len(goal))
        if result != expected:
            raise AssertionError(
                f"gate returned {result}, expected {expected} for {words} against {goal}"
            )


def projection(
    sources: Vector,
    producers: Vector,
    old: Vector,
    fused: Vector,
    new: Vector,
    inputs: int,
) -> list[int]:
    """Encode canonical ownership, identity loads and actual index selection."""
    data = [inputs, len(sources), len(old), 1]
    for x, p, y in zip(sources, producers, fused, strict=True):
        data.extend([x, x, 1, 0, 1, p, p, y, y, 1, 1, 0, 1])
    return [*data, *old, *new]


@expected_refusals()
def controls(gate: Gate) -> None:
    """Challenge every v3 site word, output reference and request position."""
    q = [3, 2, 0, 2, 3]
    data = projection(
        [3, 0, 2], [2, 0, 1], [1, 0, 2, 0, 1], [0, 2, 3], [2, 1, 0, 1, 2], 4
    )
    gate.require(data, q, 1)
    for i in range(4, len(data)):
        changed = data.copy()
        changed[i] ^= 1
        gate.require(changed, q, 3)
    for i in range(len(q)):
        changed = q.copy()
        changed[i] ^= 1
        gate.require(data, changed, 3)
    for i, value, status in (
        (0, 0, 2),
        (0, 257, 5),
        (1, -1, 2),
        (1, 2**31 - 1, 2),
        (2, 4, 2),
        (3, 2, 2),
        (4, -1, 3),
        (9, 3, 3),
        (13, -1, 3),
    ):
        gate.require([*data[:i], value, *data[i + 1 :]], q, status)
    for bad in ([], data[:3], data[:-1], data + [0]):
        gate.require(bad, q, 2)
    gate.require(data, q[:-1], 2)
    gate.require(data, [-1, *q[1:]], 3)
    gate.require(data, [4, *q[1:]], 3)
    # Each label reaches every selector position at least once. Exercise
    # both sides of each binary split, including odd-sized tables.
    for k in (*range(1, 18), 31, 32, 33, 63, 64, 65):
        sites = list(range(k))
        rotation = sites[1:] + sites[:1]
        positions = sites[::-1] + [0]
        wanted = [rotation[i] for i in positions]
        after = [k - 1 - i for i in wanted]
        words = projection(sites, rotation, positions, sites[::-1], after, k)
        gate.require(words, wanted, 1)
        if k > 1:
            words[-1] = (words[-1] + 1) % k
            gate.require(words, wanted, 3)
    print("PASS site, request, boundary and non-power-of-two controls")


@expected_refusals()
def exhaustive(direct: Gate) -> dict[str, int]:
    """Every two-input, two-site, three-output routing with good local facts."""
    two = tuple(itertools.product(range(2), repeat=2))
    three = tuple(itertools.product(range(2), repeat=3))
    pairs = visible = complete = 0
    for x, p, b, y, a in itertools.product(two, two, three, two, three):
        data = projection(x, p, b, y, a, 2)
        # Independently evaluate the separating fixture on row zero.
        # Indices of A and B are 0 and 4, respectively.
        original = tuple(4 * x[p[c]] for c in b)
        candidate = tuple(4 * y[f] for f in a)
        coverage = len(set(b)) == len(set(a)) == len({p[c] for c in b}) == 2
        for request in three:
            observable = original == candidate == tuple(4 * s for s in request)
            valid = observable and coverage
            direct.require(data, request, 1 if valid else 3)
            visible += observable
            complete += valid
        pairs += 1
        if pairs % 512 == 0:
            print(f"Checked {8 * pairs:,} / 32,768 requests", flush=True)
    if (pairs, visible, complete) != (4096, 1088, 192):
        raise AssertionError((pairs, visible, complete))
    return dict(
        pairs=pairs, requests=8 * pairs, observable=visible, strict=complete
    )

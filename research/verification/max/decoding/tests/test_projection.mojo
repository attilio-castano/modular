"""Exercise the active driver format and both independently refutable claims."""

from std.testing import assert_equal, assert_raises
from projection import decode
import admission
import contracts
import construct
import effects
import effect_proof
import refute


def record(left: Bool = False, right: Bool = False) -> List[Int32]:
    var words: List[Int32] = [6, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0]
    for op in effect_proof.reference(left, right):
        words.append(Int32(op))
    return words^


def _framing() raises:
    var original = record()
    for version in range(8):
        if version != 6:
            var x = original.copy()
            x[0] = Int32(version)
            with assert_raises():
                _ = decode(x, [0])
    for i in range(len(original)):
        var x = original.copy()
        x[i] = -1
        with assert_raises():
            _ = decode(x, [0])
        x[i] = 17
        with assert_raises():
            _ = decode(x, [0])
    for i in [1, 2, 3, 8, 9, 10, 11]:
        var x = original.copy()
        x[i] += 1
        with assert_raises():
            _ = decode(x, [0])
    with assert_raises():
        _ = decode(original, [1])
    with assert_raises():
        _ = decode(original, [0, 0])
    var long = original.copy()
    long.append(0)
    with assert_raises():
        _ = decode(long, [0])
    var short = original.copy()
    _ = short.pop()
    with assert_raises():
        _ = decode(short, [0])
    with assert_raises():
        _ = decode([5, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0], [0])


def _decisions() raises:
    var original = record()
    var g = decode(original, [0])
    var count = construct.claim("count")
    var weighted = contracts.weighted_count(g, 0)
    # Sentinel, field, start, default, materialized column.
    for i in [4, 5, 6, 7, 12]:
        var x = original.copy()
        x[i] = 1 - x[i]
        var bad = decode(x, [0])
        var goals = contracts.requested(bad, [0], "count")
        assert_equal(admission.verify(count, goals).allows(), False)
        if i in [4, 5]:
            var proof = refute.weighted_count(bad, 0)
            var selected = contracts.weighted_count(bad, 0)
            assert_equal(admission.refute(proof, selected).refuted(), True)
            assert_equal(admission.refute(proof, weighted).refuted(), False)
    for side in range(2):
        var bad = g.copy()
        bad.post[side * effects.WORDS + 18] = 7
        var denial = effect_proof.refute_position(bad.post, side)
        for choice in range(2):
            var goal = contracts.position(bad, choice)
            assert_equal(
                admission.refute(denial, goal).refuted(), side == choice
            )
    with assert_raises():
        _ = contracts.position(g, 2)
    # The marker lemma distinguishes inferred and explicit provenance.
    var marker = contracts.marker_claim()
    marker.roots[4] = marker.roots[8]
    assert_equal(
        admission.verify(construct.claim("marker"), marker).allows(), False
    )


def main() raises:
    _framing()
    _decisions()
    for i in range(4):
        var proof = construct.claim("driver", i >= 2, i % 2 == 1)
        for j in range(4):
            var g = decode(record(j >= 2, j % 2 == 1), [0])
            var facts = contracts.requested(g, [0], "driver")
            assert_equal(admission.verify(proof, facts).allows(), i == j)
    print("PASS driver format, crossed gathers, count and position denials")

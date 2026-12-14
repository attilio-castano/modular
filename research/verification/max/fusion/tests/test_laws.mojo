"""Make every conclusion count. Challenge both sides of the kernel boundary."""

from std.testing import assert_equal
from kernel import ACCEPTED, INVALID, MISMATCH, EXHAUSTED, check
import laws
import lemmas


def main() raises:
    assert_equal(len(laws.routing().roots), 8)
    assert_equal(check(lemmas.routing(), laws.routing()), ACCEPTED)
    assert_equal(check(lemmas.routing(), laws.required()), INVALID)
    var proof = lemmas.proofs()
    var goal = laws.required()
    assert_equal(len(goal.roots), 8 + 16 + 120)
    assert_equal(check(proof, goal), ACCEPTED)
    assert_equal(check(proof, goal, 1), EXHAUSTED)
    for i in [0, 1, 2, 3, 4, 5, 6, 7, 8, 23, 24, 143]:
        var wrong = proof.copy()
        wrong.roots[i] = proof.roots[(i + 1) % len(proof.roots)]
        assert_equal(check(wrong, goal), MISMATCH)
    # A changed expectation for D(0,0,1) must invalidate the proof.
    var changed = goal.copy()
    changed.nodes[changed.roots[8]].b = changed.nodes[changed.roots[9]].b
    assert_equal(check(proof, changed), MISMATCH)
    _ = proof.roots.pop()
    assert_equal(check(proof, goal), INVALID)
    print(
        "PASS separation, elimination, image composition, 16 tags, 120"
        " distinctions"
    )

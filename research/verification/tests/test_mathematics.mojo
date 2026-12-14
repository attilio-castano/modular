"""Construct the reduction theorem with no compiler or sampling modules."""

from std.testing import assert_equal
from syntax import REFL
from kernel import check, ACCEPTED, INVALID, MISMATCH
from arithmetic import arithmetic, capacity
import order
import capacity_proof
import schedule
import tree_proof
import tree_examples


def _check(extra: Bool) raises:
    var t = arithmetic()
    var p = order.proofs()
    if extra:
        # Insert an unrelated theorem. A fixed slot would now select it.
        t.roots.append(t.eq(t.zero(), t.zero()))
        p.roots.append(p.add(REFL, p.zero()))
    capacity(t, t.n(), t.n(), t.n(), t.n())
    var cap = capacity_proof.prove(p)
    schedule.required(t)
    var tree = tree_proof.prove(p, cap.transitive)
    schedule.examples(t)
    tree_examples.prove(p, cap.smaller)
    assert_equal(check(p, t, 25_000_000), ACCEPTED)
    p.roots[tree.valid] = p.roots[tree.maximal]
    assert_equal(check(p, t, 25_000_000), MISMATCH)
    _ = p.roots.pop()
    assert_equal(check(p, t), INVALID)


def main() raises:
    _check(False)
    _check(True)
    print("PASS reduction laws at two different theorem positions")

"""Exercise the typed induction and arithmetic definitions."""

from std.testing import assert_equal
from syntax import Terms, REFL, SUCC
from kernel import check, ACCEPTED, MISMATCH, EXHAUSTED
from logic import advance, remaining, lt, truth, falsehood
from arithmetic import arithmetic
import order


def run() raises:
    var p = order.proofs()
    var t = arithmetic()
    assert_equal(check(p, t), ACCEPTED)
    assert_equal(check(p, t, 1), EXHAUSTED)
    p.roots[0] = p.roots[4]
    assert_equal(check(p, t), MISMATCH)
    var g = Terms()
    var q = Terms()
    var values: List[Int] = [g.zero()]
    var args: List[Int] = [q.zero()]
    for i in range(16):
        values.append(g.add(SUCC, values[i]))
        args.append(q.add(SUCC, args[i]))
    for a in range(9):
        for b in range(9):
            var x = values[a]
            var y = values[b]
            g.roots.append(g.eq(advance(g, x, y), values[a + b]))
            g.roots.append(g.eq(remaining(g, x, y), values[max(0, a - b)]))
            q.roots.append(q.add(REFL, args[a + b]))
            q.roots.append(q.add(REFL, args[max(0, a - b)]))
            var l = g.variable(lt(g, x, y))
            g.roots.append(g.pi(l, lt(g, x, y)))
            var h = q.variable(truth(q) if a < b else falsehood(q))
            q.roots.append(q.lam(h, h))
    assert_equal(check(q, g, 5_000_000), ACCEPTED)
    print("PASS five closed arithmetic judgments and 81 numeral pairs")


def main() raises:
    run()

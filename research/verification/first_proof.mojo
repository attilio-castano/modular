"""Two positions that agree after one step were equal to begin with."""

from std.testing import assert_equal
from syntax import Terms
from logic import advance, pred, succ
from deduction import congruent
from kernel import check, ACCEPTED, MISMATCH, INVALID


def main() raises:
    # The reader asks for ∀ a b, a + 1 = b + 1 → a = b.
    var g = Terms()
    var a = g.n()
    var b = g.n()
    var same = g.eq(advance(g, a, g.one()), advance(g, b, g.one()))
    g.roots.append(g.pis([a, b, g.variable(same)], g.eq(a, b)))

    # The producer applies predecessor to the two sides of h.
    var p = Terms()
    var x = p.n()
    var y = p.n()
    var h = p.variable(p.eq(succ(p, x), succ(p, y)))
    var z = p.n()
    var back = congruent(p, z, pred(p, z), succ(p, x), h)
    p.roots.append(p.lams([x, y, h], back))
    assert_equal(check(p, g), ACCEPTED)
    print("VERIFIED  Equal after one step implies equal before it.")

    p.roots[0] = p.lams([x, y, h], h)
    assert_equal(check(p, g), MISMATCH)
    print("MISMATCH  Repeating the premise proves the wrong conclusion.")

    p.roots[0] = back
    assert_equal(check(p, g), INVALID)
    print("INVALID   A proof with free variables cannot stand alone.")

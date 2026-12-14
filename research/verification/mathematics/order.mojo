"""Closed proofs about natural order and repeatedly incrementing an index."""

from syntax import Terms
from logic import advance, falsehood, implies, le, lt, remaining, succ
from deduction import chain, congruent, induction, cases, refl

comptime SELF = 0
comptime WEAKEN = 1
comptime ASYMMETRY = 2
comptime SHIFT = 3
comptime FROM_ZERO = 4


def _order(mut p: Terms):
    var n = p.n()
    var x = p.n()
    var zero = p.zero()
    var unit = refl(p, zero)

    var a = le(p, n, n)
    var h = p.variable(a)
    p.roots.append(induction(p, n, a, unit, h, h))

    # An arbitrary smaller value is either zero or a successor.
    var w = p.pi(x, implies(p, lt(p, x, n), le(p, x, n)))
    var ih = p.variable(w)
    var empty = p.variable(falsehood(p))
    var base = p.lams([x, empty], p.app(empty, le(p, x, zero)))
    var b = succ(p, n)
    var weak = implies(p, lt(p, x, b), le(p, x, b))
    var small = p.lam(p.variable(lt(p, zero, b)), unit)
    var step = cases(p, x, weak, small, p.app(ih, x))
    p.roots.append(induction(p, n, w, base, ih, step))

    # x < n and n < x are incompatible.
    var bot = falsehood(p)
    var asym = p.pi(x, implies(p, lt(p, x, n), implies(p, lt(p, n, x), bot)))
    ih = p.variable(asym)
    base = p.lams([x, empty, p.variable(lt(p, zero, x))], empty)
    var next_row = implies(p, lt(p, x, b), implies(p, lt(p, b, x), bot))
    small = p.lams([p.variable(lt(p, zero, b)), empty], empty)
    step = cases(p, x, next_row, small, p.app(ih, x))
    p.roots.append(induction(p, n, asym, base, ih, step))


def _shift(mut p: Terms):
    var n = p.n()
    var x = p.n()
    var zero = p.zero()
    var a = advance(p, x, n)
    var shift = p.pi(x, p.eq(advance(p, succ(p, x), n), succ(p, a)))
    var h = p.variable(shift)
    var base = p.lam(x, refl(p, succ(p, x)))
    var step = p.lam(x, p.app(h, succ(p, x)))
    p.roots.append(induction(p, n, shift, base, h, step))

    var start = advance(p, zero, n)
    var identity = p.eq(start, n)
    h = p.variable(identity)
    var raised = congruent(p, x, succ(p, x), start, h)
    step = chain(
        p, advance(p, p.one(), n), p.apps(p.use(SHIFT), [n, zero]), raised
    )
    p.roots.append(induction(p, n, identity, refl(p, zero), h, step))


def proofs() -> Terms:
    """Generate auxiliary arithmetic facts with no assumptions."""
    var p = Terms()
    _order(p)
    _shift(p)
    return p^


def last(mut p: Terms) -> Int:
    """Every valid index is strictly earlier or the final one."""
    from logic import either
    from deduction import inject

    var n = p.n()
    var i = p.n()
    var zero = p.zero()
    var sn = succ(p, n)
    var si = succ(p, i)
    var goal = implies(p, le(p, i, n), either(p, lt(p, i, n), p.eq(i, n)))
    var h = p.variable(p.pi(i, goal))
    var at_zero = implies(
        p, le(p, i, zero), either(p, lt(p, i, zero), p.eq(i, zero))
    )
    var unit = refl(p, zero)
    var only = inject(p, falsehood(p), p.eq(zero, zero), unit, False)
    var z = p.lam(p.variable(le(p, zero, zero)), only)
    var bad = p.variable(falsehood(p))
    var impossible = p.app(bad, either(p, falsehood(p), p.eq(si, zero)))
    var base = cases(p, i, at_zero, z, p.lam(bad, impossible))
    var first = inject(p, lt(p, zero, sn), p.eq(zero, sn), unit, True)
    var start = p.lam(p.variable(le(p, zero, sn)), first)
    var valid = p.variable(le(p, i, n))
    var early = p.variable(lt(p, i, n))
    var final = p.variable(p.eq(i, n))
    var x = p.n()
    var same = congruent(p, x, succ(p, x), i, final)
    var a = lt(p, si, sn)
    var b = p.eq(si, sn)
    var left = p.lam(early, inject(p, a, b, early, True))
    var right = p.lam(final, inject(p, a, b, same, False))
    var next = p.apps(h, [i, valid, either(p, a, b), left, right])
    var body = implies(p, le(p, i, sn), either(p, lt(p, i, sn), p.eq(i, sn)))
    var step = cases(p, i, body, start, p.lam(valid, next))
    return induction(p, n, p.pi(i, goal), base, h, step)


def self_difference(mut p: Terms) -> Int:
    """Append the proof of n − n = 0 and return its theorem position."""
    var n = p.n()
    var eq = p.eq(remaining(p, n, n), p.zero())
    var h = p.variable(eq)
    p.roots.append(induction(p, n, eq, refl(p, p.zero()), h, h))
    return len(p.roots) - 1

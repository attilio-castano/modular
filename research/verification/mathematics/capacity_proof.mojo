"""Reusable natural order lemmas. Capture their actual theorem slots."""

from syntax import Terms
from logic import advance, falsehood, implies, le, succ
from deduction import cases, flip, induction, refl, transport
import order


@fieldwise_init
struct Capacity(ImplicitlyCopyable):
    var smaller: Int
    var fits: Int
    var transitive: Int


def prove(mut p: Terms) -> Capacity:
    """Append the three laws to any extension of order.proofs()."""
    var smaller = len(p.roots)
    _smaller(p)
    var fits = len(p.roots)
    _fits(p, smaller)
    var transitive = len(p.roots)
    _transitive(p, fits)
    return Capacity(smaller, fits, transitive)


def _smaller(mut p: Terms):
    var size = p.n()
    var x = p.n()
    var smaller = le(p, x, size)
    var goal = p.pi(x, implies(p, le(p, succ(p, x), size), smaller))
    var bad = p.variable(falsehood(p))
    var at_zero = p.lams([x, bad], p.app(bad, le(p, x, p.zero())))
    var step = p.lam(x, p.apps(p.use(order.WEAKEN), [succ(p, size), x]))
    p.roots.append(cases(p, size, goal, at_zero, step))


def _fit_goal(mut p: Terms, n: Int, pos: Int, i: Int, cap: Int) -> Int:
    return p.pis(
        [
            cap,
            p.variable(le(p, i, n)),
            p.variable(le(p, advance(p, pos, n), cap)),
        ],
        le(p, advance(p, pos, i), cap),
    )


def _fits(mut p: Terms, smaller: Int):
    # Increasing the position and decreasing the remaining capacity
    # preserves the absolute end. For zero steps discard the unused room.
    var zero = p.zero()
    var n = p.n()
    var pos = p.n()
    var i = p.n()
    var cap = p.n()
    var q = p.pis([pos, i], _fit_goal(p, n, pos, i, cap))
    var ih = p.variable(q)
    var room = p.variable(le(p, pos, cap))
    var base_zero = p.lams([cap, p.variable(le(p, zero, zero)), room], room)
    var bad = p.variable(falsehood(p))
    var invalid = p.app(bad, _fit_goal(p, zero, pos, succ(p, i), cap))
    var rest = p.lams([cap, bad], p.apps(invalid, [cap, bad]))
    var base = p.lam(
        pos, cases(p, i, _fit_goal(p, zero, pos, i, cap), base_zero, rest)
    )
    var next_pos = succ(p, pos)
    var next_n = succ(p, n)
    var whole = p.variable(le(p, advance(p, next_pos, n), cap))
    var next_fits = p.apps(ih, [next_pos, zero, cap, refl(p, zero), whole])
    var here = p.apps(p.use(smaller), [cap, pos, next_fits])
    var no_step = p.lams([cap, p.variable(le(p, zero, next_n)), whole], here)
    var more = p.apps(ih, [next_pos, i])
    var step = p.lam(
        pos, cases(p, i, _fit_goal(p, next_n, pos, i, cap), no_step, more)
    )
    p.roots.append(induction(p, n, q, base, ih, step))


def _transitive(mut p: Terms, fits: Int):
    # Instantiate the position lemma at origin zero.
    var n = p.n()
    var i = p.n()
    var cap = p.n()
    var x = p.n()
    var a = p.variable(le(p, i, n))
    var b = p.variable(le(p, n, cap))
    var origin = p.use(order.FROM_ZERO)
    var back = flip(p, advance(p, p.zero(), n), p.app(origin, n))
    var reach = transport(p, x, le(p, x, cap), back, b)
    var ok = p.apps(p.use(fits), [n, p.zero(), i, cap, a, reach])
    var done = transport(p, x, le(p, x, cap), p.app(origin, i), ok)
    p.roots.append(p.lams([n, i, cap, a, b], done))

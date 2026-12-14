"""Proofs for arithmetic.increments, relative to the initial order laws."""

from syntax import Terms
from logic import advance, pred, succ
from deduction import chain, congruent, flip, induction, refl
from order import SHIFT, FROM_ZERO


@fieldwise_init
struct Increments(ImplicitlyCopyable):
    var swap: Int
    var cancel_right: Int
    var cancel_left: Int


def prove(mut p: Terms) -> Increments:
    """Return the slots of the proofs in this particular graph."""
    var swap = len(p.roots)
    _swap(p)
    var cancel_right = len(p.roots)
    var cancel_left = _cancel(p)
    return Increments(swap, cancel_right, cancel_left)


def _swap(mut p: Terms):
    var n = p.n()
    var k = p.n()
    var a = p.n()
    var ak = advance(p, a, k)
    var body = p.pis(
        [k, a], p.eq(advance(p, ak, n), advance(p, advance(p, a, n), k))
    )
    var ih = p.variable(body)
    var base = p.lams([k, a], refl(p, ak))
    var b = succ(p, a)
    var raised = advance(p, b, k)
    var rewrite = flip(p, raised, p.apps(p.use(SHIFT), [k, a]))
    var x = p.n()
    var start = succ(p, ak)
    var moved = congruent(p, x, advance(p, x, n), start, rewrite)
    var next = chain(p, advance(p, start, n), moved, p.apps(ih, [k, b]))
    p.roots.append(induction(p, n, body, base, ih, p.lams([k, a], next)))


def _cancel(mut p: Terms) -> Int:
    var n = p.n()
    var a = p.n()
    var b = p.n()
    var x = p.n()
    var same = p.variable(p.eq(advance(p, a, n), advance(p, b, n)))
    var body = p.pis([a, b, same], p.eq(a, b))
    var ih = p.variable(body)
    var e = p.variable(p.eq(a, b))
    var base = p.lams([a, b, e], e)
    var s = succ(p, n)
    var h = p.variable(p.eq(advance(p, a, s), advance(p, b, s)))
    var eq = p.apps(ih, [succ(p, a), succ(p, b), h])
    var step = p.lams([a, b, h], congruent(p, x, pred(p, x), succ(p, a), eq))
    p.roots.append(induction(p, n, body, base, ih, step))

    var an = advance(p, n, a)
    var bn = advance(p, n, b)
    same = p.variable(p.eq(an, bn))
    body = p.pis([a, b, same], p.eq(a, b))
    ih = p.variable(body)
    var az = advance(p, p.zero(), a)
    var bz = advance(p, p.zero(), b)
    e = p.variable(p.eq(az, bz))
    var back = flip(p, az, p.app(p.use(FROM_ZERO), a))
    var init = chain(p, a, back, chain(p, az, e, p.app(p.use(FROM_ZERO), b)))
    base = p.lams([a, b, e], init)
    var left = advance(p, s, a)
    h = p.variable(p.eq(left, advance(p, s, b)))
    back = flip(p, left, p.apps(p.use(SHIFT), [a, n]))
    var ss = chain(
        p, succ(p, an), back, chain(p, left, h, p.apps(p.use(SHIFT), [b, n]))
    )
    eq = congruent(p, x, pred(p, x), succ(p, an), ss)
    step = p.lams([a, b, h], p.apps(ih, [a, b, eq]))
    var cancel_left = len(p.roots)
    p.roots.append(induction(p, n, body, base, ih, step))
    return cancel_left

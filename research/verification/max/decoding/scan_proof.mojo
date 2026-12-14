"""From a literal early exit with a default to the weighted graph result."""

from syntax import Terms, CASE
from logic import advance, le, nat_fn, succ
from deduction import cases, chain, congruent, flip, induction, refl, transport
from rejection import first, forward, maximal, scan, tail
import bounds
import extremum
import order

comptime LOOP = 11
comptime PREFIX = 12
comptime IN_RANGE = 13
comptime IS_MAX = 14
comptime EQUAL = 15


def _alignment(mut p: Terms, m: Int, pos: Int, row: Int) -> Int:
    var j = p.n()
    return p.pi(j, p.eq(p.app(m, advance(p, pos, j)), p.app(row, j)))


def _loop(mut p: Terms):
    # The unscanned suffix need only agree pointwise. No function
    # extensionality is required. Keep the original default on recursion.
    var n = p.n()
    var m = nat_fn(p)
    var pos = p.n()
    var d = p.n()
    var r = nat_fn(p)
    var aligned = p.variable(_alignment(p, m, pos, r))
    var initial = p.variable(p.eq(d, advance(p, pos, n)))
    var old = forward(p, n, m, pos, d)
    var wanted = advance(p, pos, first(p, n, r))
    var claim = p.pis([m, pos, d, r, initial, aligned], p.eq(old, wanted))

    var end = p.variable(p.eq(d, pos))
    var base = p.lams([m, pos, d, r, end, aligned], end)
    var prior = p.variable(claim)
    var next_pos = succ(p, pos)
    var same_default = p.variable(p.eq(d, advance(p, next_pos, n)))
    var j = p.n()
    var shifted = p.lam(j, p.app(aligned, succ(p, j)))
    var rest = tail(p, r)
    var continues = p.apps(prior, [m, next_pos, d, rest, same_default, shifted])

    # Replace the loop's head read by the suffix head. Split on that bit.
    var z = p.zero()
    var h = p.n()
    var after = forward(p, n, m, next_pos, d)
    var test = p.add(CASE, h, after, pos)
    var same_head = congruent(p, h, test, p.app(m, pos), p.app(aligned, z))
    var count = p.add(CASE, h, succ(p, first(p, n, rest)), z)
    var conditional = p.eq(test, advance(p, pos, count))
    var by_bit = cases(p, h, conditional, continues, refl(p, pos))
    var answer = p.app(by_bit, p.app(r, z))
    var result = chain(p, forward(p, succ(p, n), m, pos, d), same_head, answer)
    var step = p.lams([m, pos, d, r, same_default, aligned], result)
    p.roots.append(induction(p, n, claim, base, prior, step))


def _scan(mut p: Terms):
    var n = p.n()
    var m = nat_fn(p)
    var j = p.n()
    var zero = p.zero()
    var origin = p.use(order.FROM_ZERO)
    var offset = advance(p, zero, n)
    var start = flip(p, offset, p.app(origin, n))
    var x = p.n()
    var reads = congruent(
        p, x, p.app(m, x), advance(p, zero, j), p.app(origin, j)
    )
    var run = p.apps(p.use(LOOP), [n, m, zero, n, m, start, p.lam(j, reads)])
    var length = first(p, n, m)
    var result = chain(p, scan(p, n, m), run, p.app(origin, length))
    p.roots.append(p.lams([n, m], result))


def _equivalence(mut p: Terms):
    var n = p.n()
    var m = nat_fn(p)
    var i = p.n()
    var x = p.n()
    var eq = p.apps(p.use(PREFIX), [n, m])
    var back = flip(p, scan(p, n, m), eq)
    var bound = p.apps(p.use(bounds.VALID), [n, m])
    var maximal_f = p.apps(p.use(extremum.MAXIMUM), [n, m])
    p.roots.append(p.lams([n, m], transport(p, x, le(p, x, n), back, bound)))
    p.roots.append(
        p.lams([n, m], transport(p, x, maximal(p, n, m, x), back, maximal_f))
    )
    var valid = p.variable(le(p, i, n))
    var best = p.variable(maximal(p, n, m, i))
    var unique = p.apps(p.use(extremum.UNIQUE), [n, m, i, valid, best])
    p.roots.append(p.lams([n, m, i, valid, best], chain(p, i, unique, back)))


def proofs() -> Terms:
    var p = extremum.proofs()
    _loop(p)
    _scan(p)
    _equivalence(p)
    return p^

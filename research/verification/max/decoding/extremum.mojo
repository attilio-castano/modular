"""The first rejection uniquely maximizes MAX's weighted sentinel row."""

from syntax import Terms
from logic import either, falsehood, le, lt, nat_fn, succ
from deduction import (
    cases,
    congruent,
    induction,
    inject,
    refl,
    split,
    transport,
)
from rejection import dominates, first, maximal, tail, weight
import bounds
import order

comptime STRICT = 8
comptime MAXIMUM = 9
comptime UNIQUE = 10


def _same(mut p: Terms, n: Int, m: Int) -> Int:
    var zero = p.zero()
    var w = weight(p, n, m, zero)
    var hit = inject(p, p.eq(zero, zero), lt(p, w, w), refl(p, zero), True)
    return p.lam(p.variable(le(p, zero, n)), hit)


def _empty(mut p: Terms, m: Int) -> Int:
    var zero = p.zero()
    var i = p.n()
    var h = p.variable(falsehood(p))
    var goal = dominates(p, zero, m, zero, i)
    var absurd = p.app(h, dominates(p, zero, m, zero, succ(p, i)))
    var other = p.lam(h, p.app(absurd, h))
    return p.lam(m, cases(p, i, goal, _same(p, zero, m), other))


def _hit(mut p: Terms, k: Int, m: Int, bit: Int, eq: Int) -> Int:
    # Column 0 scores k+2. Every valid successor is a column of a
    # shorter row, so its weight is bounded by k+1.
    var n = succ(p, k)
    var zero = p.zero()
    var i = p.n()
    var x = p.n()
    var r = tail(p, m)
    var valid = p.variable(le(p, i, k))
    var bound = p.apps(p.use(bounds.BOUND), [k, r, i, valid])
    var w = weight(p, k, r, i)
    var here = bounds.head_weight(p, k, bit, eq)
    var lower = transport(p, x, lt(p, w, x), here, bound)
    var smaller = lt(p, w, weight(p, n, m, zero))
    var right = inject(p, p.eq(succ(p, i), zero), smaller, lower, False)
    var at_zero = cases(
        p, i, dominates(p, n, m, zero, i), _same(p, n, m), p.lam(valid, right)
    )
    var winners = p.pi(i, dominates(p, n, m, x, i))
    return transport(
        p, x, winners, bounds.head_count(p, k, m, bit, eq), at_zero
    )


def _miss(mut p: Terms, k: Int, m: Int, eq: Int, prior: Int) -> Int:
    # The prefix extends by one. Its positive score beats the leading
    # zero, and every other comparison follows by induction on the tail.
    var n = succ(p, k)
    var zero = p.zero()
    var i = p.n()
    var x = p.n()
    var r = tail(p, m)
    var f = first(p, k, r)
    var sf = succ(p, f)
    var win = weight(p, k, r, f)
    var positive = p.apps(p.use(bounds.POSITIVE), [k, r])
    var head = bounds.head_weight(p, k, zero, eq)
    var beat_zero = transport(p, x, lt(p, x, win), head, positive)
    var front = inject(
        p, p.eq(zero, sf), lt(p, weight(p, n, m, zero), win), beat_zero, False
    )
    var base = p.lam(p.variable(le(p, zero, n)), front)
    var valid = p.variable(le(p, i, k))
    var old = p.apps(prior, [r, i, valid])
    var same = p.eq(succ(p, i), sf)
    var less = lt(p, weight(p, k, r, i), win)
    var e = p.variable(p.eq(i, f))
    var smaller = p.variable(less)
    var raised = congruent(p, x, succ(p, x), i, e)
    var left = p.lam(e, inject(p, same, less, raised, True))
    var right = p.lam(smaller, inject(p, same, less, smaller, False))
    var rest = p.apps(old, [either(p, same, less), left, right])
    var step = cases(p, i, dominates(p, n, m, sf, i), base, p.lam(valid, rest))
    var winners = p.pi(i, dominates(p, n, m, x, i))
    return transport(p, x, winners, bounds.head_count(p, k, m, zero, eq), step)


def _strict(mut p: Terms):
    var k = p.n()
    var i = p.n()
    var m = nat_fn(p)
    var property_ = p.pis([m, i], dominates(p, k, m, first(p, k, m), i))
    var h = p.variable(property_)
    var n = succ(p, k)
    var head = p.app(m, p.zero())
    var z = p.n()
    var no = p.variable(p.eq(p.zero(), head))
    var yes = p.variable(p.eq(succ(p, z), head))
    var miss = p.lam(no, _miss(p, k, m, no, h))
    var hit = p.lam(yes, _hit(p, k, m, succ(p, z), yes))
    var target = p.pi(i, dominates(p, n, m, first(p, n, m), i))
    var step = p.lam(m, split(p, head, target, z, miss, hit))
    p.roots.append(induction(p, k, property_, _empty(p, m), h, step))


def _maximum(mut p: Terms):
    # A purported improvement at i gives a contradiction in either case.
    var n = p.n()
    var m = nat_fn(p)
    var i = p.n()
    var f = first(p, n, m)
    var win = weight(p, n, m, f)
    var w = weight(p, n, m, i)
    var valid = p.variable(le(p, i, n))
    var better = p.variable(lt(p, win, w))
    var disj = p.apps(p.use(STRICT), [n, m, i, valid])
    var equal = p.variable(p.eq(i, f))
    var x = p.n()
    var impossible = transport(
        p, x, lt(p, win, weight(p, n, m, x)), equal, better
    )
    var asym = p.use(order.ASYMMETRY)
    var left = p.lam(equal, p.apps(asym, [win, win, impossible, impossible]))
    var lower = p.variable(lt(p, w, win))
    var right = p.lam(lower, p.apps(asym, [win, w, lower, better]))
    var result = p.apps(disj, [falsehood(p), left, right])
    p.roots.append(p.lams([n, m, i, valid, better], result))


def _unique(mut p: Terms):
    # A valid maximizer cannot satisfy the strictly-smaller branch.
    var n = p.n()
    var m = nat_fn(p)
    var i = p.n()
    var f = first(p, n, m)
    var valid = p.variable(le(p, i, n))
    var maximal_i = p.variable(maximal(p, n, m, i))
    var disj = p.apps(p.use(STRICT), [n, m, i, valid])
    var eq = p.eq(i, f)
    var e = p.variable(eq)
    var lower = p.variable(lt(p, weight(p, n, m, i), weight(p, n, m, f)))
    var bound = p.apps(p.use(bounds.VALID), [n, m])
    var right = p.lam(lower, p.apps(maximal_i, [f, bound, lower, eq]))
    var result = p.apps(disj, [eq, p.lam(e, e), right])
    p.roots.append(p.lams([n, m, i, valid, maximal_i], result))


def proofs() -> Terms:
    var p = bounds.proofs()
    _strict(p)
    _maximum(p)
    _unique(p)
    return p^

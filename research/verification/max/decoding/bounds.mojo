"""Induction on a row and bounds on the descending masked weights."""

from syntax import Terms, CASE
from logic import falsehood, implies, le, lt, nat_fn, succ
from rejection import first, tail, weight
from deduction import congruent, induction, cases, refl, split, transport
import order

comptime VALID = 5
comptime POSITIVE = 6
comptime BOUND = 7


def head_count(mut p: Terms, k: Int, m: Int, bit: Int, eq: Int) -> Int:
    """Expose the leading bit of the prefix count of a row of length S k."""
    var x = p.n()
    var next_count = succ(p, first(p, k, tail(p, m)))
    return congruent(p, x, p.add(CASE, x, next_count, p.zero()), bit, eq)


def head_weight(mut p: Terms, k: Int, bit: Int, eq: Int) -> Int:
    """Expose the leading bit in the weight at column zero."""
    var x = p.n()
    var top = succ(p, succ(p, k))
    return congruent(p, x, p.add(CASE, x, p.zero(), top), bit, eq)


def _valid(mut p: Terms):
    var k = p.n()
    var m = nat_fn(p)
    var zero = p.zero()
    var base = p.lam(m, refl(p, zero))
    var claim = p.pi(m, le(p, first(p, k, m), k))
    var h = p.variable(claim)
    var n = succ(p, k)
    var head = p.app(m, zero)
    var q = p.n()
    var x = p.n()
    var yes = p.variable(p.eq(succ(p, q), head))
    var no = p.variable(p.eq(zero, head))
    var target = le(p, x, n)
    var hit = transport(
        p, x, target, head_count(p, k, m, succ(p, q), yes), refl(p, zero)
    )
    var rest = p.app(h, tail(p, m))
    var miss = transport(p, x, target, head_count(p, k, m, zero, no), rest)
    var goal = le(p, first(p, n, m), n)
    var next_case = split(p, head, goal, q, p.lam(no, miss), p.lam(yes, hit))
    p.roots.append(induction(p, k, claim, base, h, p.lam(m, next_case)))


def _positive(mut p: Terms):
    var k = p.n()
    var m = nat_fn(p)
    var zero = p.zero()
    var unit = refl(p, zero)
    var claim = p.pi(m, lt(p, zero, weight(p, k, m, first(p, k, m))))
    var h = p.variable(claim)
    var n = succ(p, k)
    var head = p.app(m, zero)
    var q = p.n()
    var x = p.n()
    var yes = p.variable(p.eq(succ(p, q), head))
    var no = p.variable(p.eq(zero, head))
    var target = lt(p, zero, weight(p, n, m, x))
    var here = transport(
        p, x, lt(p, zero, x), head_weight(p, k, succ(p, q), yes), unit
    )
    var hit = transport(
        p, x, target, head_count(p, k, m, succ(p, q), yes), here
    )
    var rest = p.app(h, tail(p, m))
    var miss = transport(p, x, target, head_count(p, k, m, zero, no), rest)
    var goal = lt(p, zero, weight(p, n, m, first(p, n, m)))
    var next_case = split(p, head, goal, q, p.lam(no, miss), p.lam(yes, hit))
    p.roots.append(
        induction(p, k, claim, p.lam(m, unit), h, p.lam(m, next_case))
    )


def _within(mut p: Terms, k: Int, m: Int, i: Int) -> Int:
    return le(p, weight(p, k, m, i), succ(p, k))


def _bound(mut p: Terms):
    # At n=0 the sentinel is the only valid column.
    var k = p.n()
    var m = nat_fn(p)
    var i = p.n()
    var zero = p.zero()
    var unit = refl(p, zero)
    var impossible = p.variable(falsehood(p))
    var row = implies(p, le(p, i, zero), _within(p, zero, m, i))
    var first_cell = p.lam(p.variable(le(p, zero, zero)), unit)
    var beyond = p.lam(
        impossible, p.app(impossible, _within(p, zero, m, succ(p, i)))
    )
    var base = p.lam(m, cases(p, i, row, first_cell, beyond))
    var claim = p.pis([m, i, p.variable(le(p, i, k))], _within(p, k, m, i))
    var h = p.variable(claim)
    var n = succ(p, k)
    # At column zero the weight is zero or S n. In the tail use the
    # inductive bound and then weaken it by one.
    var z = p.n()
    var w = p.add(CASE, z, zero, succ(p, n))
    var head = p.app(
        cases(
            p,
            z,
            le(p, w, succ(p, n)),
            unit,
            p.app(p.use(order.SELF), succ(p, n)),
        ),
        p.app(m, zero),
    )
    first_cell = p.lam(p.variable(le(p, zero, n)), head)
    var valid = p.variable(le(p, i, k))
    var rest = tail(p, m)
    var bound = p.apps(h, [rest, i, valid])
    var weak = p.apps(
        p.use(order.WEAKEN), [succ(p, n), weight(p, k, rest, i), bound]
    )
    var step = p.lam(valid, weak)
    row = implies(p, le(p, i, n), _within(p, n, m, i))
    var result = p.lam(m, cases(p, i, row, first_cell, step))
    p.roots.append(induction(p, k, claim, base, h, result))


def proofs() -> Terms:
    var p = order.proofs()
    _valid(p)
    _positive(p)
    _bound(p)
    return p^

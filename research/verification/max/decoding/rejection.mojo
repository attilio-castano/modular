"""Three mathematical objects. The graph supplies a score per column,
the specification counts a prefix, and the early-exit loop reads a row.
"""

from syntax import Terms, CASE, REC
from logic import either, falsehood, implies, le, lt, nat_fn, remaining, succ


def tail(mut t: Terms, mask: Int) -> Int:
    var i = t.n()
    return t.lam(i, t.app(mask, succ(t, i)))


def first(mut t: Terms, n: Int, mask: Int) -> Int:
    """Number of leading zero bits among the first n entries."""
    var base = t.lam(nat_fn(t), t.zero())
    var count = t.variable(t.pi(nat_fn(t), t.nat()))
    var row = nat_fn(t)
    var rest = t.app(count, tail(t, row))
    var step = t.lams(
        [t.n(), count, row],
        t.add(CASE, t.app(row, t.zero()), succ(t, rest), t.zero()),
    )
    return t.app(t.add(REC, n, base, step), mask)


def weight(mut t: Terms, n: Int, mask: Int, i: Int) -> Int:
    """(n+1-i) * bit[i] for i<n and 1 at i=n. Only i<=n is observed."""
    var left = remaining(t, n, i)
    var masked = t.add(CASE, t.app(mask, i), t.zero(), succ(t, left))
    return t.add(CASE, left, t.one(), masked)


def forward(mut t: Terms, n: Int, mask: Int, start: Int, default: Int) -> Int:
    """Run n iterations from start, returning the first hit or default."""
    var base = t.lam(t.n(), default)
    var rest = nat_fn(t)
    var i = t.n()
    var step = t.lams(
        [t.n(), rest, i],
        t.add(CASE, t.app(mask, i), t.app(rest, succ(t, i)), i),
    )
    return t.app(t.add(REC, n, base, step), start)


def scan(mut t: Terms, n: Int, mask: Int) -> Int:
    return forward(t, n, mask, t.zero(), n)


def dominates(mut t: Terms, n: Int, m: Int, winner: Int, i: Int) -> Int:
    """Every in-bounds i is the winner or has strictly smaller weight."""
    var less = lt(t, weight(t, n, m, i), weight(t, n, m, winner))
    return implies(t, le(t, i, n), either(t, t.eq(i, winner), less))


def maximal(mut t: Terms, n: Int, m: Int, candidate: Int) -> Int:
    """No valid column has a strictly larger score. Allow any tie policy."""
    var i = t.n()
    var better = lt(t, weight(t, n, m, candidate), weight(t, n, m, i))
    return t.pis([i, t.variable(le(t, i, n)), t.variable(better)], falsehood(t))

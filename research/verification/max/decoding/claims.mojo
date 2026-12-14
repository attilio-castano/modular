"""Closed goals, reconstructed without proof terms or the proof producer."""

from syntax import Terms
from arithmetic import arithmetic, capacity
from logic import advance, falsehood, le, lt, nat_fn, succ
from rejection import dominates, first, forward, maximal, scan, weight


def bounds() -> Terms:
    """The prefix count is valid. Its score is positive. No weight exceeds n+1.
    """
    var t = arithmetic()
    var n = t.n()
    var m = nat_fn(t)
    var i = t.n()
    var k = first(t, n, m)
    t.roots.append(t.pis([n, m], le(t, k, n)))
    t.roots.append(t.pis([n, m], lt(t, t.zero(), weight(t, n, m, k))))
    t.roots.append(
        t.pis(
            [n, m, i, t.variable(le(t, i, n))],
            le(t, weight(t, n, m, i), succ(t, n)),
        )
    )
    return t^


def extremum() -> Terms:
    """The longest accepted prefix is the unique weighted ArgMax."""
    var t = bounds()
    var n = t.n()
    var m = nat_fn(t)
    var i = t.n()
    var k = first(t, n, m)
    t.roots.append(t.pis([n, m, i], dominates(t, n, m, k, i)))
    t.roots.append(t.pis([n, m], maximal(t, n, m, k)))
    t.roots.append(
        t.pis(
            [n, m, i, t.variable(le(t, i, n)), t.variable(maximal(t, n, m, i))],
            t.eq(i, k),
        )
    )
    return t^


def equivalence() -> Terms:
    """Run the forward loop on the actual row. Compare any maximizer with it."""
    var t = extremum()
    var n = t.n()
    var m = nat_fn(t)
    var offset = t.n()
    var default = t.n()
    var suffix = nat_fn(t)
    var j = t.n()
    var read = t.app(m, advance(t, offset, j))
    var aligned = t.pi(j, t.eq(read, t.app(suffix, j)))
    var initial = t.eq(default, advance(t, offset, n))
    var value = forward(t, n, m, offset, default)
    var expected = advance(t, offset, first(t, n, suffix))
    t.roots.append(
        t.pis(
            [
                n,
                m,
                offset,
                default,
                suffix,
                t.variable(initial),
                t.variable(aligned),
            ],
            t.eq(value, expected),
        )
    )
    var result = scan(t, n, m)
    t.roots.append(t.pis([n, m], t.eq(result, first(t, n, m))))
    t.roots.append(t.pis([n, m], le(t, result, n)))
    t.roots.append(t.pis([n, m], maximal(t, n, m, result)))
    var i = t.n()
    t.roots.append(
        t.pis(
            [n, m, i, t.variable(le(t, i, n)), t.variable(maximal(t, n, m, i))],
            t.eq(i, result),
        )
    )
    return t^


def limits() -> Terms:
    """Abstract limits support both signed graph indices and cache counts."""
    var t = equivalence()
    var n = t.n()
    var m = nat_fn(t)
    var i = t.n()
    var pos = t.n()
    var limit = t.n()
    var u = succ(t, n)
    capacity(t, n, i, pos, limit)
    t.roots.append(
        t.pis(
            [
                n,
                m,
                i,
                limit,
                t.variable(le(t, i, n)),
                t.variable(le(t, u, limit)),
            ],
            le(t, weight(t, n, m, i), limit),
        )
    )
    var result = scan(t, n, m)
    t.roots.append(
        t.pis([n, m, limit, t.variable(le(t, n, limit))], le(t, result, limit))
    )
    t.roots.append(
        t.pis(
            [n, m, limit, t.variable(le(t, u, limit))],
            le(t, succ(t, result), limit),
        )
    )
    t.roots.append(
        t.pis(
            [n, m, pos, limit, t.variable(le(t, advance(t, pos, u), limit))],
            le(t, advance(t, pos, succ(t, result)), limit),
        )
    )
    return t^

"""Distinguish a target prefix from maximal progress.

In an unpadded row the block driver's default absence test counts every
draft equal to an in-vocabulary marker. An independently supplied flag
can convey information that a token-only predicate cannot recover.
"""

from syntax import Terms, CASE, REC
from logic import advance, falsehood, nat_fn, succ
from sequences import different
from rejection import first, scan
import driver


def hits(mut t: Terms, n: Int, row: Int, mark: Int) -> Int:
    """Natural-valued sum of the equality bits on columns 0 through n-1."""
    var i = t.n()
    var acc = t.n()
    var bit = different(t, t.app(row, i), mark)
    var step = t.lams([i, acc], t.add(CASE, bit, succ(t, acc), acc))
    return t.add(REC, n, t.zero(), step)


def absent(mut t: Terms, n: Int, row: Int, mark: Int) -> Int:
    var count = hits(t, n, row, mark)
    return t.add(CASE, different(t, count, n), t.one(), t.zero())


def mismatch(mut t: Terms, row: Int) -> Int:
    """The unbudgeted greedy comparison if every proposal is on target."""
    var i = t.n()
    var token = t.app(row, i)
    return t.lam(i, different(t, token, token))


def required(mut t: Terms):
    """For every marker and positive width, compute the two block outcomes."""
    var n = t.n()
    var m = t.n()
    var row = t.lam(t.n(), m)
    var mask = mismatch(t, row)
    t.roots.append(t.pis([m, n], t.eq(hits(t, n, row, m), n)))
    t.roots.append(t.pis([m, n], t.eq(absent(t, n, row, m), t.one())))
    t.roots.append(t.pis([m, n], t.eq(first(t, n, mask), n)))
    t.roots.append(t.pis([m, n], t.eq(scan(t, n, mask), n)))
    var width = succ(t, n)
    var raw = scan(t, width, mask)
    var bonus = t.n()
    var prior = t.n()
    var z = t.zero()
    for explicit in range(2):
        var flag = z if explicit else absent(t, width, row, m)
        var keep = width if explicit else z
        var token = bonus if explicit else m
        var length = succ(t, keep)
        var spec: List[Int] = [keep, token, length, advance(t, prior, length)]
        for f in range(4):
            var actual = driver.observe(
                t, f, width, width, flag, z, raw, row, bonus, t.one(), prior
            )
            t.roots.append(t.pis([m, n, bonus, prior], t.eq(actual, spec[f])))

    # For any fixed width and marker, the same vector cannot certify
    # absence for padding and presence for every legal proposal vector.
    var classifier = t.variable(t.pi(nat_fn(t), t.nat()))
    var x = nat_fn(t)
    var padding = t.variable(t.eq(t.app(classifier, row), t.one()))
    var real = t.variable(t.pi(x, t.eq(t.app(classifier, x), z)))
    t.roots.append(t.pis([m, classifier, padding, real], falsehood(t)))

"""Unbounded induction, followed by separately evaluated small instances."""

from std.testing import assert_equal
from kernel import ACCEPTED, MISMATCH, check
from syntax import CASE, Terms
from logic import pred, succ
from deduction import refl
from rejection import weight, first, scan
import claims
import bounds


def _row(mut t: Terms, length: Int, bits: Int) -> Int:
    var j = t.n()
    var at = j
    var positions = List[Int]()
    for _ in range(length):
        positions.append(at)
        at = pred(t, at)
    var body = t.one()
    for d in range(length):
        var i = length - 1 - d
        var bit = t.one() if bits & (1 << i) else t.zero()
        body = t.add(CASE, positions[i], bit, body)
    return t.lam(j, body)


def _evaluate(n: Int, bits: Int) raises:
    var t = Terms()
    var p = Terms()
    var m = _row(t, n, bits)
    var indices: List[Int] = [t.zero()]
    for i in range(n + 1):
        indices.append(succ(t, indices[i]))
    var best = -1
    var column = -1
    for i in range(n + 1):
        var score = n + 1 - i if i == n or bits & (1 << i) else 0
        var w = weight(t, indices[n], m, indices[i])
        t.roots.append(t.eq(w, indices[score]))
        var value = p.zero()
        for _ in range(score):
            value = succ(p, value)
        p.roots.append(refl(p, value))
        if score > best:
            column = i
            best = score
    var result = p.zero()
    for _ in range(column):
        result = succ(p, result)
    for term in [first(t, indices[n], m), scan(t, indices[n], m)]:
        t.roots.append(t.eq(term, indices[column]))
        p.roots.append(refl(p, result))
    assert_equal(check(p, t, 10_000_000), ACCEPTED)
    p.roots[len(p.roots) - 1] = refl(p, succ(p, result))
    assert_equal(check(p, t, 10_000_000), MISMATCH)


def run() raises:
    var p = bounds.proofs()
    var t = claims.bounds()
    assert_equal(check(p, t, 12_000_000), ACCEPTED)
    _evaluate(0, 0)
    for bits in range(128):
        _evaluate(7, bits)
    print("PASS range, positivity, weight bound and 129 literal rows")


def main() raises:
    run()

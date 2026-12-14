"""Check natural-valued tokens, independently verified lengths and a bad fill."""

from std.testing import assert_equal
from kernel import check, ACCEPTED, MISMATCH
from syntax import Terms, CASE
from logic import falsehood, implies, le, nat_fn
from projection import numeral
from rejection import scan
from deduction import refl
import budget
import budget_proof
import claims
import scan_proof


def _bits(mut t: Terms, bits: Int) -> Int:
    from logic import pred

    var i = t.n()
    var j = i
    var offsets: List[Int] = [i]
    for _ in range(3):
        j = pred(t, j)
        offsets.append(j)
    var word = t.zero()
    for k in range(4):
        var slot = 3 - k
        word = t.add(CASE, offsets[slot], numeral(t, (bits >> slot) & 1), word)
    return t.lam(i, word)


def _rows() raises:
    for d in range(8):
        var p = Terms()
        var t = Terms()
        var n = numeral(t, 3)
        var draft = _bits(t, d)
        for v in range(16):
            var target = _bits(t, v)
            for length in range(4):
                var k = 0
                while k < length and ((d ^ v) >> k) & 1 == 0:
                    k += 1
                var m = budget.mask(t, numeral(t, length), draft, target)
                var raw = scan(t, n, m)
                t.roots.append(t.eq(raw, numeral(t, k)))
                p.roots.append(refl(p, numeral(p, k)))
                var last = (v >> k) & 1
                t.roots.append(
                    t.eq(budget.selected(t, n, target, raw), numeral(t, last))
                )
                p.roots.append(refl(p, numeral(p, last)))
        assert_equal(check(p, t, 25_000_000), ACCEPTED)


def run() raises:
    var p = scan_proof.proofs()
    var t = claims.equivalence()
    var start = len(t.roots)
    _ = budget_proof.prove(p)
    budget.required(t)
    assert_equal(len(t.roots), start + 10)
    assert_equal(check(p, t, 25_000_000), ACCEPTED)
    # Apply the placeholder refutation to the real out-of-vocabulary fill.
    var n = t.n()
    var b = t.n()
    var d = nat_fn(t)
    var y = nat_fn(t)
    var k = scan(t, n, budget.mask(t, b, d, y))
    var safe = t.pis([n, b, d, y], le(t, k, b))
    t.roots[start + 6] = implies(t, safe, falsehood(t))
    assert_equal(check(p, t, 25_000_000), MISMATCH)
    _rows()
    print(
        "PASS budget, maximal prefix, complete token sequence, in-vocabulary"
        " fill refuted, 512 literal cases"
    )


def main() raises:
    run()

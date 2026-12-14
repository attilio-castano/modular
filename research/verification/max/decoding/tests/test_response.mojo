"""Check every host stop up to width seven and the clipped-count control."""

from kernel import check, ACCEPTED, MISMATCH
from std.testing import assert_equal
from projection import numeral
from syntax import Terms
from deduction import refl
import response
import response_proof


def run() raises:
    var p = Terms()
    var t = Terms()
    response.required(t)
    response_proof.prove(p)
    assert_equal(check(p, t), ACCEPTED)
    t.roots[4] = response.clipped(t)
    assert_equal(check(p, t), MISMATCH)
    for k in range(8):
        p = Terms()
        t = Terms()
        for r in range(9):
            for e in range(9):
                var last = response.end(
                    t, numeral(t, k), numeral(t, r), numeral(t, e)
                )
                var want = min(k, min(r, e))
                t.roots.append(t.eq(last, numeral(t, want)))
                p.roots.append(refl(p, numeral(p, want)))
        assert_equal(check(p, t, 25_000_000), ACCEPTED)
    print("PASS response end, 648 stop cases and clipped count refuted")


def main() raises:
    run()

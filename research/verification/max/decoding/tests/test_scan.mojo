"""Check the unbounded theorem and challenge the statement independently."""

from std.testing import assert_equal
from std.time import perf_counter_ns
from kernel import ACCEPTED, MISMATCH, INVALID, check
from logic import nat_fn, le
from rejection import forward, maximal
import claims
import scan_proof


def run() raises:
    var t = claims.equivalence()
    var p = scan_proof.proofs()
    var start = perf_counter_ns()
    var status = check(p, t, 25_000_000)
    print(
        "loop",
        len(p.nodes),
        len(t.nodes),
        "nodes, ns",
        perf_counter_ns() - start,
        "status",
        status,
    )
    assert_equal(status, ACCEPTED)
    # A loop initialized with zero would mis-handle the all-accepted row.
    var n = t.n()
    var m = nat_fn(t)
    var i = t.n()
    var wrong = forward(t, n, m, t.zero(), t.zero())
    t.roots[scan_proof.EQUAL] = t.pis(
        [n, m, i, t.variable(le(t, i, n)), t.variable(maximal(t, n, m, i))],
        t.eq(i, wrong),
    )
    assert_equal(check(p, t, 25_000_000), MISMATCH)
    _ = p.roots.pop()
    assert_equal(check(p, t, 25_000_000), INVALID)
    print(
        "PASS loop invariant, weighted ArgMax = scan, wrong default and missing"
        " proof"
    )


def main() raises:
    run()

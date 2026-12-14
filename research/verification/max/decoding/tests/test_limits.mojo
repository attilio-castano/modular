"""The caller must provide the bound that justifies the cast or increment."""

from std.testing import assert_equal
from kernel import ACCEPTED, MISMATCH, check
from logic import advance, le, nat_fn, succ
from rejection import scan
import claims
import limits


def run() raises:
    var t = claims.limits()
    var p = limits.proofs()
    assert_equal(check(p, t, 25_000_000), ACCEPTED)
    # Reserving n slots is one short in the all-accepted case.
    var n = t.n()
    var m = nat_fn(t)
    var pos = t.n()
    var cap = t.n()
    t.roots[limits.POSITION] = t.pis(
        [n, m, pos, cap, t.variable(le(t, advance(t, pos, n), cap))],
        le(t, advance(t, pos, succ(t, scan(t, n, m))), cap),
    )
    assert_equal(check(p, t, 25_000_000), MISMATCH)
    print(
        "PASS weight, index, commit and cache-position bounds, missing bonus"
        " room"
    )


def main() raises:
    run()

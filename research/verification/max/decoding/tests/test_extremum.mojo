"""Require a constructive maximizer and uniqueness for arbitrary lengths."""

from std.testing import assert_equal
from std.time import perf_counter_ns
from kernel import ACCEPTED, MISMATCH, EXHAUSTED, check
import claims
import extremum


def run() raises:
    var p = extremum.proofs()
    var t = claims.extremum()
    var start = perf_counter_ns()
    var status = check(p, t, 25_000_000)
    print(
        "extremum",
        len(p.nodes),
        len(t.nodes),
        "nodes, ns",
        perf_counter_ns() - start,
        "status",
        status,
    )
    assert_equal(status, ACCEPTED)
    assert_equal(check(p, t, 1), EXHAUSTED)
    p.roots[extremum.UNIQUE] = p.roots[extremum.MAXIMUM]
    assert_equal(check(p, t, 25_000_000), MISMATCH)
    print(
        "PASS strict domination, existence and uniqueness for arbitrary masks"
    )


def main() raises:
    run()

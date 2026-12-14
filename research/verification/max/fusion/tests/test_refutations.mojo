"""A route denial is a proof. Challenge the side, output, request and proof."""

from std.testing import assert_equal
from intent import goal
from kernel import ACCEPTED, INVALID, MISMATCH, EXHAUSTED
import admission
from syntax import Terms
from admission import FUEL
from model import graph, Pair, Site
from obligations import route_claim
import counterexample


def _status(p: Terms, claim: Terms, fuel: Int = FUEL) -> Int:
    return admission.refute(p, claim, fuel).status


def main() raises:
    var q = goal("examples/aba.request")
    var pair = graph("examples/si32.graph")
    var original = route_claim(pair, q, 0, False)
    assert_equal(
        _status(counterexample.proof(pair, q, 0, False), original), INVALID
    )
    pair.sites[0].field = 0
    pair.sites[0].forwarded = 0
    var p = counterexample.proof(pair, q, 0, True)
    var g = route_claim(pair, q, 0, True)
    assert_equal(_status(p, g), ACCEPTED)
    assert_equal(_status(p, g, 1), EXHAUSTED)
    assert_equal(_status(p, original), MISMATCH)
    assert_equal(_status(p, route_claim(pair, q, 0, False)), MISMATCH)
    assert_equal(_status(p, route_claim(pair, q, 1, True)), MISMATCH)
    assert_equal(_status(p, route_claim(pair, q, 2, True)), ACCEPTED)
    assert_equal(
        _status(p, route_claim(pair, q, 3, True)), admission.NOT_CHECKED
    )
    assert_equal(
        _status(p, route_claim(pair, q, -1, True)), admission.NOT_CHECKED
    )
    q[0] = 1
    assert_equal(_status(p, route_claim(pair, q, 0, True)), MISMATCH)
    p.roots[0] = -1
    assert_equal(_status(p, g), INVALID)

    # Both orders of unequal source codes. Also exercise the general
    # projection witnesses when the two-source fixture is unavailable.
    for count in [1, 2, 3, 12]:
        for source in range(count):
            for wanted in range(count):
                for field in [0, 1]:
                    var site = Site(
                        source,
                        source,
                        field,
                        0,
                        1,
                        0,
                        0,
                        source,
                        source,
                        field,
                        field,
                        0,
                        1,
                    )
                    var test = Pair(count, 1, [site], [0], [0])
                    for side in [False, True]:
                        var proof = counterexample.proof(
                            test, [wanted], 0, side
                        )
                        var obligation = route_claim(test, [wanted], 0, side)
                        var status = _status(proof, obligation, FUEL)
                        assert_equal(
                            status,
                            INVALID if source == wanted
                            and field == 1 else ACCEPTED,
                        )
    print(
        "PASS explicit refutations and wrong-side, output, request and proof"
        " controls"
    )

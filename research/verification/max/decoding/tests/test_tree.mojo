"""General binary reduction laws independent of all sampling assumptions."""

from std.testing import assert_equal
from kernel import ACCEPTED, INVALID, check
import claims
import limits
import schedule
import tree_proof
import tree_examples


def run() raises:
    var t = claims.limits()
    schedule.required(t)
    var p = limits.proofs()
    _ = tree_proof.prove(p, limits.TRANSITIVE)
    schedule.examples(t)
    tree_examples.prove(p, limits.SMALLER)
    var status = check(p, t, 25_000_000)
    print("tree", status, len(p.nodes), len(t.nodes))
    assert_equal(status, ACCEPTED)
    _ = p.roots.pop()
    assert_equal(check(p, t, 25_000_000), INVALID)
    print(
        "PASS covered reduction trees exist for every score, missing coverage"
        " refuted"
    )


def main() raises:
    run()

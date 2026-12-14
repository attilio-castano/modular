"""Check the implication and challenge the calibration with perturbed rows."""

from std.testing import assert_equal
from std.time import perf_counter_ns
from kernel import ACCEPTED, INVALID, MISMATCH, EXHAUSTED, check
from admission import FUEL
import calibration
import decode_proof


def main() raises:
    for minimum in [False, True]:
        var rows = calibration.inputs(minimum)
        var p = decode_proof.proof(minimum)
        var g = calibration.required(rows, minimum)
        var start = perf_counter_ns()
        var status = check(p, g, FUEL)
        print(
            "minimum",
            minimum,
            "nodes",
            len(p.nodes),
            len(g.nodes),
            "check ns",
            perf_counter_ns() - start,
            "status",
            status,
        )
        assert_equal(status, ACCEPTED)
        assert_equal(check(p, g, 1), EXHAUSTED)
        assert_equal(check(decode_proof.proof(not minimum), g, FUEL), MISMATCH)
        for t in range(8):
            var pair = calibration.select(rows[t], minimum)
            assert_equal(Int(pair[0]), 15 - t if minimum else 8 + t)
            assert_equal(Int(pair[1]), t)
        # A later tie leaves the route unchanged, an earlier tie changes it.
        rows[2][15] = rows[2][2]
        assert_equal(
            check(p, calibration.required(rows, minimum), FUEL), ACCEPTED
        )
        rows[2][1] = rows[2][2]
        assert_equal(
            check(p, calibration.required(rows, minimum), FUEL), MISMATCH
        )
        rows[2][1] = -1
        assert_equal(
            check(p, calibration.required(rows, minimum), FUEL), INVALID
        )
        # Alter just a score. The indices are still all correct.
        rows = calibration.inputs(minimum)
        rows[1][1] = rows[0][0]
        assert_equal(
            check(p, calibration.required(rows, minimum), FUEL), MISMATCH
        )
    print("PASS one-input completeness for scalar ArgMax and ArgMin")

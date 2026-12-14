"""Run all native proof checks with one client compilation."""

import test_execution
import test_handoff
import test_order
import test_bounds
import test_extremum
import test_scan
import test_limits
import test_driver
import test_budget
import test_effects
import test_fingerprint
import test_response
import test_tree
import test_projection
import test_scope


def main() raises:
    test_execution.main()
    test_order.run()
    test_handoff.run()
    test_bounds.run()
    test_extremum.run()
    test_scan.run()
    test_limits.run()
    test_driver.run()
    test_budget.run()
    test_effects.run()
    test_fingerprint.run()
    test_response.run()
    test_tree.run()
    test_projection.main()
    test_scope.main()

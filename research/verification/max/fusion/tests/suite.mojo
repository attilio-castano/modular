"""Run the native proof tests with no compiler checkout or external prover."""

import test_calibration
import test_direct
import test_evidence
import test_laws
import test_refutations


def main() raises:
    test_laws.main()
    test_calibration.main()
    test_direct.main()
    test_evidence.main()
    test_refutations.main()

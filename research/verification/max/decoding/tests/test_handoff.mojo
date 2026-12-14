from std.testing import assert_equal
import admission
from kernel import check, ACCEPTED, MISMATCH
from arithmetic import arithmetic
import order
import scatter
import scatter_proof
import handoff
import handoff_proof


def run() raises:
    var p = order.proofs()
    var correction = handoff_proof.laws(p)
    var t = arithmetic()
    handoff.laws(t, handoff.PREVIOUS)
    assert_equal(check(p, t, 25000000), ACCEPTED)
    for source in [handoff.CURRENT, handoff.GENERATED]:
        var wrong = arithmetic()
        handoff.laws(wrong, source)
        assert_equal(check(p, wrong, 25000000), MISMATCH)
        var no = handoff_proof.refutation(source)
        assert_equal(
            admission.refute(no, handoff.width_claim(source)).refuted(), True
        )
        assert_equal(
            admission.refute(no, handoff.width_claim(handoff.PREVIOUS)).status,
            MISMATCH,
        )
    _ = scatter_proof.prove(p, correction.cancel_right)
    scatter.required(t)
    assert_equal(check(p, t, 25000000), ACCEPTED)
    print(
        "PASS unaffected rows, order independence and conflicting writers"
        " refuted"
    )
    print("PASS unique rollback width, current and generated widths refuted")


def main() raises:
    run()

"""Exercise all proof outcomes without a compiler, model or producer."""

from std.testing import assert_equal
from syntax import Terms, REFL
from evidence import encode
from kernel import INVALID, MISMATCH, EXHAUSTED
import admission


def _bottom(mut t: Terms) -> Int:
    var x = t.variable(t.prop())
    return t.pi(x, x)


def main() raises:
    var g = Terms()
    g.roots.append(g.eq(g.zero(), g.zero()))
    var p = Terms()
    p.roots.append(p.add(REFL, p.zero()))
    var text = encode(p) + "\n"
    assert_equal(admission.replay(text, g).allows(), True)
    var limit = admission.verify(p, g, 1)
    assert_equal(limit.status, EXHAUSTED)
    assert_equal(String(limit.kind), admission.INCONCLUSIVE)
    assert_equal(limit.allows(), False)
    var malformed = admission.replay(String("1 2\n"), g)
    assert_equal(malformed.status, admission.NOT_CHECKED)
    assert_equal(String(malformed.kind), admission.INVALID_EVIDENCE)
    assert_equal(malformed.allows(), False)
    assert_equal(admission.unsupported().allows(), False)
    assert_equal(String(admission.unsupported().kind), admission.UNSUPPORTED)
    assert_equal(admission.inconclusive().allows(), False)

    # A mismatch against bottom says nothing about its truth. A separate
    # proof of bottom -> bottom establishes its negation by definition.
    var bottom = Terms()
    bottom.roots.append(_bottom(bottom))
    var wrong = admission.verify(p, bottom)
    assert_equal(wrong.status, MISMATCH)
    assert_equal(String(wrong.kind), admission.INVALID_EVIDENCE)
    assert_equal(wrong.refuted(), False)
    var no = Terms()
    var x = no.variable(_bottom(no))
    no.roots.append(no.lam(x, x))
    var result = admission.replay(encode(no) + "\n", bottom, True)
    assert_equal(result.refuted(), True)
    assert_equal(result.allows(), False)
    assert_equal(admission.refute(p, bottom).refuted(), False)
    assert_equal(admission.replay(text, g, True).refuted(), False)
    assert_equal(admission.refute(no, bottom, 1).status, EXHAUSTED)
    assert_equal(admission.verify(no, bottom).allows(), False)
    bottom.roots.append(bottom.roots[0])
    assert_equal(
        String(admission.refute(no, bottom).kind), admission.UNSUPPORTED
    )
    p.roots[0] = 100
    var broken = admission.verify(p, g)
    assert_equal(broken.status, INVALID)
    assert_equal(String(broken.kind), admission.INVALID_EVIDENCE)
    print("PASS common admission decisions")

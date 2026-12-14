"""Check the 20 pairs of statements and proofs against the archived terms."""

from std.testing import assert_equal, assert_raises
from syntax import Terms, PROP, USE
from evidence import encode
from projection import Project, decode
from fingerprint import sha256
import contracts
import admission
import construct
from test_projection import record
import handoff
import slicing


def _plan(left: Bool, right: Bool) raises -> Project:
    return decode(record(left, right), [0])


def _required(name: String, g: Project) raises -> Terms:
    if name == "marker":
        return contracts.marker_claim()
    return contracts.requested(
        g, [0], name, handoff.PREVIOUS if name == "handoff" else -1
    )


def _goldens(mut records: String, left: Bool, right: Bool) raises:
    var g = _plan(left, right)
    var names: List[String] = ["count", "tokens", "driver", "handoff", "marker"]
    for name in names:
        var observes = name in ["driver", "handoff"]
        var p = construct.claim(name, observes and left, observes and right)
        var t = _required(name, g)
        records.write(encode(p), "\n", encode(slicing.compact(t)), "\n")
        assert_equal(admission.verify(p, t).allows(), True)
        assert_equal(admission.verify(p, t, 1).kind, admission.INCONCLUSIVE)
        for other in names:
            if name != other:
                assert_equal(
                    admission.verify(p, _required(other, g)).allows(), False
                )
        var edited = p.copy()
        edited.roots[0] = edited.roots[1]
        assert_equal(admission.verify(edited, t).allows(), False)
        # The consumer must check even an unused corrupt node.
        _ = p.add(PROP, 0)
        assert_equal(admission.verify(p, t).allows(), False)


def _boundaries() raises:
    var g = _plan(False, False)
    for name in ["marker", "", "unknown", "handoff"]:
        with assert_raises():
            _ = contracts.requested(g, [0], name)
    with assert_raises():
        _ = contracts.requested(g, [0], "count", handoff.PREVIOUS)
    with assert_raises():
        _ = contracts.requested(g, [0], "handoff", 11)
    with assert_raises():
        _ = contracts.requested(g, [1], "driver")
    with assert_raises():
        _ = construct.claim("invalid")
    with assert_raises():
        _ = construct.claim("tokens", True)
    for choice in [handoff.CURRENT, handoff.GENERATED]:
        var t = contracts.requested(g, [0], "handoff", choice)
        assert_equal(
            admission.verify(construct.claim("handoff"), t).allows(), False
        )
    # A stale program can still satisfy a narrower mathematical proposition.
    g.post[18] = 7
    for name in ["count", "tokens", "driver", "handoff"]:
        assert_equal(
            admission.verify(
                construct.claim(name), _required(name, g)
            ).allows(),
            name == "count" or name == "tokens",
        )
    g.index = 0
    for name in ["count", "tokens", "driver", "handoff"]:
        assert_equal(
            admission.verify(
                construct.claim(name), _required(name, g)
            ).allows(),
            False,
        )


def _adapt() raises:
    # A legitimate optimizer may add one to the raw count before the
    # final prefill/absence selects. Those branches discard the sum.
    var original = _plan(False, False)
    var changed = original.copy()
    changed.post[5] = 5
    for name in ["driver", "handoff"]:
        var old = _required(name, original)
        var target = _required(name, changed)
        var guided = construct.claim(name, hint=changed.post)
        assert_equal(admission.verify(guided, target).allows(), True)
        assert_equal(admission.verify(guided, old).allows(), False)
        var stale = construct.claim(name, hint=original.post)
        assert_equal(admission.verify(stale, target).allows(), False)
        assert_equal(admission.verify(stale, old).allows(), True)
    changed.post[18] = 7
    var wrong = construct.claim("handoff", hint=changed.post)
    assert_equal(
        admission.verify(wrong, _required("handoff", changed)).allows(), False
    )
    with assert_raises():
        _ = construct.claim("handoff", hint=[0])
    print(
        "PASS adapted proofs for a safe edit, stale hints and wrong position"
        " refused"
    )


def main() raises:
    var malformed = Terms()
    malformed.roots = [0]
    with assert_raises():
        _ = slicing.compact(malformed)
    _ = malformed.add(USE, 0)
    with assert_raises():
        _ = slicing.compact(malformed)
    malformed.nodes[0].a = -2
    with assert_raises():
        _ = slicing.compact(malformed)
    # At 8142c33c the independent 135-root regression selected each
    # proof and goal using _golden. Hash the same ordered UTF-8 lines.
    var records = String()
    for i in range(4):
        _goldens(records, i >= 2, i % 2 == 1)
    var expected: List[UInt32] = [
        0xF5116AFC,
        0x5D4F9BD7,
        0x0C1E9E6C,
        0x1F5F9848,
        0x6A01D4FA,
        0xBE835152,
        0x074D9ABC,
        0x9F5FD6D9,
    ]
    assert_equal(sha256(records), expected)
    _boundaries()
    _adapt()
    print(
        "PASS five contracts x four gather pairs, archived goals and proofs,"
        " scope refusals"
    )

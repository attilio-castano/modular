"""Follow a decoder handoff, its reduction and two MAX optimization decisions.

In a staged source bundle, run `mojo run demo.mojo`. This tour checks
evidence. Only the live compiler experiment exercises pass continuation.
"""

from std.pathlib import Path
from std.testing import assert_equal
from arithmetic import arithmetic, capacity
from evidence import parse, unpack
from intent import goal
from kernel import INVALID, MISMATCH
from model import graph, APPROVED
from obligations import route_claim
from projection import decode, Project, MAX_WORDS
from review import review
from syntax import Terms
import admission
import contracts
import calibration
import capacity_proof
import construct
import effects
import handoff
import handoff_proof
import inspect_store
import native_block
import order
import effect_proof
import schedule
import store_proofs
import tree_examples
import tree_proof


def reduction() raises:
    print("\n2   How many drafts survived?")
    var t = arithmetic()
    capacity(t, t.n(), t.n(), t.n(), t.n())
    schedule.required(t)
    schedule.existence(t)
    var p = order.proofs()
    var laws = capacity_proof.prove(p)
    _ = tree_proof.prove(p, laws.transitive)
    tree_examples.prove(p, laws.smaller)
    var denial = p.roots.pop()
    assert_equal(admission.verify(p, t).allows(), True)
    print(
        "    VERIFIED  Every covering tree returns a maximal score. Ties are"
        " allowed."
    )
    var claim = Terms()
    claim.roots.append(schedule.without_coverage(claim))
    p.roots = [denial]
    assert_equal(admission.refute(p, claim).refuted(), True)
    print("    REFUTED   Without coverage, a leaf scoring 0 can miss a 1.")


def fusion(complete: Bool) raises:
    print("\n3   Did fusion keep the requested index?")
    var request = goal("examples/aba.request")
    var prefix = String("examples/si32")
    if complete:
        assert_equal(goal("transaction/caller.request"), request)
        prefix = "transaction/projection"
    var pair = graph(prefix + ".graph")
    var path = (
        "transaction/evidence.proof" if complete else "examples/si32.proof"
    )
    var p = unpack(Path(path).read_text())
    assert_equal(review(pair, request, p).code, APPROVED)
    print(
        "    VERIFIED  Recorded MAP routes A, B, A. Checked",
        len(p.roots),
        "judgments.",
    )
    var score, index = calibration.select(calibration.inputs()[2])
    var wrong = graph("examples/both-score.graph")
    var denial = unpack(Path("examples/both-score.refutation").read_text())
    for side in range(2):
        var claim = route_claim(wrong, request, 0, Bool(side))
        assert_equal(admission.refute(denial, claim).refuted(), True)
    print("    REFUTED   Both programs return the score on output 0.")
    print(
        "              On row 2 the score is", score, "and the index is", index
    )


def _module(name: String) raises -> String:
    return Path(String("programs/", name, ".mlir")).read_text()


def _driver(name: String, request: List[Int], complete: Bool) raises -> Project:
    if complete:
        return decode(
            native_block.project(_module("chain"), _module(name)), request
        )
    var path = (
        "examples/driver_dynamic.graph" if name
        != "wrong-position" else "examples/wrong_position.graph"
    )
    var g = decode(parse(Path(path).read_text(), MAX_WORDS), request)
    if name == "raw":
        # Add one before clamping. Later selects discard the unused sum.
        g.post[effects.WORDS + 5] = 5
    return g^


def _width(complete: Bool, source: Int) raises -> Int:
    if not complete:
        return source
    if source == handoff.CURRENT:
        return native_block.rollback_source(_module("current"))
    var next = _module("previous")
    if source == handoff.GENERATED:
        # Change one byte at the shape operand. Leave the Mojo resource alone.
        comptime READ = "@__primitive_15_async(%arg13, %25)"
        assert_equal(next.count(READ), 1)
        next = next.replace(READ, "@__primitive_15_async(%arg12, %25)")
        # The separate compiler capture changes three location references too.
        assert_equal(native_block.rollback_source(_module("generated")), source)
    return native_block.rollback_source(next)


def decoding(complete: Bool) raises:
    print("1   Same kernel, different cache position")
    var request = goal("examples/one.request")
    if complete:
        print("    Reading complete pre-JIT modules, including the next batch.")
    else:
        print(
            "    Using recorded driver projections and explicit width choices."
        )
    var g = _driver("scan", request, complete)
    var source = _width(complete, handoff.PREVIOUS)
    assert_equal(source, handoff.PREVIOUS)
    var t = contracts.requested(g, request, "handoff", source)
    var p = unpack(
        Path("programs/handoff.proof").read_text()
    ) if complete else construct.claim("handoff")
    assert_equal(admission.verify(p, t).allows(), True)
    print(
        "    VERIFIED  Count, tokens, position and handoff.",
        len(t.roots),
        "judgments.",
    )
    var optimistic = 578 + 1 + 7
    print(
        "              Staged",
        optimistic,
        "plus 1 accepted minus 7 verified gives",
        optimistic + 1 - 7,
    )
    for edit in [handoff.GENERATED, handoff.CURRENT]:
        var slot = _width(complete, edit)
        assert_equal(slot, edit)
        # Equal widths conceal both deliberately incorrect bindings.
        assert_equal(optimistic + 1 - handoff.selected(slot, 7, 7, 7), 580)
        var stale = contracts.requested(g, request, "handoff", slot)
        assert_equal(admission.verify(p, stale).status, MISMATCH)
        var file = "generated" if slot == handoff.GENERATED else "current"
        var no = unpack(
            Path(String("programs/", file, ".refutation")).read_text()
        ) if complete else handoff_proof.refutation(slot)
        assert_equal(
            admission.refute(no, handoff.width_claim(slot)).refuted(), True
        )
        var used = handoff.selected(slot, 7, 4, 8)
        print(
            "    REFUTED   Using the",
            file,
            "width",
            used,
            "would give",
            optimistic + 1 - used,
        )
    print("              All three give 580 when all widths are seven.")
    var bad = _driver("wrong-position", request, complete)
    for name in ["count", "tokens"]:
        var goals = contracts.requested(bad, request, name)
        assert_equal(
            admission.verify(construct.claim(name), goals).allows(), True
        )
    var denied = contracts.position(bad, 1)
    var witness = unpack(
        Path("programs/position.refutation").read_text()
    ) if complete else effect_proof.refute_position(bad.post, 1)
    assert_equal(admission.refute(witness, denied).refuted(), True)
    print(
        "    REFUTED   The edited position is wrong. Count and tokens still"
        " check."
    )
    var safe = _driver("raw", request, complete)
    var changed = contracts.requested(safe, request, "handoff", source)
    assert_equal(admission.verify(p, changed).allows(), False)
    var fresh = unpack(
        Path("programs/raw.proof").read_text()
    ) if complete else construct.claim("handoff", hint=safe.post)
    assert_equal(admission.verify(fresh, changed).allows(), True)
    print(
        "    VERIFIED  Adding one to the raw count is safe under the later"
        " selects."
    )
    var marker = construct.claim("marker")
    assert_equal(
        admission.verify(marker, contracts.marker_claim()).allows(), True
    )
    print(
        "    VERIFIED  A row of real marker tokens can lose progress and keep a"
        " valid prefix."
    )


def _resource(text: String) raises -> String:
    """Encode a literal fragment of the Mojo source embedded in MLIR."""
    var digits = String("0123456789ABCDEF")
    var encoded = List[UInt8]()
    for byte in text.as_bytes():
        encoded.append(digits.as_bytes()[Int(byte) >> 4])
        encoded.append(digits.as_bytes()[Int(byte) & 15])
    return String(from_utf8=Span(encoded))


def mixed_batch(complete: Bool) raises:
    print("\n4   When can the driver skip the absent-row check?")
    var request = goal("examples/one.request")
    var g = _driver("scan", request, False)
    # Case 12. Change the true operand of select(absent, prompt, accepted+1).
    assert_equal(g.post[9], 7)
    g.post[9] = 9
    effects.validate(g.post)
    if complete:
        var chain = _module("chain")
        var old = _resource("(var_____3, var_____7, var_____9)")
        var new = _resource("(var_____3, var_____9, var_____9)")
        assert_equal(chain.count(old), 1)
        var edited = chain.replace(old, new)
        var words = native_block.project(edited, _module("scan"))
        var observed = decode(words, request)
        assert_equal(observed.post, g.post)
        g = observed^
    var width = _width(complete, handoff.PREVIOUS)
    var commit = inspect_store.store_claim(g, request, width, 0, 2)
    var guard = inspect_store.condition(g.post, 0)
    var no = unpack(
        Path("programs/edits/12.refutation").read_text()
    ) if complete else store_proofs.counterexample(
        g.post, 0, [2, 3, 1, 0, 3, 5, 1, 3]
    )
    var yes = unpack(
        Path("programs/edits/12.proof").read_text()
    ) if complete else store_proofs.condition(g.post, 0)
    assert_equal(len(guard.roots), 16)
    assert_equal(admission.refute(no, commit).refuted(), True)
    assert_equal(admission.verify(yes, guard).allows(), True)
    var required = contracts.requested(g, request, "handoff", width)
    # A 16-conclusion guard is invalid as a 42-conclusion release proof.
    assert_equal(admission.verify(yes, required).status, INVALID)
    print("    REFUTED   A commit of one need not cover the prompt chunk.")
    print("              Starting at 5, the shortcut reaches 6 instead of 8.")
    print("    VERIFIED  All five stores agree exactly when every absent row")
    print("              with positive steps has prompt length one.")
    print("              This conditional proof cannot release the program.")


def main() raises:
    var mode = Path("mode").read_text()
    if mode != "modules\n" and mode != "projections\n":
        raise Error("unknown input mode")
    var complete = mode == "modules\n"
    decoding(complete)
    reduction()
    fusion(complete)
    mixed_batch(complete)
    print(
        "\nThe proofs concern these models. Code generation and device"
        " execution remain trusted."
    )

"""Challenge direct observation and membership proofs against new goals."""

from std.testing import assert_equal
from std.time import perf_counter_ns
from evidence import encode
from kernel import ACCEPTED, MISMATCH, INVALID, EXHAUSTED, check
import admission
from admission import FUEL
from model import Pair, Site, APPROVED, REFUSED
from prove import propose
from review import review
from model import INCONCLUSIVE, BUDGET, UNSUPPORTED
from obligations import required
from syntax import CASE, REFL, Terms


def _missing_site(mut p: Terms) -> Int:
    # The edge stream [0,0,0] cannot cover {0,1}. Reconstruct its supposed
    # coverage theorem. Choose the predicate true precisely at zero.
    var pred = p.variable(p.pi(p.n(), p.prop()))
    var result = p.variable(p.prop())
    var p0 = p.variable(p.app(pred, p.zero()))
    var p1 = p.variable(p.app(pred, p.one()))
    var consume = p.variable(p.pis([p0, p1], result))
    var args: List[Int] = [pred, result, consume]
    for _ in range(3):
        args.append(p.variable(p.app(pred, p.zero())))
    var cover = p.variable(p.pis(args, result))

    var x = p.n()
    var truth = p.eq(p.zero(), p.zero())
    var r = p.variable(p.prop())
    var absurd = p.pi(r, r)
    var zero_only = p.lam(x, p.add(CASE, x, truth, absurd))
    # A consumer needing P(0) and P(1) can return the latter as falsehood.
    var false_at_one = p.variable(absurd)
    var take_second = p.lams([p.variable(truth), false_at_one], false_at_one)
    var ok = p.add(REFL, p.zero())
    return p.lam(
        cover, p.apps(cover, [zero_only, absurd, take_second, ok, ok, ok])
    )


def _independence() raises:
    # Use the same A,A,A example as the interactive walkthrough.
    var pair = Pair(
        2,
        1,
        [
            Site(0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1),
            Site(0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1),
        ],
        [0, 1, 0],
        [0, 0, 0],
    )
    var q: List[Int] = [0, 0, 0]
    var p = propose(pair, q)
    var g = required(pair, q)
    assert_equal(check(p, g), MISMATCH)
    # Keep every other judgment intact and negate only fused coverage.
    var fused = g.roots.pop()
    var r = g.variable(g.prop())
    g.roots.append(g.pis([g.variable(fused), r], r))
    _ = p.roots.pop()
    var denial = _missing_site(p)
    p.roots.append(denial)
    assert_equal(len(g.roots), 29)
    assert_equal(check(p, g), ACCEPTED)
    # Change a single reference. All values are unchanged. The negative
    # proof now fails and ordinary positive admission succeeds.
    pair.after[1] = 1
    var restored = required(pair, q)
    assert_equal(check(propose(pair, q), restored), ACCEPTED)
    fused = restored.roots.pop()
    r = restored.variable(restored.prop())
    restored.roots.append(restored.pis([restored.variable(fused), r], r))
    assert_equal(check(p, restored), MISMATCH)
    print("PASS 28 positive judgments and a proof of missing fused coverage")


def _probe(k: Int, n: Int) raises -> Int:
    var pair = Pair(k, 1, List[Site](), List[Int](), List[Int]())
    var goal = List[Int]()
    for i in range(k):
        pair.sites.append(Site(i, i, 1, 0, 1, i, i, i, i, 1, 1, 0, 1))
    for j in range(n):
        pair.before.append(j % k)
        pair.after.append(j % k)
        goal.append(j % k)
    var start = perf_counter_ns()
    var p = propose(pair, goal)
    var split = perf_counter_ns()
    var g = required(pair, goal)
    var now = perf_counter_ns()
    var status = check(p, g, FUEL)
    var end = perf_counter_ns()
    var text = encode(p)
    print(
        "STAGES",
        k,
        n,
        status,
        len(g.roots),
        len(p.nodes),
        len(g.nodes),
        len(text.as_bytes()) + 1,
        split - start,
        now - split,
        end - now,
    )
    return status


def _coverage_controls() raises:
    # Same source and field everywhere. Mutate just one coverage condition.
    var s = Site(0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1)
    var pair = Pair(1, 1, [s, s], [0, 1], [0, 1])
    var q: List[Int] = [0, 0]
    var bad = review(pair, q, propose(pair, q))
    assert_equal(bad.code, REFUSED)
    assert_equal(String(bad.outcome.kind), admission.INVALID_EVIDENCE)
    assert_equal(bad.outcome.refuted(), False)
    assert_equal(String(bad.reason), "unused store")
    pair.sites[1].producer = 1
    pair.sites[1].cast_load = 1
    var good = propose(pair, q)
    assert_equal(review(pair, q, good).code, APPROVED)
    assert_equal(String(review(pair, q, good).outcome.kind), admission.VERIFIED)
    var stale = good.copy()
    _ = stale.roots.pop()
    assert_equal(review(pair, q, stale).code, INCONCLUSIVE)
    assert_equal(
        String(review(pair, q, stale).outcome.kind), admission.INVALID_EVIDENCE
    )
    assert_equal(review(pair, q, good, 1).code, BUDGET)
    assert_equal(
        String(review(pair, q, good, 1).outcome.kind), admission.INCONCLUSIVE
    )
    pair.after[1] = 0
    assert_equal(
        String(review(pair, q, propose(pair, q)).reason), "unused fused row"
    )
    pair.after[1] = 1
    pair.before[1] = 0
    assert_equal(
        String(review(pair, q, propose(pair, q)).reason), "unused cast"
    )
    pair.before[1] = 1
    # Permuting indistinguishable rows preserves observations, but requires
    # fresh evidence for the new graph.
    pair.after[0] = 1
    pair.after[1] = 0
    assert_equal(review(pair, q, good).code, INCONCLUSIVE)
    assert_equal(review(pair, q, propose(pair, q)).code, APPROVED)
    pair.inputs = 257
    assert_equal(review(pair, q, good).code, BUDGET)
    _ = pair.after.pop()
    assert_equal(review(pair, q, good).code, UNSUPPORTED)
    assert_equal(
        String(review(pair, q, good).outcome.kind), admission.UNSUPPORTED
    )


def main() raises:
    _independence()
    _coverage_controls()
    # Stores, casts, and fused sites use different numbering.
    var pair = Pair(
        4,
        1,
        [
            Site(3, 3, 1, 0, 1, 2, 2, 0, 0, 1, 1, 0, 1),
            Site(0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 1),
            Site(2, 2, 1, 0, 1, 1, 1, 3, 3, 1, 1, 0, 1),
        ],
        [1, 0, 2, 0, 1],
        [2, 1, 0, 1, 2],
    )
    var request: List[Int] = [3, 2, 0, 2, 3]
    var p = propose(pair, request)
    var g = required(pair, request)
    assert_equal(pair.domain(request), APPROVED)
    assert_equal(check(p, g, FUEL), ACCEPTED)
    assert_equal(check(p, g, 1), EXHAUSTED)
    assert_equal(len(g.roots), 7 + 8 * 3 + 2 * 5)
    request[4] = 2
    assert_equal(check(p, required(pair, request)), MISMATCH)
    assert_equal(
        check(propose(pair, request), required(pair, request)), MISMATCH
    )
    request[4] = 3
    pair.sites[2].direct_slot = 1
    assert_equal(check(p, required(pair, request)), MISMATCH)
    pair.sites[2].direct_slot = 0
    pair.sites[2].stored_field = 0
    assert_equal(check(p, required(pair, request)), MISMATCH)
    pair.sites[2].stored_field = 1
    pair.sites[2].field = 0
    pair.sites[2].forwarded = 0
    assert_equal(check(p, required(pair, request)), MISMATCH)
    pair.sites[2].field = 1
    pair.sites[2].forwarded = 1
    pair.before[2] = 1
    pair.after[2] = 2
    request[2] = 3
    # Every output matches the request. One site of each kind is unused.
    assert_equal(
        check(propose(pair, request), required(pair, request)), MISMATCH
    )
    pair.before[2] = -1
    assert_equal(pair.domain(request), REFUSED)
    assert_equal(
        check(propose(pair, request), required(pair, request)), INVALID
    )
    for item in [
        (2, 3),
        (1, 24),
        (1, 128),
        (8, 16),
        (12, 12),
        (2, 24),
        (12, 24),
        (32, 64),
        (64, 128),
    ]:
        assert_equal(_probe(item[0], item[1]), ACCEPTED)
    assert_equal(_probe(128, 128), EXHAUSTED)
    assert_equal(_probe(1, 256), EXHAUSTED)
    print("PASS direct judgments, complete coverage and proof budgets")

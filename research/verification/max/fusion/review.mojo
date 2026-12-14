"""Check candidate terms and diagnose concrete violations independently."""

import admission
from kernel import EXHAUSTED, MISMATCH
from syntax import Terms
from model import APPROVED, REFUSED, INCONCLUSIVE, BUDGET, Pair
from obligations import required


@fieldwise_init
struct _Walk(ImplicitlyCopyable):
    """A position denotes an output for a route or a site for a local check."""

    var code: Int
    var reason: StaticString
    var position: Int


def _explain(pair: Pair, request: List[Int]) -> _Walk:
    # Run only after signed-domain checks. This finite cross-check follows
    # SSA references directly. It cannot authorize a rewrite on its own.
    var k = len(pair.sites)
    var casts = List[Bool](length=k, fill=False)
    var stores = List[Bool](length=k, fill=False)
    var fused = List[Bool](length=k, fill=False)
    for j in range(len(request)):
        var c = pair.before[j]
        var old = pair.sites[c].cast_load
        var new = pair.after[j]
        var s = pair.sites[old]
        var t = pair.sites[new]
        if s.loaded != request[j] or s.stored_field != 1:
            return _Walk(REFUSED, "original route", j)
        if t.fused_load != request[j] or t.field != 1:
            return _Walk(REFUSED, "candidate route", j)
        casts[c] = True
        stores[old] = True
        fused[new] = True
    for i in range(k):
        var s = pair.sites[i]
        if (
            s.original != s.loaded
            or s.fused != s.fused_load
            or s.producer != s.cast_load
        ):
            return _Walk(REFUSED, "load binding", i)
        if s.score_owner != 0 or s.index_owner != 1:
            return _Walk(REFUSED, "ownership", i)
        if s.field != s.forwarded or s.direct_slot != 0 or s.call_slot != 1:
            return _Walk(REFUSED, "forwarding", i)
        if not casts[i]:
            return _Walk(REFUSED, "unused cast", i)
        if not stores[i]:
            return _Walk(REFUSED, "unused store", i)
        if not fused[i]:
            return _Walk(REFUSED, "unused fused row", i)
    return _Walk(APPROVED, "complete", -1)


@fieldwise_init
struct Verdict(ImplicitlyCopyable):
    """Keep the v3 ABI and diagnostics separate from proof classification."""

    var code: Int
    var reason: StaticString
    var position: Int
    var outcome: admission.Result


def review(
    pair: Pair, request: List[Int], proof: Terms, fuel: Int = admission.FUEL
) -> Verdict:
    """Require a kernel judgment and a separate executable check."""
    var domain = pair.domain(request)
    if domain != APPROVED:
        var outcome = (
            admission.inconclusive() if domain
            == BUDGET else admission.unsupported()
        )
        return Verdict(domain, "domain", -1, outcome)
    var result = admission.verify(proof, required(pair, request), fuel)
    if result.status == EXHAUSTED:
        return Verdict(BUDGET, "proof budget", -1, result)
    var walk = _explain(pair, request)
    if result.allows() and walk.code == APPROVED:
        return Verdict(APPROVED, walk.reason, walk.position, result)
    if result.status == MISMATCH and walk.code == REFUSED:
        # A witnessed bad route can stop fusion. Only a separate proof
        # of the negated route can establish a refutation.
        return Verdict(REFUSED, walk.reason, walk.position, result)
    if result.allows():
        result = admission.inconclusive()
    return Verdict(INCONCLUSIVE, "evidence or checker disagreement", -1, result)

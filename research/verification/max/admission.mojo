"""Shared proof decisions. Each MAX adapter owns its independent goals."""

from kernel import ACCEPTED, INVALID, MISMATCH, check
from syntax import Terms
from evidence import unpack

comptime FUEL = 25_000_000
comptime VERIFIED = "verified"
comptime REFUTED = "refuted"
comptime INVALID_EVIDENCE = "invalid_evidence"
comptime UNSUPPORTED = "unsupported"
comptime INCONCLUSIVE = "inconclusive"
comptime NOT_CHECKED = -1


@fieldwise_init
struct Result(ImplicitlyCopyable):
    """Keep the mathematical outcome separate from legacy adapter codes."""

    var kind: StaticString
    var status: Int
    var nodes: Int

    def allows(self) -> Bool:
        return self.kind == VERIFIED and self.status == ACCEPTED

    def refuted(self) -> Bool:
        return self.kind == REFUTED and self.status == ACCEPTED


def unsupported() -> Result:
    return Result(UNSUPPORTED, NOT_CHECKED, 0)


def inconclusive() -> Result:
    return Result(INCONCLUSIVE, NOT_CHECKED, 0)


def verify(proof: Terms, expected: Terms, fuel: Int = FUEL) -> Result:
    """Only the independent caller supplies the proposition to check."""
    var status = check(proof, expected, fuel)
    var count = len(proof.nodes)
    if status == ACCEPTED:
        return Result(VERIFIED, status, count)
    if status == INVALID or status == MISMATCH:
        return Result(INVALID_EVIDENCE, status, count)
    return Result(INCONCLUSIVE, status, count)


def refute(proof: Terms, claim: Terms, fuel: Int = FUEL) -> Result:
    """Require a proof of claim -> (forall P : Prop, P) for one named claim."""
    if len(claim.roots) != 1:
        return unsupported()
    var negation = claim.copy()
    var h = negation.variable(negation.roots[0])
    var p = negation.variable(negation.prop())
    negation.roots[0] = negation.pis([h, p], p)
    var result = verify(proof, negation, fuel)
    if result.allows():
        return Result(REFUTED, result.status, result.nodes)
    return result


def replay(
    text: String, expected: Terms, refuting: Bool = False, fuel: Int = FUEL
) -> Result:
    """Report malformed framing separately from an attempted kernel check."""
    try:
        var proof = unpack(text)
        if refuting:
            return refute(proof, expected, fuel)
        return verify(proof, expected, fuel)
    except:
        return Result(INVALID_EVIDENCE, NOT_CHECKED, 0)

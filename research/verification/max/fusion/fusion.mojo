"""The opt-in mo-opt adapter. No proof work occurs during inference."""

from std.collections import Span
from std.runtime import initialize_runtime
from std.sys import get_defined_bool, stderr
import admission
from model import (
    APPROVED,
    UNSUPPORTED,
    BUDGET,
    REFUSED,
    INCONCLUSIVE,
    decode,
)
from evidence import encode
from intent import MAX_COUNT
from obligations import route_claim
import counterexample
from prove import propose
from review import review
import laws
import lemmas


@export
def max_fusion_theorem_v1() abi("C") -> Int32:
    """The direct checker requires the observation and coverage laws."""
    initialize_runtime()
    if not admission.verify(
        lemmas.routing(), laws.routing(), 2_000_000
    ).allows():
        return INCONCLUSIVE
    return APPROVED


@export
def max_fusion_typed_v3(
    data: ImmPointer[Int32, ImmUntrackedOrigin],
    count: Int64,
    sources: ImmPointer[Int32, ImmUntrackedOrigin],
    outputs: Int64,
) abi("C") -> Int32:
    """Borrow a typed MAP pair and caller request synchronously for this call.
    """
    initialize_runtime()
    if count < 4 or outputs < 1:
        return UNSUPPORTED
    var w = Span(unsafe_ptr=data, length=Int(count))
    if Int64(w[2]) != outputs:
        return UNSUPPORTED
    if outputs > MAX_COUNT or w[0] > MAX_COUNT:
        return BUDGET
    var decoded = decode(w)
    if not decoded:
        return UNSUPPORTED
    var pair = decoded.take()
    var request = List[Int]()
    for source in Span(unsafe_ptr=sources, length=Int(outputs)):
        request.append(Int(source))
    var proof = propose(pair, request)
    var result = review(pair, request, proof)
    if result.code != APPROVED:
        print("VF blocked", result.reason, result.position, file=stderr)
    comptime if get_defined_bool["VF_CAPTURE", False]():
        # Capture the actual argument and proof, never substitute a stored
        # approval. The harness also checks publication by the outer pass.
        var text = String("VF3_GRAPH")
        for value in w:
            text.write(" ", value)
        print(text, file=stderr)
        if result.code == APPROVED:
            print("VF3_PROOF", encode(proof), file=stderr)
        elif result.code == REFUSED and result.position >= 0:
            # A refusal never authorizes publication. Optionally prove a
            # concrete denial on either side of the first wrong output.
            var j = result.position
            for fused in [False, True]:
                var denial = counterexample.proof(pair, request, j, fused)
                if (
                    denial.roots
                    and admission.refute(
                        denial, route_claim(pair, request, j, fused)
                    ).refuted()
                ):
                    var side = "candidate" if fused else "original"
                    print(
                        "VF3_REFUTATION", side, j, encode(denial), file=stderr
                    )
    return Int32(result.code)

"""Time native construction and checking separately on a fixed local input."""

from std.benchmark import black_box
from std.pathlib import Path
from std.time import perf_counter_ns
from intent import goal
from syntax import Terms
from construct import claim
from contracts import requested, marker_claim
from native_block import project, rollback_source
from projection import decode
from evidence import encode, unpack
from admission import verify


def sample(
    name: String,
    chain: String,
    scan: String,
    next_batch: String,
    request: List[Int],
    shipped: String,
) raises:
    # Load files outside the measured region. Use the ordinary public API,
    # including proof slicing, transport and the normal kernel fuel limit.
    var start = perf_counter_ns()
    var proof = claim(black_box(name))
    var built = perf_counter_ns()
    var text = encode(proof) + "\n"
    var encoded = perf_counter_ns()
    var required: Terms
    var observed = encoded
    if name == "marker":
        required = marker_claim()
    else:
        var words = project(black_box(chain), black_box(scan))
        var g = decode(words, request)
        var width = -1
        if name == "handoff":
            width = rollback_source(black_box(next_batch))
        observed = perf_counter_ns()
        required = requested(g, request, name, width)
    var goals = perf_counter_ns()
    var decoded = unpack(black_box(text))
    var framed = perf_counter_ns()
    var result = verify(decoded, required)
    var checked = perf_counter_ns()
    if not result.allows() or result.nodes != len(proof.nodes):
        raise Error("timing run did not verify")
    if name == "handoff" and text != shipped:
        raise Error("timed certificate differs from the packaged one")
    print(
        name,
        len(required.roots),
        result.nodes,
        len(text.as_bytes()),
        built - start,
        encoded - built,
        observed - encoded,
        goals - observed,
        framed - goals,
        checked - framed,
        checked - encoded,
    )


def main() raises:
    var chain = Path("chain.mlir").read_text()
    var scan = Path("scan.mlir").read_text()
    var next_batch = Path("previous.mlir").read_text()
    var request = goal("one.request")
    var shipped = Path("handoff.proof").read_text()
    for _ in range(10):
        for name in ["count", "tokens", "driver", "handoff", "marker"]:
            sample(name, chain, scan, next_batch, request, shipped)

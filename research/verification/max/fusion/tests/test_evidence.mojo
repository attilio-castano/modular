"""Replay both live records and deliberately break proof or transport."""

from std.pathlib import Path
from std.testing import assert_equal
from intent import goal
from evidence import parse, unpack, encode
from review import review
from model import graph, APPROVED, INCONCLUSIVE, REFUSED
from syntax import USE


def _bad(text: String) raises:
    try:
        _ = parse(text, 4)
    except:
        return
    raise Error("malformed words accepted")


def _bad_frame(text: String) raises:
    try:
        _ = unpack(text)
    except:
        return
    raise Error("malformed proof frame accepted")


def main() raises:
    var numbers = parse("-2147483648 0 2147483647\n", 3)
    assert_equal(Int(numbers[0]), -2147483648)
    assert_equal(Int(numbers[2]), 2147483647)
    for text in [
        "",
        "0",
        "00\n",
        "-0\n",
        "+1\n",
        "1  0\n",
        "1\n2\n",
        "-2147483649\n",
        "2147483648\n",
        "1 2 3 4 5\n",
        "1 \n",
        "-\n",
        " ",
        "0\t0\n",
        "0x0\n",
        "0\r\n",
    ]:
        _bad(String(text))
    for text in [
        "1\n",
        "2 1 1 3 -1 -1 -1 0\n",
        "1 1 1 3 -1 -1 -1\n",
        "1 1 1 3 -1 -1 -1 0 0\n",
        "1 2147483647 1\n",
        "1 -1 2\n",
    ]:
        _bad_frame(String(text))
    var q = goal("examples/aba.request")
    var fp = graph("examples/f32.graph")
    var si = graph("examples/si32.graph")
    var f = unpack(Path("examples/f32.proof").read_text())
    var s = unpack(Path("examples/si32.proof").read_text())
    assert_equal(review(fp, q, f).code, APPROVED)
    assert_equal(review(si, q, s).code, APPROVED)
    assert_equal(review(fp, q, s).code, INCONCLUSIVE)
    assert_equal(review(si, q, f).code, INCONCLUSIVE)
    assert_equal(encode(s) + "\n", Path("examples/si32.proof").read_text())
    # Change the final theorem, leave an unreachable ill-typed node, or
    # present a forward reference. None may count as evidence.
    var copy = s.copy()
    copy.roots[len(copy.roots) - 1] = copy.roots[0]
    assert_equal(review(si, q, copy).code, INCONCLUSIVE)
    copy = s.copy()
    _ = copy.app(copy.nat(), copy.zero())
    assert_equal(review(si, q, copy).code, INCONCLUSIVE)
    copy.nodes[0].tag = USE
    copy.nodes[0].a = 1
    assert_equal(review(si, q, copy).code, INCONCLUSIVE)
    q[2] = 1
    assert_equal(review(si, q, s).code, REFUSED)
    print(
        "PASS replay, crossed scores, stale request, proof and framing controls"
    )

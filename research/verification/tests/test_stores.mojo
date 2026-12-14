"""Compare the interpreted Mojo stores with external point observations.

This calibration client does not construct or release a candidate.
"""

from std.pathlib import Path
from std.sys import argv
from syntax import Terms, REFL
from kernel import check, ACCEPTED
from evidence import parse
from projection import decode, numeral, MAX_WORDS
import effects


def _compare(record: List[Int32]) raises -> Int:
    comptime LENGTH = 5 + effects.FIELDS
    comptime START = MAX_WORDS + 1
    if len(record) <= START or (len(record) - START) % LENGTH != 0:
        raise Error("bad calibration frame")
    var g = decode(List[Int32](record[:MAX_WORDS]), [0])
    var side = Int(record[MAX_WORDS])
    if side != 0 and side != 1:
        raise Error("unknown side")
    var t = Terms()
    var p = Terms()
    for i in range(START, len(record), LENGTH):
        var x = List[Int]()
        for j in range(5):
            x.append(numeral(t, Int(record[i + j])))
        var values = effects.stores(
            t, g.post, side, x[0], x[1], x[2], x[3], x[4]
        )
        for j in range(effects.FIELDS):
            var expected = Int(record[i + 5 + j])
            t.roots.append(t.eq(values[j], numeral(t, expected)))
            p.roots.append(p.add(REFL, numeral(p, expected)))
    if check(p, t) != ACCEPTED:
        raise Error("store disagreement")
    return len(t.roots)


def main() raises:
    var text = Path(argv()[1]).read_text()
    var count = 0
    for line in text.split("\n"):
        if line:
            count += _compare(parse(String(line) + "\n", 500))
    if not count:
        raise Error("missing observations")
    print("MATCH", count)

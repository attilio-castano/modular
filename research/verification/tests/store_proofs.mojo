"""Untrusted proof search for the store calibration. Never used to release."""

from std.pathlib import Path
from std.sys import argv
from syntax import Terms, CASE
from evidence import encode, parse
from deduction import refl, transport, flip
from logic import falsehood, truth, pred, succ
from projection import decode, numeral, MAX_WORDS
import effects


def counterexample(code: List[Int], side: Int, data: List[Int]) raises -> Terms:
    """Separate two closed numerals by transport across the alleged equality."""
    var field = data[0]
    var actual = data[6]
    var wanted = data[7]
    if field >= effects.FIELDS or actual == wanted:
        raise Error("need a distinguishing observation")
    var p = Terms()
    effects.required(p, code)
    var assumed = p.variable(p.roots[side * effects.FIELDS + field])
    var row = List[Int]()
    for j in range(1, 6):
        row.append(numeral(p, data[j]))
    var alleged = p.apps(assumed, row)
    # Drop min(actual, wanted) successors. One result reduces to zero,
    # the other to a successor. The kernel must check which is which.
    var x = p.n()
    var rest = x
    for _ in range(min(actual, wanted)):
        rest = pred(p, rest)
    var yes = truth(p)
    var no = falsehood(p)
    var small = actual < wanted
    var family = p.add(CASE, rest, yes if small else no, no if small else yes)
    var absurd = transport(p, x, family, alleged, refl(p, p.zero()))
    p.roots = [p.lam(assumed, absurd)]
    return p^


def condition(code: List[Int], side: Int) -> Terms:
    """Propose an exact guard for eliminating the absent-row commit select."""
    var p = Terms()
    var s = p.n()
    var d = p.n()
    var k = p.n()
    var q = p.n()
    var pos = p.n()
    var params: List[Int] = [s, d, k, q, pos]
    # On prefill or ordinary decode every store reduces to its specification.
    for steps, flag in [(p.zero(), d), (succ(p, s), p.zero())]:
        var want = effects.expected(p, steps, flag, k, q, pos)
        for j in range(effects.FIELDS):
            p.roots.append(p.lams(params, refl(p, want[j])))

    # On absent decode transport the equalities at q=1 to any q equal to 1.
    var steps = succ(p, s)
    var flag = succ(p, d)
    var unit = p.variable(p.eq(q, p.one()))
    var same = flip(p, q, unit)
    var x = p.n()
    var got = effects.stores(p, code, side, steps, flag, k, x, pos)
    var want = effects.expected(p, steps, flag, k, x, pos)
    var base = effects.expected(p, steps, flag, k, p.one(), pos)
    for j in range(effects.FIELDS):
        var family = p.eq(got[j], want[j])
        var law = transport(p, x, family, same, refl(p, base[j]))
        p.roots.append(p.lams(params, p.lam(unit, law)))
    # Necessity. Equality of just the commit lengths reduces to 1 = q.
    var accepted = p.variable(p.eq(p.one(), q))
    p.roots.append(p.lams(params, p.lam(accepted, flip(p, p.one(), accepted))))
    return p^


def main() raises:
    var args = argv()
    if len(args) not in [3, 11] or args[2] not in ["0", "1"]:
        raise Error(
            "expected GRAPH SIDE [FIELD STEPS ABSENT RAW PROMPT PRIOR ACTUAL"
            " EXPECTED]"
        )
    var g = decode(parse(Path(args[1]).read_text(), MAX_WORDS), [0])
    if not g.post:
        raise Error("expected driver operands")
    var side = Int(args[2])
    if len(args) == 3:
        print(encode(condition(g.post, side)))
        return
    var data = List[Int]()
    for i in range(3, len(args)):
        var x = Int(args[i])
        if x < 0 or x > 32:
            raise Error("outside small witness domain")
        data.append(x)
    print(encode(counterexample(g.post, side, data)))

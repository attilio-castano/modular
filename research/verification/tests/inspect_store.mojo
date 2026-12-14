"""Check one store denial or prove its exact guard. No release interface."""

from std.pathlib import Path
from std.sys import argv
from syntax import Terms
from projection import decode, Project
from logic import implies, succ
from intent import goal
from native_block import project, rollback_source
import effects
import admission
import contracts


def store_claim(
    g: Project, request: List[Int], width: Int, side: Int, field: Int
) raises -> Terms:
    """Select the actual universal equation in the handoff, after the tokens."""
    if side not in [0, 1] or field < 0 or field >= effects.FIELDS:
        raise Error("unknown store")
    var required = contracts.requested(g, request, "handoff", width)
    var prefix = contracts.requested(g, request, "tokens")
    var index = len(prefix.roots) + side * effects.FIELDS + field
    if len(required.roots) != 42 or len(prefix.roots) != 12:
        raise Error("unreviewed handoff format")
    required.roots = [required.roots[index]]
    return required^


def condition(code: List[Int], side: Int) raises -> Terms:
    """Ask exactly when all five stores agree, independent of reachability."""
    if side not in [0, 1]:
        raise Error("unknown program")
    var t = Terms()
    var s = t.n()
    var d = t.n()
    var k = t.n()
    var q = t.n()
    var prior = t.n()
    var row: List[Int] = [s, d, k, q, prior]
    for branch in range(3):
        var steps = t.zero() if branch == 0 else succ(t, s)
        var flag = d if branch == 0 else (
            t.zero() if branch == 1 else succ(t, d)
        )
        var stored = effects.stores(t, code, side, steps, flag, k, q, prior)
        var expected = effects.expected(t, steps, flag, k, q, prior)
        var unit = t.eq(q, t.one())
        for j in range(effects.FIELDS):
            var eq = t.eq(stored[j], expected[j])
            if branch == 2:
                eq = implies(t, unit, eq)
            t.roots.append(t.pis(row, eq))
        if branch == 2:
            var commit = t.eq(stored[2], expected[2])
            t.roots.append(t.pis(row, implies(t, commit, unit)))
    return t^


def main() raises:
    """The reader sees the modules, claim selector, request and proof only."""
    var args = argv()
    var negative = len(args) == 9 and args[1] == "--refute"
    if not negative and not (len(args) == 7 and args[1] == "--condition"):
        raise Error("unknown store observation")
    if args[2] not in ["0", "1"]:
        raise Error("unknown program")
    var side = Int(args[2])
    var at = 4 if negative else 3
    var request = goal(args[len(args) - 2])
    var code = project(
        Path(args[at]).read_text(), Path(args[at + 1]).read_text()
    )
    var g = decode(code, request)
    var required: Terms
    if negative:
        var width = rollback_source(Path(args[6]).read_text())
        required = store_claim(g, request, width, side, Int(args[3]))
    else:
        required = condition(g.post, side)
    var text = Path(args[len(args) - 1]).read_text()
    var result = admission.replay(text, required, negative)
    if not (result.refuted() if negative else result.allows()):
        raise Error("unproved observation")
    print(result.kind, len(required.roots))

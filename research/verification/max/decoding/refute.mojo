"""Refute a weighted count by exhibiting an incorrect maximizing result."""

from syntax import Terms, CASE
from logic import falsehood, implies, le, lt, pred, succ, truth
from deduction import cases, refl, transport
from projection import Project, bank, best, numeral, score
from rejection import scan

comptime WIDTH = 7


def _bank(mut p: Terms, empty: Bool) -> Int:
    if empty:
        return p.lams([p.n(), p.n(), p.n()], p.zero())
    var slot = p.n()
    var row = p.n()
    var i = p.n()
    var pos: List[Int] = [i]
    for j in range(5):
        pos.append(pred(p, pos[j]))
    var value = p.zero()
    for j in range(6):
        var k = 5 - j
        var bit = p.one() if k == 1 or k == 5 else p.zero()
        value = p.add(CASE, pos[k], bit, value)
    return p.lams([slot, row, i], p.add(CASE, slot, value, p.zero()))


def _winner(mut p: Terms, g: Project, m: Int, k: Int) -> Int:
    # Prove no better candidate exists on this *concrete* row. We cannot
    # assume the universal table theorem while refuting a broken sentinel.
    var i = p.n()
    var n = numeral(p, WIDTH)
    var high = score(p, g, n, m, k)
    var impossible = p.variable(falsehood(p))
    var invalid = i
    for _ in range(WIDTH + 1):
        invalid = succ(p, invalid)
    var larger = lt(p, high, score(p, g, n, m, invalid))
    var proof = p.lams([i, impossible, p.variable(larger)], impossible)
    for step in range(WIDTH + 1):
        var offset = WIDTH - step
        var at = i
        for _ in range(offset):
            at = succ(p, at)
        var better = lt(p, high, score(p, g, n, m, at))
        var need = implies(p, le(p, at, n), implies(p, better, falsehood(p)))
        # The kernel reduces the strict comparison of two numerals to false.
        var base = p.lams(
            [p.variable(le(p, numeral(p, offset), n)), impossible], impossible
        )
        proof = cases(p, i, need, base, p.app(proof, i))
    return proof


def weighted_count(g: Project, source: Int) -> Terms:
    """A missing sentinel admits zero. A returned score can exceed the index."""
    var p = Terms()
    var n = p.n()
    var inputs = bank(p)
    var row = p.n()
    var k = p.n()
    var m = p.apps(inputs, [p.zero(), row])
    var wanted = p.apps(inputs, [numeral(p, source), row])
    var result = p.add(CASE, numeral(p, g.index), score(p, g, n, m, k), k)
    var valid = p.variable(le(p, k, n))
    var chosen = p.variable(best(p, g, n, m, k))
    var equation = p.eq(result, scan(p, n, wanted))
    var asserted = p.variable(
        p.pis([n, inputs, row, k, valid, chosen], equation)
    )

    # With a real sentinel, reject at 1 and 5. The winning score is 7
    # but the index is 1. Without it an empty mask admits index 0 instead of 7.
    var seven = numeral(p, WIDTH)
    var witness = _bank(p, g.sentinel == 0)
    var bits = p.apps(witness, [p.zero(), p.zero()])
    var winner = scan(p, seven, bits) if g.sentinel else p.zero()
    var ok = refl(p, p.zero())
    var top = _winner(p, g, bits, winner)
    var example = p.apps(asserted, [seven, witness, p.zero(), winner, ok, top])
    var x = p.n()
    var low = g.sentinel == 0 or g.index == 1
    var yes = truth(p)
    var no = falsehood(p)
    var test = p.add(
        CASE, pred(p, pred(p, x)), yes if low else no, no if low else yes
    )
    var lie = transport(p, x, test, example, refl(p, p.zero()))
    p.roots.append(p.lam(asserted, lie))
    return p^

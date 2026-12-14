"""Prove exact stopping and transfer the checked block to a visible prefix."""

from syntax import Terms, CASE
from logic import le, succ, truth, falsehood
from deduction import cases, induction, refl, transport
from response import bound, clipped, end
import limits


def _stopped(mut p: Terms, which: Int, at: Int, k: Int, r: Int, e: Int) -> Int:
    if which < 3:
        return refl(p, p.zero())
    var i = p.n()
    var a = p.variable(le(p, i, k))
    var b = p.variable(le(p, i, r))
    var c = p.variable(le(p, i, e))
    var facts: List[Int] = [a, b, c]
    return p.lams([i, a, b, c], facts[at])


def _bound(mut p: Terms, which: Int):
    var k = p.n()
    var r = p.n()
    var e = p.n()
    var z = p.zero()
    var sk = succ(p, k)
    var sr = succ(p, r)
    var se = succ(p, e)
    var body = p.pis([r, e], bound(p, which, k, r, e))
    var prior = p.variable(body)
    var base = p.lams([r, e], _stopped(p, which, 0, z, r, e))
    var cap = p.lam(e, _stopped(p, which, 1, sk, z, e))
    var eos = _stopped(p, which, 2, sk, sr, z)
    var more = p.apps(prior, [r, e])
    if which == 3:
        var i = p.n()
        var conclusion = le(p, i, end(p, sk, sr, se))
        var inputs: List[Int] = [
            p.variable(le(p, i, sk)),
            p.variable(le(p, i, sr)),
            p.variable(le(p, i, se)),
        ]
        var zero = p.lams(
            [
                p.variable(le(p, z, sk)),
                p.variable(le(p, z, sr)),
                p.variable(le(p, z, se)),
            ],
            refl(p, z),
        )
        more = cases(p, i, p.pis(inputs, conclusion), zero, p.app(more, i))
    var continue_ = cases(p, e, bound(p, which, sk, sr, e), eos, more)
    var step = cases(p, r, p.pi(e, bound(p, which, sk, r, e)), cap, continue_)
    p.roots.append(induction(p, k, body, base, prior, step))


def prove(mut p: Terms):
    for i in range(4):
        _bound(p, i)
    # One accepted draft 0, bonus 1, and room only for the draft.
    var wrong = p.variable(clipped(p))
    var z = p.zero()
    var one = p.one()
    var bad = p.apps(wrong, [one, z, one, p.lam(p.n(), z), one, z, refl(p, z)])
    var x = p.n()
    var no = transport(
        p, x, p.add(CASE, x, truth(p), falsehood(p)), bad, refl(p, z)
    )
    p.roots.append(p.lam(wrong, no))


def restrict(mut p: Terms, bounds: Int, seq: Int, count: Int) -> Int:
    """The response consumes the already-gathered block in order."""
    var r = p.n()
    var e = p.n()
    var i = p.n()
    var last = end(p, count, r, e)
    var seen = p.variable(le(p, i, last))
    var fit = p.apps(p.use(bounds), [count, r, e])
    var valid = p.apps(p.use(limits.TRANSITIVE), [last, i, count, seen, fit])
    return p.lams([r, e, i, seen], p.apps(seq, [i, valid]))

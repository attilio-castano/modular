"""Cancellation laws and the transition between two MAX batch widths."""

from syntax import Terms, CASE
from logic import advance, nat_fn, pred, succ, falsehood, truth
from projection import numeral
from deduction import chain, congruent, flip, refl, transport
import increment_proof
import effects
import handoff
import scatter


@fieldwise_init
struct Correction(ImplicitlyCopyable):
    var cancel_right: Int
    var forced: Int
    var balance: Int


def laws(mut p: Terms) -> Correction:
    """Supply proofs for the previous-width choice."""
    var increments = increment_proof.prove(p)
    var pos = p.n()
    var n = p.n()
    var k = p.n()
    var u = p.n()
    var goal = advance(p, succ(p, pos), k)
    var h = p.variable(handoff.balance(p, pos, n, k, u, goal))
    var balanced = p.apps(p.use(increments.swap), [n, k, succ(p, pos)])
    var back = flip(p, advance(p, goal, n), balanced)
    var equal = chain(p, advance(p, goal, u), h, back)
    var forced = p.apps(p.use(increments.cancel_left), [goal, u, n, equal])
    var unique = len(p.roots)
    p.roots.append(p.lams([pos, n, k, u, h], forced))
    var balance = len(p.roots)
    p.roots.append(p.lams([pos, n, p.n(), p.n(), k], balanced))
    return Correction(increments.cancel_right, unique, balance)


def applied(
    mut p: Terms,
    correction: Correction,
    mapped: Int,
    position: Int,
    code: List[Int],
    side: Int,
    raw: Int,
    args: List[Int],
):
    """Use the earlier theorem for the position stored by this program."""
    var step = p.n()
    var prior = p.n()
    var flag = p.n()
    var out = effects.stores(
        p, code, side, succ(p, step), flag, raw, p.one(), prior
    )
    var n = args[0]
    var count = out[1]
    var stored = out[effects.POSITION]
    var w = p.n()
    var g = p.n()
    var params = args.copy()
    params.extend([step, prior, flag])
    var position_eq = p.apps(p.use(position), params)
    params.extend([w, g])
    var known = p.apps(p.use(correction.balance), [prior, n, w, g, count])
    var x = p.n()
    var moved = congruent(p, x, advance(p, x, n), stored, position_eq)
    var solved = chain(p, advance(p, stored, n), moved, known)
    var equation = len(p.roots)
    p.roots.append(p.lams(params, solved))
    var h = p.variable(handoff.balance(p, prior, n, count, n, x))
    var back = flip(p, advance(p, stored, n), p.apps(p.use(equation), params))
    var same = chain(p, advance(p, x, n), h, back)
    var unique = p.apps(p.use(correction.cancel_right), [n, x, stored, same])
    var direct = params.copy()
    direct.extend([x, h])
    var uniqueness = len(p.roots)
    p.roots.append(p.lams(direct, unique))

    # The previous result used the count directly. Retrieve the value
    # actually delivered by the abstract update stream, then substitute.
    var length = p.n()
    var tags = nat_fn(p)
    var counts = nat_fn(p)
    var src = p.n()
    var agrees = p.variable(scatter.agrees(p, length, tags, src))
    var witness = scatter.witness(p, length, tags, src)
    var linked = p.variable(p.eq(p.app(counts, src), count))
    var inputs: List[Int] = [length, tags, counts, n, src, agrees]
    inputs.extend(witness.copy())
    var read = p.apps(p.use(mapped), inputs)
    var update = scatter.run(p, length, tags, counts, n)
    var equal = chain(p, update, read, linked)
    var v = p.n()
    var base = p.apps(p.use(equation), params)
    var applied = transport(
        p,
        v,
        handoff.balance(p, prior, n, v, n, stored),
        flip(p, update, equal),
        base,
    )
    var actual = p.variable(handoff.balance(p, prior, n, update, n, x))
    var lifted = transport(
        p, v, handoff.balance(p, prior, n, v, n, x), equal, actual
    )
    var args2 = params.copy()
    args2.extend([x, lifted])
    var determined = p.apps(p.use(uniqueness), args2)
    params.extend([length, tags, counts, src, agrees])
    params.extend(witness^)
    params.append(linked)
    p.roots.append(p.lams(params, applied))
    params.extend([x, actual])
    p.roots.append(p.lams(params, determined))


def refutation(source: Int) -> Terms:
    """p=0, n=7, w=4, g=8, k=1. Only 2+7 equals 8+1."""
    var p = Terms()
    var h = p.variable(handoff.equation(p, source))
    var proof = p.apps(
        h, [p.zero(), numeral(p, 7), numeral(p, 4), numeral(p, 8), p.one()]
    )
    var x = p.n()
    var small = x
    for _ in range(9 if source == handoff.GENERATED else 6):
        small = pred(p, small)
    if source == handoff.GENERATED:
        proof = flip(p, numeral(p, 10), proof)
    var cut = p.add(CASE, small, truth(p), falsehood(p))
    p.roots.append(p.lam(h, transport(p, x, cut, proof, refl(p, p.zero()))))
    return p^

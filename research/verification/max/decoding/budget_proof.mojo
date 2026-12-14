"""Construct a longest-prefix proof and transport it to the actual gather."""

from syntax import Terms
from logic import falsehood, implies, le, lt, nat_fn, remaining, succ
from deduction import (
    cases,
    chain,
    congruent,
    flip,
    induction,
    refl,
    split,
    transport,
)
from rejection import first, scan, tail
from sequences import different
from budget import (
    fact,
    mask,
    selected,
    wrong_limit,
    LIMIT,
    STOP,
    SEQUENCE,
)
import bounds
import scan_proof


@fieldwise_init
struct Comparison(ImplicitlyCopyable):
    var same: Int
    var equal: Int


@fieldwise_init
struct BudgetLaws(Copyable, Movable):
    var same: Int
    var gather: Int
    var transferred: List[Int]


def _different(mut p: Terms) -> Comparison:
    var x = p.n()
    var y = p.n()
    var z = p.zero()
    var unit = refl(p, z)
    var same = p.eq(different(p, x, x), z)
    var prior = p.variable(same)
    var reflexive = len(p.roots)
    p.roots.append(induction(p, x, same, unit, prior, prior))

    var sx = succ(p, x)
    var sy = succ(p, y)
    var w = p.n()
    var bad = p.variable(p.eq(p.one(), z))
    var contradiction = transport(p, w, lt(p, z, w), bad, unit)
    var need = p.pi(y, implies(p, p.eq(different(p, x, y), z), p.eq(x, y)))
    var h = p.variable(need)
    var base = cases(
        p,
        y,
        implies(p, p.eq(different(p, z, y), z), p.eq(z, y)),
        p.lam(p.variable(p.eq(z, z)), unit),
        p.lam(bad, p.app(contradiction, p.eq(z, sy))),
    )
    var match_ = p.variable(p.eq(different(p, x, y), z))
    var raise_ = congruent(p, w, succ(p, w), x, p.apps(h, [y, match_]))
    var step = cases(
        p,
        y,
        implies(p, p.eq(different(p, sx, y), z), p.eq(sx, y)),
        p.lam(bad, p.app(contradiction, p.eq(sx, z))),
        p.lam(match_, raise_),
    )
    var equal = len(p.roots)
    p.roots.append(induction(p, x, need, base, h, step))
    return Comparison(reflexive, equal)


def zero_sequence(mut p: Terms, d: Int, y: Int) -> Int:
    # The only valid column is zero, and it receives the recovery or bonus.
    from syntax import CASE

    var i = p.n()
    var z = p.zero()
    var value = p.app(y, z)
    var token = p.add(CASE, remaining(p, z, i), value, p.app(d, i))
    var claim = implies(p, le(p, i, z), p.eq(token, p.app(y, i)))
    var impossible = p.variable(falsehood(p))
    var value_at_next = p.add(
        CASE, remaining(p, z, succ(p, i)), value, p.app(d, succ(p, i))
    )
    var bad = p.eq(value_at_next, p.app(y, succ(p, i)))
    return cases(
        p,
        i,
        claim,
        p.lam(p.variable(le(p, z, z)), refl(p, value)),
        p.lam(impossible, p.app(impossible, bad)),
    )


def _at_zero(
    mut p: Terms, what: Int, n: Int, b: Int, d: Int, y: Int, empty_length: Bool
) -> Int:
    var z = p.zero()
    if what == LIMIT:
        return refl(p, z)
    if what == STOP:
        var a = p.variable(lt(p, z, n))
        var c = p.variable(lt(p, z, b))
        var eq = p.variable(p.eq(p.app(d, z), p.app(y, z)))
        # At least one of the two bounds is zero.
        return p.lams([a, c, eq], a if empty_length else c)
    return zero_sequence(p, d, y)


def _prefix_fact(
    mut p: Terms, what: Int, n: Int, b: Int, d: Int, y: Int, k: Int
) -> Int:
    return fact(p, what, n, b, d, y, k, p.app(y, k))


def _hit(
    mut p: Terms, what: Int, d: Int, y: Int, j: Int, yes: Int, laws: Comparison
) -> Int:
    # A genuine mismatch while both the row and its budget are nonempty.
    var z = p.zero()
    if what == LIMIT:
        return refl(p, z)
    if what == STOP:
        var x = p.app(d, z)
        var v = p.app(y, z)
        var eq = p.variable(p.eq(x, v))
        var w = p.n()
        var e = transport(
            p, w, p.eq(different(p, x, w), z), eq, p.app(p.use(laws.same), x)
        )
        var bad = chain(p, succ(p, j), yes, e)
        var no = transport(p, w, lt(p, z, w), bad, refl(p, z))
        var a = p.variable(lt(p, z, p.one()))
        var b = p.variable(lt(p, z, p.one()))
        return p.lams([a, b, eq], no)
    return zero_sequence(p, d, y)


def _extend(
    mut p: Terms, d: Int, y: Int, k: Int, no: Int, rest: Int, laws: Comparison
) -> Int:
    # The head is a verified matching draft. Advance both streams together.
    from syntax import CASE

    var z = p.zero()
    var i = p.n()
    var sk = succ(p, k)
    var front = p.apps(
        p.use(laws.equal), [p.app(d, z), p.app(y, z), flip(p, z, no)]
    )
    var here = p.lam(p.variable(le(p, z, sk)), front)
    var token = p.add(CASE, remaining(p, sk, i), p.app(y, sk), p.app(d, i))
    var claim = implies(p, le(p, i, sk), p.eq(token, p.app(y, i)))
    return cases(p, i, claim, here, p.app(rest, i))


def _prefix(mut p: Terms, what: Int, laws: Comparison):
    var n = p.n()
    var b = p.n()
    var d = nat_fn(p)
    var y = nat_fn(p)
    var z = p.zero()
    var sn = succ(p, n)
    var sb = succ(p, b)
    var f = first(p, n, mask(p, b, d, y))
    var prop = p.pis([b, d, y], _prefix_fact(p, what, n, b, d, y, f))
    var prior = p.variable(prop)
    var empty = p.lams([b, d, y], _at_zero(p, what, z, b, d, y, True))
    var spent = p.lams([d, y], _at_zero(p, what, sn, z, d, y, False))

    var m = mask(p, sb, d, y)
    var k = first(p, sn, m)
    var head = p.app(m, z)
    var j = p.n()
    var w = p.n()
    var no = p.variable(p.eq(z, head))
    var yes = p.variable(p.eq(succ(p, j), head))
    var goal = _prefix_fact(p, what, sn, sb, d, y, w)
    var rest = p.apps(prior, [b, tail(p, d), tail(p, y)])
    if what == SEQUENCE:
        rest = _extend(p, d, y, first(p, n, tail(p, m)), no, rest, laws)
    var good = transport(p, w, goal, bounds.head_count(p, n, m, z, no), rest)
    var fail = _hit(p, what, d, y, j, yes, laws)
    var hit = transport(
        p, w, goal, bounds.head_count(p, n, m, succ(p, j), yes), fail
    )
    var next_ = _prefix_fact(p, what, sn, sb, d, y, k)
    var reason = split(p, head, next_, j, p.lam(no, good), p.lam(yes, hit))
    var result = first(p, sn, mask(p, b, d, y))
    var by_budget = p.pis([d, y], _prefix_fact(p, what, sn, b, d, y, result))
    var step = cases(p, b, by_budget, spent, p.lams([d, y], reason))
    p.roots.append(induction(p, n, prop, empty, prior, step))


def _gather(mut p: Terms):
    """The recovery stream and appended bonus reconstruct target[0..n]."""
    var z = p.zero()
    var n = p.n()
    var i = p.n()
    var y = nat_fn(p)
    var sn = succ(p, n)
    var si = succ(p, i)
    var match_ = p.eq(selected(p, n, y, i), p.app(y, i))
    var prop = p.pis([y, i, p.variable(le(p, i, n))], match_)
    var prior = p.variable(prop)
    var need = implies(p, le(p, i, z), p.eq(selected(p, z, y, i), p.app(y, i)))
    var impossible = p.variable(falsehood(p))
    var absurd = p.app(impossible, p.eq(selected(p, z, y, si), p.app(y, si)))
    var only = p.lam(p.variable(le(p, z, z)), refl(p, p.app(y, z)))
    var empty = p.lam(y, cases(p, i, need, only, p.lam(impossible, absurd)))
    var here = p.lam(p.variable(le(p, z, sn)), refl(p, p.app(y, z)))
    var next_ = implies(
        p, le(p, i, sn), p.eq(selected(p, sn, y, i), p.app(y, i))
    )
    var rest = p.apps(prior, [tail(p, y), i])
    var step = p.lam(y, cases(p, i, next_, here, rest))
    p.roots.append(induction(p, n, prop, empty, prior, step))


def _transport(mut p: Terms, what: Int, prefix: Int, gather: Int):
    var n = p.n()
    var b = p.n()
    var d = nat_fn(p)
    var y = nat_fn(p)
    var k = p.n()
    var m = mask(p, b, d, y)
    var raw = scan(p, n, m)
    var ok = p.variable(p.eq(k, raw))
    var f = first(p, n, m)
    var proof = p.apps(p.use(prefix), [n, b, d, y])
    var x = p.n()
    if what == SEQUENCE:
        var valid = p.apps(p.use(bounds.VALID), [n, m])
        var same = p.apps(p.use(gather), [n, y, f, valid])
        var sub = flip(p, selected(p, n, y, f), same)
        proof = transport(p, x, fact(p, what, n, b, d, y, f, x), sub, proof)
    var eq = chain(p, k, ok, p.apps(p.use(scan_proof.PREFIX), [n, m]))
    var goal = fact(p, what, n, b, d, y, x, selected(p, n, y, x))
    var result = transport(p, x, goal, flip(p, k, eq), proof)
    p.roots.append(p.lams([n, b, d, y, k, ok], result))


def prove(mut p: Terms) -> BudgetLaws:
    var comparison = _different(p)
    var prefixes = List[Int]()
    for what in range(3):
        prefixes.append(len(p.roots))
        _prefix(p, what, comparison)
    var gather = len(p.roots)
    _gather(p)
    # One draft, no budget, target zero. Using token zero for the
    # placeholder makes it match. The alleged limit reduces to 1 <= 0.
    var bad = p.variable(wrong_limit(p))
    var zeros = p.lam(p.n(), p.zero())
    p.roots.append(p.lam(bad, p.apps(bad, [p.one(), p.zero(), zeros, zeros])))
    var transferred = List[Int]()
    for what in range(3):
        transferred.append(len(p.roots))
        _transport(p, what, prefixes[what], gather)
    return BudgetLaws(comparison.same, gather, transferred^)

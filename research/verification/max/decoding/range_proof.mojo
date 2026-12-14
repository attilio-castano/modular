"""Derive the range equation at every valid index, then transport maximality."""

from syntax import Terms, CASE
from projection import Project, best, score
from rejection import maximal, weight
from logic import le, lt, nat_fn, succ, remaining, implies, falsehood
from deduction import cases, flip, refl, transport, congruent, chain, induction


@fieldwise_init
struct RangeLaws(ImplicitlyCopyable):
    var to_spec: Int
    var from_spec: Int


def reference() -> Project:
    """The reference reduction uses a true sentinel and returns the index."""
    return Project(1, 1, 0, 1, 0, List[Int]())


def _transfer(mut p: Terms, g: Project, equation: Int, to_spec: Bool):
    var n = p.n()
    var m = nat_fn(p)
    var k = p.n()
    var valid = p.variable(le(p, k, n))
    var old = best(p, g, n, m, k) if to_spec else maximal(p, n, m, k)
    var witness = p.variable(old)
    var i = p.n()
    var other = p.variable(le(p, i, n))
    var x = p.n()
    var y = p.n()
    var a = score(p, g, n, m, k)
    var b = score(p, g, n, m, i)
    var c = weight(p, n, m, k)
    var d = weight(p, n, m, i)
    var ek = p.apps(p.use(equation), [n, m, k, valid])
    var ei = p.apps(p.use(equation), [n, m, i, other])
    # Refute a strict improvement by transporting it to the old score.
    var better = p.variable(lt(p, c, d) if to_spec else lt(p, a, b))
    if to_spec:
        ek = flip(p, a, ek)
        ei = flip(p, b, ei)
    var half = transport(p, x, lt(p, x, d if to_spec else b), ek, better)
    var done = transport(p, y, lt(p, a if to_spec else c, y), ei, half)
    var absurd = p.apps(witness, [i, other, done])
    p.roots.append(p.lams([n, m, k, valid, witness, i, other, better], absurd))


def _shift_remaining(mut p: Terms) -> Int:
    # i <= n implies (n+1)-i = (n-i)+1. At i+1, split n and use the
    # induction hypothesis after removing one column from each side.
    var i = p.n()
    var n = p.n()
    var sn = succ(p, n)
    var si = succ(p, i)
    var eq = p.eq(remaining(p, sn, i), succ(p, remaining(p, n, i)))
    var body = p.pi(n, implies(p, le(p, i, n), eq))
    var prior = p.variable(body)
    var start = p.lams([n, p.variable(le(p, p.zero(), n))], refl(p, sn))
    var empty = p.variable(falsehood(p))
    var zero_case = p.eq(
        remaining(p, p.one(), si), succ(p, remaining(p, p.zero(), si))
    )
    var step = p.eq(remaining(p, sn, si), succ(p, remaining(p, n, si)))
    var cases_n = cases(
        p,
        n,
        implies(p, le(p, si, n), step),
        p.lam(empty, p.app(empty, zero_case)),
        p.app(prior, n),
    )
    return induction(p, i, body, start, prior, cases_n)


def _range(mut p: Terms, g: Project):
    var n = p.n()
    var m = nat_fn(p)
    var i = p.n()
    var valid = p.variable(le(p, i, n))
    var left = remaining(p, n, i)
    var start = remaining(p, succ(p, n), i)
    var shift = p.apps(_shift_remaining(p), [i, n, valid])
    var x = p.n()
    var bit = p.add(CASE, left, p.one(), p.app(m, i))
    var lifted = congruent(p, x, p.add(CASE, bit, p.zero(), x), start, shift)
    # Handle the sentinel separately from an ordinary column.
    var b = p.add(CASE, x, p.one(), p.app(m, i))
    var cast = p.add(CASE, b, p.zero(), succ(p, x))
    var scaled = p.add(CASE, p.app(m, i), p.zero(), succ(p, x))
    var eq = p.eq(cast, p.add(CASE, x, p.one(), scaled))
    var ordinary = p.add(CASE, p.app(m, i), p.zero(), succ(p, succ(p, x)))
    var split = cases(p, x, eq, refl(p, p.one()), refl(p, ordinary))
    var result = chain(p, score(p, g, n, m, i), lifted, p.app(split, left))
    p.roots.append(p.lams([n, m, i, valid], result))


def prove(mut p: Terms, g: Project) -> RangeLaws:
    """Transport maximality in both directions using the emitted range."""
    var equation = len(p.roots)
    _range(p, g)
    var to_spec = len(p.roots)
    _transfer(p, g, equation, True)
    var from_spec = len(p.roots)
    _transfer(p, g, equation, False)
    return RangeLaws(to_spec, from_spec)

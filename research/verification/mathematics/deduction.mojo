"""Small proof constructors. Every resulting term is checked by kernel.mojo."""

from syntax import Terms, INDUCT, SUBST, REFL
from logic import implies, prop_var


def refl(mut p: Terms, x: Int) -> Int:
    return p.add(REFL, x)


def transport(mut p: Terms, x: Int, body: Int, eq: Int, value: Int) -> Int:
    """Move a proof of body(left) across an equality left = right."""
    return p.add(SUBST, p.lam(x, body), eq, value)


def flip(mut p: Terms, a: Int, ab: Int) -> Int:
    var x = p.n()
    return transport(p, x, p.eq(x, a), ab, refl(p, a))


def chain(mut p: Terms, a: Int, ab: Int, bc: Int) -> Int:
    var x = p.n()
    return transport(p, x, p.eq(a, x), bc, ab)


def congruent(mut p: Terms, x: Int, body: Int, a: Int, eq: Int) -> Int:
    var start = p.app(p.lam(x, body), a)
    return transport(p, x, p.eq(start, body), eq, refl(p, start))


def induction(
    mut p: Terms, k: Int, body: Int, base: Int, prior: Int, step: Int
) -> Int:
    """Prove forall k, body(k) with the supplied induction hypothesis."""
    return p.add(INDUCT, p.lam(k, body), base, p.lams([k, prior], step))


def cases(mut p: Terms, k: Int, body: Int, base: Int, step: Int) -> Int:
    return induction(p, k, body, base, p.variable(body), step)


def split(
    mut p: Terms, x: Int, goal: Int, k: Int, at_zero: Int, at_succ: Int
) -> Int:
    """Given 0=x -> G and S k=x -> G, prove G."""
    var family = implies(p, p.eq(k, x), goal)
    return p.apps(cases(p, k, family, at_zero, at_succ), [x, refl(p, x)])


def inject(mut p: Terms, a: Int, b: Int, proof: Int, left: Bool) -> Int:
    var r = prop_var(p)
    var f = p.variable(implies(p, a, r))
    var g = p.variable(implies(p, b, r))
    return p.lams([r, f, g], p.app(f if left else g, proof))

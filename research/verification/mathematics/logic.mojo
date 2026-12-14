"""Definitions in the object language. All variables range over naturals
unless explicitly bound to a function, proposition or proof.
"""

from syntax import Terms, CASE, SUCC, REC


def succ(mut t: Terms, x: Int) -> Int:
    return t.add(SUCC, x)


def pred(mut t: Terms, x: Int) -> Int:
    var k = t.n()
    return t.add(REC, x, t.zero(), t.lams([k, t.n()], k))


def nat_fn(mut t: Terms) -> Int:
    """A row, extended arbitrarily beyond its logical length."""
    return t.variable(t.pi(t.n(), t.nat()))


def prop_var(mut t: Terms) -> Int:
    return t.variable(t.prop())


def implies(mut t: Terms, a: Int, b: Int) -> Int:
    return t.pi(t.variable(a), b)


def falsehood(mut t: Terms) -> Int:
    var r = prop_var(t)
    return t.pi(r, r)


def truth(mut t: Terms) -> Int:
    return t.eq(t.zero(), t.zero())


def either(mut t: Terms, a: Int, b: Int) -> Int:
    """An alternative proved by satisfying any consumer of either branch."""
    var r = prop_var(t)
    return t.pis(
        [r, t.variable(implies(t, a, r)), t.variable(implies(t, b, r))], r
    )


def lt(mut t: Terms, a: Int, b: Int) -> Int:
    """a < 0 is false. 0 < S b is true. S a < S b reduces to a < b."""
    var base = t.lam(t.n(), falsehood(t))
    var prev = t.variable(t.pi(t.n(), t.prop()))
    var x = t.n()
    var step = t.lams(
        [t.n(), prev, x],
        t.add(CASE, x, truth(t), t.app(prev, pred(t, x))),
    )
    return t.app(t.add(REC, b, base, step), a)


def le(mut t: Terms, a: Int, b: Int) -> Int:
    return lt(t, a, succ(t, b))


def advance(mut t: Terms, start: Int, steps: Int) -> Int:
    """Advance zero times by identity, or advance once then iterate."""
    var x = t.n()
    var base = t.lam(x, x)
    var f = nat_fn(t)
    var step = t.lams([t.n(), f, x], t.app(f, succ(t, x)))
    return t.app(t.add(REC, steps, base, step), start)


def remaining(mut t: Terms, length: Int, index: Int) -> Int:
    """Truncated difference. Removing a head decreases both arguments."""
    var x = t.n()
    var base = t.lam(x, x)
    var f = nat_fn(t)
    var step = t.lams([t.n(), f, x], t.app(f, pred(t, x)))
    return t.app(t.add(REC, index, base, step), length)

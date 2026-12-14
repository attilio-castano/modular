"""Exercise the logical kernel and evidence codec without MAX or a producer."""

from std.testing import assert_equal
from syntax import CASE, REFL, SUBST, SUCC, USE, Terms
from kernel import ACCEPTED, INVALID, MISMATCH, EXHAUSTED, check
from evidence import encode, unpack


def _transport() raises:
    var goal = Terms()
    var n = goal.n()
    goal.roots.append(goal.pi(n, goal.eq(n, n)))
    var p = Terms()
    var x = p.n()
    p.roots.append(p.lam(x, p.add(REFL, x)))
    var decoded = unpack(encode(p) + "\n")
    assert_equal(check(decoded, goal), ACCEPTED)
    assert_equal(check(decoded, goal, 1), EXHAUSTED)
    var other = Terms()
    other.roots.append(other.eq(other.zero(), other.zero()))
    assert_equal(check(decoded, other), MISMATCH)
    _ = decoded.app(decoded.nat(), decoded.zero())
    assert_equal(check(decoded, goal), INVALID)

    # Framing failure is distinct from kernel rejection.
    for bad in ["", "2 1 1 3 -1 -1 -1 0\n", "1 1 1 3 -1 -1 -1 0 1\n"]:
        try:
            _ = unpack(String(bad))
        except:
            continue
        raise Error("bad frame accepted")


def _goals() -> Terms:
    """Require forall n, 0 != S n and transitivity on all naturals."""
    var g = Terms()
    var n = g.n()
    var r = g.variable(g.prop())
    var equal = g.variable(g.eq(g.zero(), g.add(SUCC, n)))
    g.roots.append(g.pis([n, equal, r], r))
    var a = g.n()
    var b = g.n()
    var c = g.n()
    var xy = g.variable(g.eq(a, b))
    var yz = g.variable(g.eq(b, c))
    g.roots.append(g.pis([a, b, c, xy, yz], g.eq(a, c)))
    return g^


def _prove() -> Terms:
    """Derive zero/successor disjointness and transitivity from transport."""
    var p = Terms()
    var n = p.n()
    var zero = p.zero()
    var h = p.variable(p.eq(zero, p.add(SUCC, n)))
    # D(0) = (0 = 0), D(S n) = forall P : Prop, P.
    var r = p.variable(p.prop())
    var x = p.n()
    var discriminator = p.lam(x, p.add(CASE, x, p.eq(zero, zero), p.pi(r, r)))
    var absurd = p.add(SUBST, discriminator, h, p.add(REFL, zero))
    p.roots.append(p.lams([n, h], absurd))

    var a = p.n()
    var b = p.n()
    var c = p.n()
    var ab = p.variable(p.eq(a, b))
    var bc = p.variable(p.eq(b, c))
    var z = p.n()
    var ac = p.add(SUBST, p.lam(z, p.eq(a, z)), bc, ab)
    p.roots.append(p.lams([a, b, c, ab, bc], ac))
    return p^


def _capture() raises:
    # (λf x. f x) (λa b. a) reduces under x, then under b. Capture
    # would silently turn the first projection into the second one.
    var p = Terms()
    var f = p.variable(p.pis([p.n(), p.n()], p.nat()))
    var x = p.n()
    var apply = p.lams([f, x], p.app(f, x))
    var a = p.n()
    var first = p.lams([a, p.n()], a)
    var result = p.apps(apply, [first, p.zero(), p.one()])
    p.roots.append(p.add(REFL, result))
    var g = Terms()
    g.roots.append(g.eq(g.zero(), g.zero()))
    assert_equal(check(p, g), ACCEPTED)
    g.roots[0] = g.eq(g.one(), g.one())
    assert_equal(check(p, g), MISMATCH)

    # A free argument can have the same graph identity as an inner binder.
    var y = p.n()
    var keep = p.app(p.lams([x, y], x), y)
    p.roots[0] = p.lam(y, p.add(REFL, p.app(keep, p.one())))
    var z = g.n()
    g.roots[0] = g.pi(z, g.eq(z, z))
    assert_equal(check(p, g), ACCEPTED)
    g.roots[0] = g.pi(z, g.eq(g.one(), g.one()))
    assert_equal(check(p, g), MISMATCH)


def _malformed() raises:
    var g = _goals()
    # Both roots have the requested types but are only assumptions.
    var p = g.copy()
    for i in range(len(g.roots)):
        p.roots[i] = p.variable(g.roots[i])
    assert_equal(check(p, g), INVALID)
    p = _prove()
    p.roots[0] = p.add(USE, len(p.nodes))
    assert_equal(check(p, g), INVALID)
    p = _prove()
    p.roots[0] = -1
    assert_equal(check(p, g), INVALID)
    p = _prove()
    # Every node is checked, even outside the roots.
    _ = p.app(p.nat(), p.zero())
    assert_equal(check(p, g), INVALID)
    p = _prove()
    _ = p.add(0)
    assert_equal(check(p, g), INVALID)
    p = _prove()
    _ = p.add(REFL, p.zero(), p.one())
    assert_equal(check(p, g), INVALID)
    p = _prove()
    _ = p.add(CASE, p.zero(), p.zero(), p.eq(p.zero(), p.zero()))
    assert_equal(check(p, g), INVALID)
    p = _prove()
    var n = p.n()
    var h = p.variable(p.eq(n, p.zero()))
    _ = p.lam(n, h)
    assert_equal(check(p, g), INVALID)
    p = _prove()
    _ = p.add(USE, p.add(REFL, p.n()))
    assert_equal(check(p, g), INVALID)
    p = _prove()
    var x = p.n()
    var motive = p.lam(x, p.eq(x, x))
    _ = p.add(SUBST, motive, p.add(REFL, p.zero()), p.add(REFL, p.one()))
    assert_equal(check(p, g), INVALID)
    p = _prove()
    p.roots[0] = p.roots[1]
    assert_equal(check(p, g), MISMATCH)
    p = _prove()
    g.roots[0] = g.nat()
    assert_equal(check(p, g), INVALID)


def main() raises:
    var p = _prove()
    var g = _goals()
    assert_equal(check(p, g), ACCEPTED)
    assert_equal(check(p, g, 1), EXHAUSTED)
    var deep = p.zero()
    for _ in range(270):
        deep = p.add(SUCC, deep)
    _ = p.lam(p.n(), deep)
    assert_equal(check(p, g), EXHAUSTED)
    _transport()
    _capture()
    _malformed()
    print("PASS transport, conversion, capture avoidance and proof rejection")

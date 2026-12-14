"""Order and capacity statements independent of any implementation."""

from syntax import Terms
from logic import advance, falsehood, le, lt, succ


def arithmetic() -> Terms:
    """Reflexivity, weakening, asymmetry, successor shift and zero origin."""
    var t = Terms()
    var a = t.n()
    var b = t.n()
    t.roots.append(t.pi(b, le(t, b, b)))
    t.roots.append(t.pis([b, a, t.variable(lt(t, a, b))], le(t, a, b)))
    t.roots.append(
        t.pis(
            [b, a, t.variable(lt(t, a, b)), t.variable(lt(t, b, a))],
            falsehood(t),
        )
    )
    t.roots.append(
        t.pis(
            [b, a],
            t.eq(advance(t, succ(t, a), b), succ(t, advance(t, a, b))),
        )
    )
    t.roots.append(t.pi(b, t.eq(advance(t, t.zero(), b), b)))
    return t^


def capacity(mut t: Terms, n: Int, i: Int, pos: Int, limit: Int):
    """Weakening, monotonicity of advancement and transitivity."""
    t.roots.append(
        t.pis([limit, i, t.variable(le(t, succ(t, i), limit))], le(t, i, limit))
    )
    t.roots.append(
        t.pis(
            [
                n,
                pos,
                i,
                limit,
                t.variable(le(t, i, n)),
                t.variable(le(t, advance(t, pos, n), limit)),
            ],
            le(t, advance(t, pos, i), limit),
        )
    )
    t.roots.append(
        t.pis(
            [n, i, limit, t.variable(le(t, i, n)), t.variable(le(t, n, limit))],
            le(t, i, limit),
        )
    )


def increments(mut t: Terms):
    """Successive increments commute. Either argument cancels."""
    var a = t.n()
    var b = t.n()
    var c = t.n()
    t.roots.append(
        t.pis(
            [b, c, a],
            t.eq(
                advance(t, advance(t, a, c), b), advance(t, advance(t, a, b), c)
            ),
        )
    )
    var same_steps = t.eq(advance(t, a, c), advance(t, b, c))
    t.roots.append(t.pis([c, a, b, t.variable(same_steps)], t.eq(a, b)))
    var same_start = t.eq(advance(t, c, a), advance(t, c, b))
    t.roots.append(t.pis([c, a, b, t.variable(same_start)], t.eq(a, b)))

"""Finite nonempty binary reductions as their induction principle.

S is a predicate on the visited columns. Neither order nor multiplicity
is exposed. At a tie either operand may supply the surviving pair.
"""

from syntax import Terms
from logic import either, falsehood, implies, le, lt, nat_fn


def subset(mut t: Terms) -> Int:
    return t.variable(t.pi(t.n(), t.prop()))


def singleton(mut t: Terms, x: Int) -> Int:
    var i = t.n()
    return t.lam(i, t.eq(i, x))


def union_of(mut t: Terms, a: Int, b: Int) -> Int:
    var i = t.n()
    return t.lam(i, either(t, t.app(a, i), t.app(b, i)))


def family(mut t: Terms) -> Int:
    return t.variable(t.pis([subset(t), t.n()], t.prop()))


def leaf(mut t: Terms, n: Int, f: Int) -> Int:
    var i = t.n()
    return t.pi(i, implies(t, le(t, i, n), t.apps(f, [singleton(t, i), i])))


def join(mut t: Terms, score: Int, f: Int, keep_left: Bool) -> Int:
    var a = subset(t)
    var b = subset(t)
    var x = t.n()
    var y = t.n()
    var left = t.variable(t.apps(f, [a, x]))
    var right = t.variable(t.apps(f, [b, y]))
    var win = x if keep_left else y
    var lose = y if keep_left else x
    var ok = t.variable(le(t, t.app(score, lose), t.app(score, win)))
    var result = t.apps(f, [union_of(t, a, b), win])
    return t.pis([a, b, x, y, left, right, ok], result)


def tree(mut t: Terms, n: Int, score: Int, s: Int, k: Int) -> Int:
    """Every property preserved by indexed leaves and both legal joins."""
    var f = family(t)
    return t.pis(
        [
            f,
            t.variable(leaf(t, n, f)),
            t.variable(join(t, score, f, True)),
            t.variable(join(t, score, f, False)),
        ],
        t.apps(f, [s, k]),
    )


def full(mut t: Terms, n: Int, s: Int) -> Int:
    """Cover every column, including the sentinel at n."""
    var i = t.n()
    return t.pi(i, implies(t, le(t, i, n), t.app(s, i)))


def upper(mut t: Terms, score: Int, s: Int, k: Int) -> Int:
    var i = t.n()
    return t.pi(
        i, implies(t, t.app(s, i), le(t, t.app(score, i), t.app(score, k)))
    )


def greatest(mut t: Terms, n: Int, score: Int, k: Int) -> Int:
    var i = t.n()
    var better = lt(t, t.app(score, k), t.app(score, i))
    return t.pis([i, t.variable(le(t, i, n)), t.variable(better)], falsehood(t))


def required(mut t: Terms):
    """All three facts hold for arbitrary natural scores, including ties."""
    var n = t.n()
    var score = nat_fn(t)
    var s = subset(t)
    var k = t.n()
    var reduced = t.variable(tree(t, n, score, s, k))
    var args: List[Int] = [n, score, s, k, reduced]
    t.roots.append(t.pis(args, le(t, k, n)))
    t.roots.append(t.pis(args, upper(t, score, s, k)))
    args.append(t.variable(full(t, n, s)))
    t.roots.append(t.pis(args, greatest(t, n, score, k)))


def consume(mut t: Terms, n: Int, score: Int, through: Int, r: Int) -> Int:
    var s = subset(t)
    var k = t.n()
    var built = t.variable(tree(t, n, score, s, k))
    var covers = t.variable(full(t, through, s))
    return t.pis([s, k, built, covers], r)


def exists(mut t: Terms, n: Int, score: Int, through: Int) -> Int:
    """A reduction with every column up to and including 'through'."""
    var r = t.variable(t.prop())
    return t.pi(r, implies(t, consume(t, n, score, through, r), r))


def without_coverage(mut t: Terms) -> Int:
    var n = t.n()
    var score = nat_fn(t)
    var s = subset(t)
    var k = t.n()
    var reduced = t.variable(tree(t, n, score, s, k))
    return t.pis([n, score, s, k, reduced], greatest(t, n, score, k))


def existence(mut t: Terms):
    var n = t.n()
    var score = nat_fn(t)
    t.roots.append(t.pis([n, score], exists(t, n, score, n)))


def examples(mut t: Terms):
    existence(t)
    t.roots.append(implies(t, without_coverage(t), falsehood(t)))

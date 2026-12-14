"""Derive global maximality from local choices and independent coverage."""

from syntax import Terms
from logic import le, lt, nat_fn, succ
from deduction import flip, transport
from schedule import full, subset, tree, upper
import order


def _merge(
    mut p: Terms, score: Int, f: Int, keep: Bool, bound: Bool, transitive: Int
) -> Int:
    var a = subset(p)
    var b = subset(p)
    var x = p.n()
    var y = p.n()
    var left = p.variable(p.apps(f, [a, x]))
    var right = p.variable(p.apps(f, [b, y]))
    var win = x if keep else y
    var lose = y if keep else x
    var hi = p.app(score, win)
    var lo = p.app(score, lose)
    var ok = p.variable(le(p, lo, hi))
    var params: List[Int] = [a, b, x, y, left, right, ok]
    if bound:
        return p.lams(params, left if keep else right)

    # An arbitrary member of the union came from at least one child.
    var i = p.n()
    var ai = p.variable(p.app(a, i))
    var bi = p.variable(p.app(b, i))
    var here = p.apps(left, [i, ai])
    var there = p.apps(right, [i, bi])
    var value = p.app(score, i)
    var trans = p.use(transitive)
    if keep:
        there = p.apps(trans, [lo, value, hi, there, ok])
    else:
        here = p.apps(trans, [lo, value, hi, here, ok])
    from logic import either

    var member = p.variable(either(p, p.app(a, i), p.app(b, i)))
    var claim = le(p, value, hi)
    var proof = p.apps(member, [claim, p.lam(ai, here), p.lam(bi, there)])
    return p.lams(params, p.lams([i, member], proof))


def _fold(
    mut p: Terms, n: Int, score: Int, summary: Int, bound: Bool, transitive: Int
) -> Int:
    var subset_ = subset(p)
    var k = p.n()
    var i = p.n()
    var ok = p.variable(le(p, i, n))
    var leaf = p.lams([i, ok], ok)
    var property_ = le(p, k, n)
    if not bound:
        var member = p.n()
        var same = p.variable(p.eq(member, i))
        var x = p.n()
        var top = p.app(score, i)
        var at_leaf = p.app(p.use(order.SELF), top)
        var fact = transport(
            p, x, le(p, p.app(score, x), top), flip(p, member, same), at_leaf
        )
        leaf = p.lams([i, ok, member, same], fact)
        property_ = upper(p, score, subset_, k)
    var f = p.lams([subset_, k], property_)
    var a = _merge(p, score, f, True, bound, transitive)
    var b = _merge(p, score, f, False, bound, transitive)
    return p.apps(summary, [f, leaf, a, b])


@fieldwise_init
struct TreeLaws(ImplicitlyCopyable):
    var valid: Int
    var maximal: Int


def prove(mut p: Terms, transitive: Int) -> TreeLaws:
    """Apply the two invariants and exclude a larger covered value."""
    var n = p.n()
    var score = nat_fn(p)
    var s = subset(p)
    var k = p.n()
    var summary = p.variable(tree(p, n, score, s, k))
    var args: List[Int] = [n, score, s, k, summary]
    var valid_slot = len(p.roots)
    p.roots.append(p.lams(args, _fold(p, n, score, summary, True, transitive)))
    var upper_slot = len(p.roots)
    p.roots.append(p.lams(args, _fold(p, n, score, summary, False, transitive)))
    var covers = p.variable(full(p, n, s))
    var i = p.n()
    var valid = p.variable(le(p, i, n))
    var x = p.app(score, k)
    var y = p.app(score, i)
    var larger = p.variable(lt(p, x, y))
    var member = p.apps(covers, [i, valid])
    var at_most = p.apps(p.apps(p.use(upper_slot), args), [i, member])
    # x < y and y <= x would give S x <= x, hence x < x.
    var self_less = p.apps(
        p.use(transitive), [y, succ(p, x), x, larger, at_most]
    )
    var false_ = p.apps(p.use(order.ASYMMETRY), [x, x, self_less, self_less])
    args.extend([covers, i, valid, larger])
    var maximal = len(p.roots)
    p.roots.append(p.lams(args, false_))
    return TreeLaws(valid_slot, maximal)

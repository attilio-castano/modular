"""Construct a covered tree for every score function. Show why coverage matters."""

from syntax import Terms
from logic import either, falsehood, implies, le, lt, nat_fn, prop_var, succ
from deduction import cases, induction, inject, refl
import schedule
import order


def _total(mut p: Terms) -> Int:
    var x = p.n()
    var y = p.n()
    var z = p.zero()
    var sx = succ(p, x)
    var cmp = either(p, le(p, x, y), le(p, y, x))
    var h = p.variable(p.pi(y, cmp))
    var base = p.lam(y, inject(p, le(p, z, y), le(p, y, z), refl(p, z), True))
    var at_zero = inject(p, le(p, sx, z), le(p, z, sx), refl(p, z), False)
    var body = either(p, le(p, sx, y), le(p, y, sx))
    var step = cases(p, y, body, at_zero, p.app(h, y))
    return induction(p, x, p.pi(y, cmp), base, h, step)


def _rules(mut p: Terms, n: Int, score: Int) -> List[Int]:
    var f = schedule.family(p)
    return [
        f,
        p.variable(schedule.leaf(p, n, f)),
        p.variable(schedule.join(p, score, f, True)),
        p.variable(schedule.join(p, score, f, False)),
    ]


def _leaf(mut p: Terms, n: Int, score: Int, i: Int, ok: Int) -> Int:
    var rules = _rules(p, n, score)
    return p.lams(rules, p.apps(rules[1], [i, ok]))


def _start(mut p: Terms, n: Int, score: Int, last: Int) -> Int:
    var zero = p.zero()
    var valid = p.variable(le(p, zero, n))
    var r = prop_var(p)
    var consume = p.variable(schedule.consume(p, n, score, zero, r))
    var i = p.n()
    var ok = p.variable(le(p, i, zero))
    var impossible = p.variable(falsehood(p))
    var target = p.eq(i, zero)
    var e = p.variable(target)
    var proof = p.apps(
        last,
        [
            zero,
            i,
            ok,
            target,
            p.lam(impossible, p.app(impossible, target)),
            p.lam(e, e),
        ],
    )
    var coverage = p.lams([i, ok], proof)
    var leaf = _leaf(p, n, score, zero, valid)
    var done = p.apps(
        consume, [schedule.singleton(p, zero), zero, leaf, coverage]
    )
    return p.lams([valid, r, consume], done)


def _step(
    mut p: Terms, n: Int, score: Int, j: Int, h: Int, last: Int, weaken: Int
) -> Int:
    var sn = succ(p, j)
    var ok = p.variable(le(p, sn, n))
    var r = prop_var(p)
    var consume = p.variable(schedule.consume(p, n, score, sn, r))
    var s = schedule.subset(p)
    var k = p.n()
    var prev = p.variable(schedule.tree(p, n, score, s, k))
    var covered = p.variable(schedule.full(p, j, s))
    var new_set = schedule.singleton(p, sn)
    var both = schedule.union_of(p, s, new_set)
    var i = p.n()
    var valid = p.variable(le(p, i, sn))
    var before = p.variable(lt(p, i, sn))
    var equal = p.variable(p.eq(i, sn))
    var a = p.app(s, i)
    var b = p.eq(i, sn)
    var earlier = p.lam(
        before, inject(p, a, b, p.apps(covered, [i, before]), True)
    )
    var here = p.lam(equal, inject(p, a, b, equal, False))
    var all_i = p.apps(last, [sn, i, valid, either(p, a, b), earlier, here])
    var coverage = p.lams([i, valid], all_i)
    # Compare the previous survivor with the new leaf. Both continuations
    # produce a legal reduction and give its result to the same consumer.
    var rules = _rules(p, n, score)
    var left = p.apps(prev, rules)
    var right = p.apps(rules[1], [sn, ok])
    var x = p.app(score, k)
    var y = p.app(score, sn)
    var keep = p.variable(le(p, y, x))
    var take = p.variable(le(p, x, y))
    var l = p.lams(
        rules, p.apps(rules[2], [s, new_set, k, sn, left, right, keep])
    )
    var u = p.lams(
        rules, p.apps(rules[3], [s, new_set, k, sn, left, right, take])
    )
    var keep_case = p.lam(keep, p.apps(consume, [both, k, l, coverage]))
    var take_case = p.lam(take, p.apps(consume, [both, sn, u, coverage]))
    var choose = p.apps(_total(p), [y, x, r, keep_case, take_case])
    var next = p.lams([s, k, prev, covered], choose)
    var smaller = p.apps(p.use(weaken), [n, j, ok])
    return p.lams([ok, r, consume], p.apps(h, [smaller, r, next]))


def prove(mut p: Terms, weaken: Int):
    var n = p.n()
    var score = nat_fn(p)
    var j = p.n()
    var goal = implies(p, le(p, j, n), schedule.exists(p, n, score, j))
    var h = p.variable(goal)
    var last = order.last(p)
    var base = _start(p, n, score, last)
    var grow = _step(p, n, score, j, h, last, weaken)
    var prefixes = induction(p, j, goal, base, h, grow)
    p.roots.append(
        p.lams([n, score], p.apps(prefixes, [n, p.app(p.use(order.SELF), n)]))
    )

    # Dropping coverage would make a single leaf 0 a maximizer on [0,1].
    var wrong = p.variable(schedule.without_coverage(p))
    var zero = p.zero()
    var one = p.one()
    var unit = refl(p, zero)
    var f = p.lam(j, j)
    var leaf = _leaf(p, one, f, zero, unit)
    var absurd = p.apps(
        wrong,
        [one, f, schedule.singleton(p, zero), zero, leaf, one, unit, unit],
    )
    p.roots.append(p.lam(wrong, absurd))

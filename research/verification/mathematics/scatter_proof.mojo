"""Proofs about one output cell, independent of rank and batch size."""

from syntax import Terms, CASE
from logic import advance, falsehood, lt, nat_fn, succ, truth
from deduction import chain, congruent, flip, induction, refl, transport
import scatter
import order


def _prefix(mut p: Terms, n: Int, all_rows: Int) -> Int:
    var i = p.n()
    var h = p.variable(lt(p, i, n))
    var valid = p.apps(p.use(order.WEAKEN), [n, i, h])
    return p.lams([i, h], p.apps(all_rows, [i, valid]))


def _empty(mut p: Terms):
    var n = p.n()
    var tags = nat_fn(p)
    var values = nat_fn(p)
    var seed = p.n()
    var old = scatter.run(p, n, tags, values, seed)
    var none = p.variable(scatter.misses(p, n, tags))
    var body = p.pis([tags, values, seed, none], p.eq(old, seed))
    var h = p.variable(body)
    var z = p.zero()
    var empty = p.variable(scatter.misses(p, z, tags))
    var base = p.lams([tags, values, seed, empty], refl(p, seed))
    var skipped = p.variable(scatter.misses(p, succ(p, n), tags))
    var prev = p.apps(h, [tags, values, seed, _prefix(p, n, skipped)])
    var last = p.apps(skipped, [n, p.app(p.use(order.SELF), n)])
    var x = p.n()
    var reverse = flip(p, p.app(tags, n), last)
    var end = transport(
        p, x, p.eq(scatter.write(p, x, values, old), seed), reverse, prev
    )
    var step = p.lams([tags, values, seed, skipped], end)
    p.roots.append(induction(p, n, body, base, h, step))


def _mapped(mut p: Terms):
    var n = p.n()
    var tags = nat_fn(p)
    var values = nat_fn(p)
    var seed = p.n()
    var src = p.n()
    var value = p.app(values, src)
    var old = scatter.run(p, n, tags, values, seed)
    var agree = p.variable(scatter.agrees(p, n, tags, src))
    var args: List[Int] = [tags, values, seed, src, agree]
    args.extend(scatter.witness(p, n, tags, src))
    var claim = p.pis(args, p.eq(old, value))
    var ih = p.variable(claim)
    var z = p.zero()
    var empty = p.variable(scatter.agrees(p, z, tags, src))
    var impossible = scatter.witness(p, z, tags, src)
    var params: List[Int] = [tags, values, seed, src, empty]
    params.extend(impossible.copy())
    var base = p.lams(params, p.app(impossible[1], p.eq(seed, value)))

    var more = succ(p, n)
    var all_rows = p.variable(scatter.agrees(p, more, tags, src))
    var here = p.apps(all_rows, [n, p.app(p.use(order.SELF), n)])
    var hit = scatter.witness(p, more, tags, src)
    var j = hit[0]
    var tag = p.app(tags, n)
    var miss = p.variable(p.eq(tag, z))
    var write = p.variable(p.eq(tag, succ(p, src)))
    var x = p.n()
    var equation = p.eq(scatter.write(p, x, values, old), value)
    var target = p.eq(scatter.write(p, tag, values, old), value)
    # A matching final write wins regardless of its predecessors.
    var saved = transport(p, x, equation, flip(p, tag, write), refl(p, value))
    # If the last update misses, a witnessed hit must be earlier.
    var prior = p.variable(lt(p, j, n))
    var prefix = _prefix(p, n, all_rows)
    var by_ih = p.apps(ih, [tags, values, seed, src, prefix, j, prior, hit[2]])
    var kept = transport(p, x, equation, flip(p, tag, miss), by_ih)
    var last = p.variable(p.eq(j, n))
    var equal = congruent(p, x, p.app(tags, x), j, last)
    var at_zero = chain(p, p.app(tags, j), equal, miss)
    var bad = chain(p, z, flip(p, p.app(tags, j), at_zero), hit[2])
    var bot = transport(
        p, x, p.add(CASE, x, truth(p), falsehood(p)), bad, refl(p, z)
    )
    var contradiction = p.app(bot, target)
    var covered = p.apps(
        order.last(p),
        [n, j, hit[1], target, p.lam(prior, kept), p.lam(last, contradiction)],
    )
    var solved = p.apps(
        here, [target, p.lam(miss, covered), p.lam(write, saved)]
    )
    var step_args: List[Int] = [tags, values, seed, src, all_rows]
    step_args.extend(hit^)
    p.roots.append(induction(p, n, claim, base, ih, p.lams(step_args, solved)))


def _orders(mut p: Terms, mapped: Int):
    var src = p.n()
    var values = nat_fn(p)
    var seed = p.n()
    var params: List[Int] = [src, values, seed]
    var proof = List[Int]()
    var results = List[Int]()
    for _ in range(2):
        var n = p.n()
        var tags = nat_fn(p)
        var same = p.variable(scatter.agrees(p, n, tags, src))
        var hit = scatter.witness(p, n, tags, src)
        params.extend([n, tags, same])
        params.extend(hit.copy())
        var args: List[Int] = [n, tags, values, seed, src, same]
        args.extend(hit^)
        proof.append(p.apps(p.use(mapped), args))
        results.append(scatter.run(p, n, tags, values, seed))
    var equation = chain(p, results[0], proof[0], flip(p, results[1], proof[1]))
    p.roots.append(p.lams(params, equation))

    # Two sources claim this destination. Reversing them changes its value.
    var wrong = p.variable(scatter.agreement(p, False))
    var z = p.zero()
    var one = p.one()
    var two = succ(p, one)
    var i = p.n()
    var identity = p.lam(i, i)
    var first = p.lam(i, p.add(CASE, i, one, two))
    var last = p.lam(i, p.add(CASE, i, two, one))
    var unit = refl(p, z)
    var seen = refl(p, one)
    var false_eq = p.apps(
        wrong,
        [z, identity, z, two, first, z, unit, seen, two, last, one, unit, seen],
    )
    var bot = transport(
        p, i, p.add(CASE, i, falsehood(p), truth(p)), false_eq, unit
    )
    p.roots.append(p.lam(wrong, bot))


def prove(mut p: Terms, cancel: Int) -> Int:
    var start = len(p.roots)
    _empty(p)
    var mapped = len(p.roots)
    _mapped(p)
    _orders(p, mapped)
    var n = p.n()
    var tags = nat_fn(p)
    var values = nat_fn(p)
    var seed = p.n()
    var none = p.variable(scatter.misses(p, n, tags))
    var args: List[Int] = [n, tags, values, seed, none]
    var empty = p.apps(p.use(start), args)
    var out = scatter.run(p, n, tags, values, seed)
    var x = p.n()
    var staged = p.n()
    var v = p.n()
    var initial = advance(p, x, seed)
    var h = p.variable(p.eq(initial, advance(p, staged, out)))
    var unchanged = congruent(p, v, advance(p, staged, v), out, empty)
    var eq = chain(p, initial, h, unchanged)
    args.extend([x, staged, h])
    p.roots.append(p.lams(args, p.apps(p.use(cancel), [seed, x, staged, eq])))
    return mapped

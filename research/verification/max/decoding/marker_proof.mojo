"""Even the correct first-rejection answer can be suppressed downstream."""

from syntax import Terms, CASE
from logic import nat_fn, remaining, succ, truth, falsehood
from deduction import chain, congruent, flip, induction, refl, transport
from sequences import different
from rejection import first, scan
import driver
import marker
import scan_proof


@fieldwise_init
struct MatchingRow(ImplicitlyCopyable):
    var absent: Int
    var accepted: Int


def _row(mut p: Terms, same: Int) -> MatchingRow:
    var all_hits = len(p.roots)
    var n = p.n()
    var m = p.n()
    var row = p.lam(p.n(), m)
    var mask = marker.mismatch(p, row)
    var z = p.zero()
    var unit = refl(p, z)
    var x = p.n()
    var eq_bit = p.app(p.use(same), m)
    var eq = flip(p, different(p, m, m), eq_bit)
    var count = marker.hits(p, n, row, m)
    var count_goal = p.eq(count, n)
    var prior = p.variable(count_goal)
    var inc = congruent(p, x, succ(p, x), count, prior)
    var step = transport(
        p, x, p.eq(p.add(CASE, x, succ(p, count), count), succ(p, n)), eq, inc
    )
    p.roots.append(p.lam(m, induction(p, n, count_goal, unit, prior, step)))

    var all_ = p.apps(p.use(all_hits), [m, n])
    var zero = chain(
        p,
        different(p, count, n),
        congruent(p, x, different(p, x, n), count, all_),
        p.app(p.use(same), n),
    )
    var flag = congruent(
        p, x, p.add(CASE, x, p.one(), z), different(p, count, n), zero
    )
    var absent = len(p.roots)
    p.roots.append(p.lams([m, n], flag))

    # The tail is the same constant mismatch stream. Rewrite its head
    # by reflexivity of the natural comparison, then apply induction.
    var accepted = first(p, n, mask)
    var goal = p.eq(accepted, n)
    var before = p.variable(goal)
    var next_ = congruent(p, x, succ(p, x), accepted, before)
    var head = p.add(CASE, x, succ(p, accepted), z)
    var progress = transport(p, x, p.eq(head, succ(p, n)), eq, next_)
    var first_match = len(p.roots)
    p.roots.append(p.lam(m, induction(p, n, goal, unit, before, progress)))
    var scanned = len(p.roots)
    var run = p.apps(p.use(scan_proof.PREFIX), [n, mask])
    p.roots.append(
        p.lams(
            [m, n],
            chain(p, scan(p, n, mask), run, p.apps(p.use(first_match), [m, n])),
        )
    )
    return MatchingRow(absent, scanned)


def _verdict(mut p: Terms, facts: MatchingRow, explicit: Bool, end: Int):
    var n = p.n()
    var width = succ(p, n)
    var m = p.n()
    var row = p.lam(p.n(), m)
    var raw = scan(p, width, marker.mismatch(p, row))
    var bonus = p.n()
    var prior = p.n()
    var z = p.zero()
    var flag = z if explicit else marker.absent(p, width, row, m)
    var same_flag = refl(p, z) if explicit else p.apps(
        p.use(facts.absent), [m, width]
    )
    var match_ = p.apps(p.use(facts.accepted), [m, width])
    var x = p.n()
    for f in range(4):
        var expression = driver.observe(
            p, f, width, width, flag, z, raw, row, bonus, p.one(), prior
        )
        var by_raw = driver.observe(
            p, f, width, width, flag, z, x, row, bonus, p.one(), prior
        )
        var by_flag = driver.observe(
            p, f, width, width, x, z, width, row, bonus, p.one(), prior
        )
        var proof = chain(
            p,
            expression,
            congruent(p, x, by_raw, raw, match_),
            congruent(p, x, by_flag, flag, same_flag),
        )
        if explicit and f == driver.TOKEN:
            var at_end = p.apps(p.use(end), [width])
            var last = congruent(
                p,
                x,
                p.add(CASE, x, bonus, m),
                remaining(p, width, width),
                at_end,
            )
            proof = chain(p, expression, proof, last)
        p.roots.append(p.lams([m, n, bonus, prior], proof))


def prove(mut p: Terms, same: Int, end: Int):
    var facts = _row(p, same)
    _verdict(p, facts, False, end)
    _verdict(p, facts, True, end)
    var m = p.n()
    var row = p.lam(p.n(), m)
    var classify = p.variable(p.pi(nat_fn(p), p.nat()))
    var proposal = nat_fn(p)
    var padded = p.variable(p.eq(p.app(classify, row), p.one()))
    var real = p.variable(
        p.pi(proposal, p.eq(p.app(classify, proposal), p.zero()))
    )
    var zero = p.app(real, row)
    var bad = chain(p, p.zero(), flip(p, p.app(classify, row), zero), padded)
    var x = p.n()
    var contradiction = transport(
        p, x, p.add(CASE, x, truth(p), falsehood(p)), bad, refl(p, p.zero())
    )
    p.roots.append(p.lams([m, classify, padded, real], contradiction))

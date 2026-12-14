"""Ask for a false token or cache update while retaining all other goals."""

from std.testing import assert_equal
from std.time import perf_counter_ns
from kernel import ACCEPTED, EXHAUSTED, MISMATCH, check
from logic import advance, nat_fn, succ
from syntax import Terms
from deduction import refl
import outcomes
import driver_proof
import driver


def _packed() raises:
    # The driver binds seven physical columns in a context iteration but
    # steps_dim is zero. Column 0 is recovery 0, not the bonus column.
    var g = Terms()
    var p = Terms()
    var zero = g.zero()
    var v: List[Int] = [zero]
    var u: List[Int] = [p.zero()]
    for i in range(12):
        v.append(succ(g, v[i]))
        u.append(succ(p, u[i]))
    var r = g.lam(g.n(), v[9])
    var wanted = [0, 9, 3, 5]
    for field in range(4):
        var expr = driver.observe(
            g, field, v[7], zero, zero, zero, v[7], r, v[10], v[3], v[2]
        )
        g.roots.append(g.eq(expr, v[wanted[field]]))
        p.roots.append(refl(p, u[wanted[field]]))
    assert_equal(check(p, g), ACCEPTED)
    p.roots[driver.TOKEN] = refl(p, u[10])
    assert_equal(check(p, g), MISMATCH)


def run() raises:
    _packed()
    var g = outcomes.guarded()
    var p = driver_proof.guarded()
    var start = perf_counter_ns()
    var status = check(p, g, 25_000_000)
    print(
        "driver",
        len(g.roots),
        "roots",
        len(p.nodes),
        len(g.nodes),
        "nodes, ns",
        perf_counter_ns() - start,
        "status",
        status,
    )
    assert_equal(status, ACCEPTED)
    assert_equal(check(p, g, 1), EXHAUSTED)
    # Both proposed specifications give a wrong answer on a normal row.
    var n = g.n()
    var steps = g.n()
    var d = g.n()
    var a = g.n()
    var k = g.n()
    var r = nat_fn(g)
    var b = g.n()
    var prompt = g.n()
    var pos = g.n()
    var params: List[Int] = [n, steps, d, a, k, r, b, prompt, pos]
    for field in [driver.TOKEN, driver.POSITION]:
        var actual = driver.observe(
            g, field, n, steps, d, a, k, r, b, prompt, pos
        )
        var wrong = b if field == driver.TOKEN else advance(g, pos, k)
        var index = driver_proof.FIRST_ROW + 3 * field
        var original = g.roots[index]
        g.roots[index] = g.pis(params, g.eq(actual, wrong))
        assert_equal(check(p, g, 25_000_000), MISMATCH)
        g.roots[index] = original
    print(
        "PASS driver observations, prefill, dummy, both gathers, wrong token"
        " and increment"
    )


def main() raises:
    run()

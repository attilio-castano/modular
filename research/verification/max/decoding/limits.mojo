"""Representability under explicit capacity hypotheses. No machine axiom."""

from syntax import Terms
from logic import advance, le, nat_fn, succ
import capacity_proof
from rejection import scan, weight
import bounds
import scan_proof

comptime SMALLER = 16
comptime FITS = 17
comptime TRANSITIVE = 18
comptime WEIGHT = 19
comptime INDEX = 20
comptime COMMIT = 21
comptime POSITION = 22


def _corollaries(mut p: Terms):
    var n = p.n()
    var m = nat_fn(p)
    var i = p.n()
    var cap = p.n()
    var pos = p.n()
    var u = succ(p, n)
    var valid = p.variable(le(p, i, n))
    var weights = p.variable(le(p, u, cap))
    var bound = p.apps(p.use(bounds.BOUND), [n, m, i, valid])
    var trans = p.use(TRANSITIVE)
    var ok = p.apps(trans, [u, weight(p, n, m, i), cap, bound, weights])
    p.roots.append(p.lams([n, m, i, cap, valid, weights], ok))
    var r = scan(p, n, m)
    var indices = p.variable(le(p, n, cap))
    var small = p.apps(p.use(scan_proof.IN_RANGE), [n, m])
    var value = p.apps(trans, [n, r, cap, small, indices])
    p.roots.append(p.lams([n, m, cap, indices], value))
    var commit = p.apps(trans, [u, succ(p, r), cap, small, weights])
    p.roots.append(p.lams([n, m, cap, weights], commit))
    var room = p.variable(le(p, advance(p, pos, u), cap))
    var logical = p.apps(p.use(FITS), [u, pos, succ(p, r), cap, small, room])
    p.roots.append(p.lams([n, m, pos, cap, room], logical))


def proofs() -> Terms:
    var p = scan_proof.proofs()
    _ = capacity_proof.prove(p)
    _corollaries(p)
    return p^

"""Produce closed proofs for the independent propositions in laws.mojo."""

from syntax import CASE, REC, REFL, SUBST, SUCC, Terms


def _function(mut p: Terms, arity: Int, result: Int) -> Int:
    var ty = result
    for _ in range(arity):
        ty = p.pi(p.n(), ty)
    return p.variable(ty)


def _separate(mut p: Terms):
    var s = p.n()
    var r = p.n()
    var d = p.n()
    var x = p.n()
    var y = p.n()
    var z = p.n()
    var args: List[Int] = [s, r, d, x, y, z]
    var v = _function(p, 3, p.nat())
    var first = p.apps(v, [s, r, d])
    var last = p.apps(v, [x, y, z])
    var same = p.variable(p.pi(v, p.eq(first, last)))
    # Specialize to three projections.
    for coordinate in [s, r, d]:
        var project = p.lams([s, r, d], coordinate)
        p.roots.append(p.lams(args, p.lam(same, p.app(same, project))))

    # Conversely transport reflexivity through each coordinate of V.
    var hs = p.variable(p.eq(s, x))
    var hr = p.variable(p.eq(r, y))
    var hd = p.variable(p.eq(d, z))
    var i = p.n()
    var src = p.lam(i, p.eq(first, p.apps(v, [i, r, d])))
    var row = p.lam(i, p.eq(first, p.apps(v, [x, i, d])))
    var fld = p.lam(i, p.eq(first, p.apps(v, [x, y, i])))
    var step = p.add(SUBST, src, hs, p.add(REFL, first))
    step = p.add(SUBST, row, hr, step)
    step = p.add(SUBST, fld, hd, step)
    p.roots.append(p.lams(args, p.lams([hs, hr, hd, v], step)))


def _eliminate(mut t: Terms):
    var load = _function(t, 1, t.nat())
    var original = t.n()
    var fused = t.n()
    var relation = _function(t, 4, t.prop())
    var cast = t.n()
    var store = t.n()
    var call = t.n()
    var field = t.n()
    var one = t.one()
    var producer = t.app(load, cast)
    var a = t.variable(t.eq(cast, original))
    var b = t.variable(t.eq(store, producer))
    var c = t.variable(t.eq(call, fused))
    var d = t.variable(t.eq(field, one))
    var h = t.variable(t.apps(relation, [cast, store, call, field]))
    var entries: List[Int] = [cast, store, call, field, a, b, c, d, h]
    var result = t.variable(t.prop())
    var consume = t.variable(t.pis(entries, result))
    var proposed = t.variable(t.pis([result, consume], result))
    var actual = t.app(load, original)
    var goal = t.apps(relation, [original, actual, fused, one])
    var params: List[Int] = [load, original, fused, relation]

    # Substitute the store before the cast. The last motive rewrites both
    # occurrences of the cast, including the one under the load.
    var i = t.n()
    var fix_field = t.lam(i, t.apps(relation, [cast, store, call, i]))
    var fix_call = t.lam(i, t.apps(relation, [cast, store, i, one]))
    var fix_store = t.lam(i, t.apps(relation, [cast, i, fused, one]))
    var fix_cast = t.lam(i, t.apps(relation, [i, t.app(load, i), fused, one]))
    var step = t.add(SUBST, fix_field, d, h)
    step = t.add(SUBST, fix_call, c, step)
    step = t.add(SUBST, fix_store, b, step)
    step = t.add(SUBST, fix_cast, a, step)
    var use = t.apps(proposed, [goal, t.lams(entries, step)])
    t.roots.append(t.lams(params, t.lam(proposed, use)))

    # The canonical four entries themselves witness the existential.
    var valid = t.variable(goal)
    var args: List[Int] = [original, actual, fused, one]
    for value in [original, actual, fused, one]:
        args.append(t.add(REFL, value))
    args.append(valid)
    var witness = t.lams([valid, result, consume], t.apps(consume, args))
    t.roots.append(t.lams(params, witness))


def _on(mut p: Terms, domain: Int, pred: Int) -> Int:
    var i = p.n()
    return p.pis([i, p.variable(p.app(domain, i))], p.app(pred, i))


def _hits(mut p: Terms, domain: Int, edge: Int, target: Int) -> Int:
    var q = _function(p, 1, p.prop())
    var i = p.n()
    var mapped = p.lam(i, p.app(q, p.app(edge, i)))
    var seen = p.variable(_on(p, domain, mapped))
    return p.variable(p.pis([q, seen], _on(p, target, q)))


def _compose(mut p: Terms):
    var outputs = _function(p, 1, p.prop())
    var sites = _function(p, 1, p.prop())
    var cast = _function(p, 1, p.nat())
    var load = _function(p, 1, p.nat())
    var maps: List[Int] = [outputs, sites, cast, load]
    var j = p.n()
    var pj = p.app(load, p.app(cast, j))
    var q = _function(p, 1, p.prop())
    var q_load = p.lam(j, p.app(q, p.app(load, j)))
    var h = p.variable(_on(p, outputs, p.lam(j, p.app(q, pj))))
    var b = _hits(p, outputs, cast, sites)
    var l = _hits(p, sites, load, sites)
    # Push the predicate back along the load, then apply both hypotheses.
    var every_cast = p.apps(b, [q_load, h])
    var end = p.apps(l, [q, every_cast])
    p.roots.append(p.lams(maps, p.lams([b, l, q, h], end)))

    var valid = p.variable(
        _on(p, outputs, p.lam(j, p.app(sites, p.app(cast, j))))
    )
    var combined = _hits(p, outputs, p.lam(j, pj), sites)
    var all_loads = p.variable(_on(p, sites, q_load))
    var hj = p.variable(p.app(outputs, j))
    var site = p.apps(valid, [j, hj])
    var observed = p.apps(all_loads, [p.app(cast, j), site])
    var apply = p.apps(combined, [q, p.lams([j, hj], observed)])
    p.roots.append(p.lams(maps, p.lams([valid, combined, q, all_loads], apply)))


def _distinct(mut p: Terms):
    # A pair i < j cannot be equal. Transport 0 = 0 across a putative
    # equality using a predicate distinguishing 0 from a successor after
    # i predecessor steps. No primitive inequality rule is required.
    var numbers: List[Int] = [p.zero()]
    for i in range(15):
        numbers.append(p.add(SUCC, numbers[i]))
    for n in numbers:
        p.roots.append(p.add(REFL, n))
    var k = p.n()
    var pred = p.lams([k, p.n()], k)
    var x = p.n()
    var truth = p.eq(numbers[0], numbers[0])
    var r = p.variable(p.prop())
    var falsehood = p.pi(r, r)
    var reduced = x
    for i in range(16):
        var motive = p.lam(x, p.add(CASE, reduced, truth, falsehood))
        for j in range(i + 1, 16):
            var h = p.variable(p.eq(numbers[i], numbers[j]))
            var absurd = p.add(SUBST, motive, h, p.add(REFL, numbers[0]))
            p.roots.append(p.lam(h, absurd))
        reduced = p.add(REC, reduced, numbers[0], pred)


def routing() -> Terms:
    """Construct only the general proofs for the compiler adapter."""
    var p = Terms()
    _separate(p)
    _eliminate(p)
    _compose(p)
    return p^


def proofs() -> Terms:
    """Construct all laws without access to the requested goal graph."""
    var p = routing()
    _distinct(p)
    return p^

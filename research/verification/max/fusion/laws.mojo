"""The mathematical contract of direct routing, independent of the prover.

All indices are naturals here. A route has three coordinates, and an
observation can be any function of those coordinates. Predicates encode
domains, so the image lemmas do not require a fixed number of sites.
"""

from syntax import CASE, SUCC, Terms


def _separation(mut g: Terms):
    # Coordinate equality iff every observation agrees. We ask for each
    # implication separately to make the independent coordinates explicit.
    var left: List[Int] = [g.n(), g.n(), g.n()]
    var right: List[Int] = [g.n(), g.n(), g.n()]
    var both = left.copy() + right.copy()
    var observer = g.variable(g.pis([g.n(), g.n(), g.n()], g.nat()))
    var same = g.pi(
        observer, g.eq(g.apps(observer, left), g.apps(observer, right))
    )
    var premises = List[Int]()
    for i in range(3):
        var eq = g.eq(left[i], right[i])
        premises.append(g.variable(eq))
        g.roots.append(g.pis(both, g.pi(g.variable(same), eq)))
    g.roots.append(g.pis(both, g.pis(premises, same)))


def _projection(mut g: Terms):
    # R is arbitrary. Anything the remaining checks ask of the four
    # proposed entries can be asked of the actual route instead.
    var p = g.variable(g.pi(g.n(), g.nat()))
    var b = g.n()
    var a = g.n()
    var r = g.variable(g.pis([g.n(), g.n(), g.n(), g.n()], g.prop()))
    var direct = g.apps(r, [b, g.app(p, b), a, g.one()])
    var c = g.n()
    var k = g.n()
    var f = g.n()
    var h = g.n()
    var q = g.variable(g.prop())
    var body = g.pis(
        [
            c,
            k,
            f,
            h,
            g.variable(g.eq(c, b)),
            g.variable(g.eq(k, g.app(p, c))),
            g.variable(g.eq(f, a)),
            g.variable(g.eq(h, g.one())),
            g.variable(g.apps(r, [c, k, f, h])),
        ],
        q,
    )
    # Church encoding of existence with the four equalities and R.
    var exists = g.pis([q, g.variable(body)], q)
    g.roots.append(g.pis([p, b, a, r, g.variable(exists)], direct))
    g.roots.append(g.pis([p, b, a, r, g.variable(direct)], exists))


def _covers(mut g: Terms, domain: Int, mapping: Int, target: Int) -> Int:
    # Every predicate true on the image holds throughout the target.
    var test = g.variable(g.pi(g.n(), g.prop()))
    var j = g.n()
    var i = g.n()
    var image = g.pis(
        [j, g.variable(g.app(domain, j))], g.app(test, g.app(mapping, j))
    )
    var all_sites = g.pis([i, g.variable(g.app(target, i))], g.app(test, i))
    return g.pis([test, g.variable(image)], all_sites)


def _coverage(mut g: Terms):
    var outputs = g.variable(g.pi(g.n(), g.prop()))
    var sites = g.variable(g.pi(g.n(), g.prop()))
    var b = g.variable(g.pi(g.n(), g.nat()))
    var p = g.variable(g.pi(g.n(), g.nat()))
    var j = g.n()
    var pb = g.lam(j, g.app(p, g.app(b, j)))
    var valid = g.pis(
        [j, g.variable(g.app(outputs, j))], g.app(sites, g.app(b, j))
    )
    var casts = _covers(g, outputs, b, sites)
    var stores = _covers(g, sites, p, sites)
    var visited = _covers(g, outputs, pb, sites)
    var maps: List[Int] = [outputs, sites, b, p]
    g.roots.append(
        g.pis(maps, g.pis([g.variable(casts), g.variable(stores)], visited))
    )
    g.roots.append(
        g.pis(maps, g.pis([g.variable(valid), g.variable(visited)], stores))
    )


def _tag(mut g: Terms, source: Int, row: Int, field: Int) -> Int:
    # D(s,r,f) = 4s+r+8(1-f) on {0,1} × {0,1,2,3} × {0,1}.
    var shifted = row
    for _ in range(4):
        shifted = g.add(SUCC, shifted)
    var index = g.add(CASE, source, row, shifted)
    var score = index
    for _ in range(8):
        score = g.add(SUCC, score)
    return g.add(CASE, field, score, index)


def _distinguish(mut g: Terms):
    var numbers: List[Int] = [g.zero()]
    for i in range(15):
        numbers.append(g.add(SUCC, numbers[i]))
    var tags = List[Int]()
    for field in [1, 0]:
        for source in range(2):
            for row in range(4):
                var tag = _tag(g, numbers[source], numbers[row], numbers[field])
                g.roots.append(g.eq(tag, numbers[len(tags)]))
                tags.append(tag)
    for i in range(16):
        for j in range(i + 1, 16):
            var equal = g.variable(g.eq(tags[i], tags[j]))
            var absurd = g.variable(g.prop())
            g.roots.append(g.pis([equal, absurd], absurd))


def routing() -> Terms:
    """State the eight general lemmas used at compiler initialization."""
    var g = Terms()
    _separation(g)
    _projection(g)
    _coverage(g)
    return g^


def required() -> Terms:
    """The demonstration also checks the finite distinguishing input."""
    var g = routing()
    _distinguish(g)
    return g^

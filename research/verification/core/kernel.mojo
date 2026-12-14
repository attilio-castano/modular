"""Check a closed proof graph against an independent list of propositions.

No rules for graphs, routing, arithmetic, or MAX occur here. Normal forms
use de Bruijn indices for bound variables and distinct names for free ones.
"""

from syntax import (
    APP,
    CASE,
    EQ,
    INDUCT,
    REC,
    LAM,
    NAT,
    PI,
    PROP,
    REFL,
    SUBST,
    SUCC,
    USE,
    VAR,
    ZERO,
    Node,
    Terms,
)

comptime ACCEPTED = 0
comptime INVALID = 1
comptime MISMATCH = 2
comptime EXHAUSTED = 3

# Private tags cannot be submitted. Type has no type.
comptime _TYPE = 0
comptime _BOUND = 16
comptime _FREE = 17
comptime _ABSTRACT = 0
comptime _OPEN = 1
comptime _LIFT = 2
comptime _Key = Tuple[Int, Int, Int, Int]


@fieldwise_init
struct _Typing(TrivialRegisterPassable):
    var value: Int
    var ty: Int
    # Sort of ty. E.g. proofs have sort Prop, numerals have sort Type.
    var sort: Int


struct _Arena(Movable):
    var nodes: List[Node]
    var ids: Dict[_Key, Int]
    var fuel: Int

    def __init__(out self, fuel: Int):
        self.fuel = fuel
        self.nodes = List[Node]()
        self.ids = Dict[_Key, Int]()
        for tag in range(4):
            self.nodes.append(Node(tag, -1, -1, -1))
            self.ids[(tag, -1, -1, -1)] = tag

    def spend(mut self, depth: Int = 0) raises Int:
        if self.fuel <= 0 or depth > 256:
            raise EXHAUSTED
        self.fuel -= 1

    def put(
        mut self, tag: Int, a: Int, b: Int = -1, c: Int = -1
    ) raises Int -> Int:
        self.spend()
        var key = (tag, a, b, c)
        var i = self.ids.get(key, -1)
        if i < 0:
            i = len(self.nodes)
            self.nodes.append(Node(tag, a, b, c))
            self.ids[key] = i
        return i

    def reduce(
        mut self, tag: Int, a: Int, b: Int, c: Int, depth: Int
    ) raises Int -> Int:
        # The caller has already checked both branches and argument types.
        var head = self.nodes[a]
        if tag == APP and head.tag == LAM:
            return self.rewrite(head.b, _OPEN, b, 0, depth + 1)
        if tag == REC:
            self.spend(depth)
            if a == ZERO:
                return b
            if head.tag == SUCC:
                var prior = self.reduce(REC, head.a, b, c, depth + 1)
                var step = self.reduce(APP, c, head.a, -1, depth + 1)
                return self.reduce(APP, step, prior, -1, depth + 1)
        if tag == CASE:
            if a == ZERO:
                return b
            if head.tag == SUCC:
                return c
        return self.put(tag, a, b, c)

    def rewrite(
        mut self, i: Int, mode: Int, arg: Int, level: Int, depth: Int = 0
    ) raises Int -> Int:
        # level counts binders traversed. Opening drops one binder, so
        # indices outside it decrease. Lift the replacement under binders.
        self.spend(depth)
        var n = self.nodes[i]
        if n.tag == _FREE:
            if mode == _ABSTRACT and n.a == arg:
                return self.put(_BOUND, level)
            return i
        if n.tag == _BOUND:
            if mode == _OPEN and n.a == level:
                if level == 0:
                    return arg
                return self.rewrite(arg, _LIFT, level, 0, depth + 1)
            if mode == _OPEN and n.a > level:
                return self.put(_BOUND, n.a - 1)
            if mode == _LIFT and n.a >= level:
                return self.put(_BOUND, n.a + arg)
            return i
        if n.tag == USE or n.a < 0:
            return i
        var a = self.rewrite(n.a, mode, arg, level, depth + 1)
        var b = n.b
        var c = n.c
        if b >= 0:
            var inner = level + Int(n.tag == PI or n.tag == LAM)
            b = self.rewrite(b, mode, arg, inner, depth + 1)
        if c >= 0:
            c = self.rewrite(c, mode, arg, level, depth + 1)
        if a == n.a and b == n.b and c == n.c:
            return i
        return self.reduce(n.tag, a, b, c, depth)

    def infer(
        mut self, n: Node, i: Int, env: List[_Typing]
    ) raises Int -> _Typing:
        if n.tag == PROP or n.tag == NAT:
            return _Typing(n.tag, _TYPE, -1)
        if n.tag == ZERO:
            return _Typing(ZERO, NAT, _TYPE)
        var x = env[n.a]
        if n.tag == VAR and (x.ty == PROP or x.ty == _TYPE):
            return _Typing(self.put(_FREE, i), x.value, x.ty)
        if n.tag == SUCC and x.ty == NAT:
            return _Typing(self.put(SUCC, x.value), NAT, _TYPE)
        if n.tag == REFL and x.ty == NAT:
            return _Typing(
                self.put(REFL, x.value), self.put(EQ, x.value, x.value), PROP
            )
        if n.tag == USE and x.sort == PROP:
            return _Typing(self.put(USE, n.a), x.ty, PROP)
        if n.b < 0:
            raise INVALID
        var y = env[n.b]
        if n.tag == EQ and x.ty == NAT and y.ty == NAT:
            return _Typing(self.put(EQ, x.value, y.value), PROP, _TYPE)
        if n.tag == PI or n.tag == LAM:
            var body = self.rewrite(y.value, _ABSTRACT, n.a, 0)
            if n.tag == PI and (y.ty == PROP or y.ty == _TYPE):
                return _Typing(
                    self.put(PI, x.ty, body),
                    y.ty,
                    _TYPE if y.ty == PROP else -1,
                )
            if n.tag == LAM and y.ty != _TYPE:
                var result = self.rewrite(y.ty, _ABSTRACT, n.a, 0)
                return _Typing(
                    self.put(LAM, x.ty, body),
                    self.put(PI, x.ty, result),
                    y.sort,
                )
        if n.tag == APP:
            var f = self.nodes[x.ty]
            if f.tag == PI and f.a == y.ty:
                var ty = self.rewrite(f.b, _OPEN, y.value, 0)
                return _Typing(
                    self.reduce(APP, x.value, y.value, -1, 0), ty, x.sort
                )
        if n.c < 0:
            raise INVALID
        var z = env[n.c]
        if n.tag == REC and x.ty == NAT and y.sort == _TYPE:
            # Nondependent carrier C from the base. Check the step even
            # for zero. C is locally closed, so it needs no index shift.
            var step = self.put(PI, NAT, self.put(PI, y.ty, y.ty))
            if z.ty == step:
                return _Typing(
                    self.reduce(REC, x.value, y.value, z.value, 0), y.ty, _TYPE
                )
        if n.tag == INDUCT and x.ty == self.put(PI, NAT, PROP):
            # Given P, P(0), and forall k, P(k) -> P(S k), derive forall k, P(k).
            # No submitted variable can have the private name -1.
            if y.ty != self.reduce(APP, x.value, ZERO, -1, 0):
                raise INVALID
            var k = self.put(_FREE, -1)
            var at_k = self.reduce(APP, x.value, k, -1, 0)
            var at_next = self.reduce(APP, x.value, self.put(SUCC, k), -1, 0)
            var premise = self.put(PI, at_k, at_next)
            var expected = self.put(
                PI, NAT, self.rewrite(premise, _ABSTRACT, -1, 0)
            )
            if z.ty == expected:
                var goal = self.put(
                    PI, NAT, self.rewrite(at_k, _ABSTRACT, -1, 0)
                )
                return _Typing(
                    self.put(INDUCT, x.value, y.value, z.value), goal, PROP
                )
        if (
            n.tag == CASE
            and x.ty == NAT
            and y.ty == z.ty
            and (y.ty == NAT or y.ty == PROP)
        ):
            return _Typing(
                self.reduce(CASE, x.value, y.value, z.value, 0), y.ty, _TYPE
            )
        if n.tag == SUBST and x.ty == self.put(PI, NAT, PROP):
            var equality = self.nodes[y.ty]
            if equality.tag == EQ and z.ty == self.reduce(
                APP, x.value, equality.a, -1, 0
            ):
                var goal = self.reduce(APP, x.value, equality.b, -1, 0)
                return _Typing(
                    self.put(SUBST, x.value, y.value, z.value), goal, PROP
                )
        raise INVALID


def _arity(tag: Int) raises Int -> Int:
    if tag >= PROP and tag <= ZERO:
        return 0
    if tag == VAR or tag == SUCC or tag == REFL or tag == USE:
        return 1
    if tag >= PI and tag <= EQ:
        return 2
    if tag == CASE or tag == SUBST or tag == REC or tag == INDUCT:
        return 3
    raise INVALID


def _check(
    mut arena: _Arena, graph: Terms, goals: Bool
) raises Int -> List[Int]:
    var env = List[_Typing]()
    # Sparse sets track syntactic dependencies BEFORE reduction, including
    # dependencies through variable annotations and dead case branches.
    var free = List[List[Int]]()
    for i in range(len(graph.nodes)):
        arena.spend()
        var n = graph.nodes[i]
        var count = _arity(n.tag)
        var deps = List[Int]()
        var edges = [n.a, n.b, n.c]
        for j in range(3):
            var edge = edges[j]
            if j >= count:
                if edge != -1:
                    raise INVALID
                continue
            if edge < 0 or edge >= i:
                raise INVALID
            for v in free[edge]:
                arena.spend()
                if v not in deps:
                    deps.append(v)
        if n.tag == VAR:
            deps.append(i)
        if n.tag == USE and (goals or len(deps) != 0):
            raise INVALID
        if n.tag == PI or n.tag == LAM:
            if graph.nodes[n.a].tag != VAR:
                raise INVALID
            # Abstracting x cannot leave a free y whose type mentions x.
            var remaining = List[Int]()
            for v in deps:
                if v != n.a:
                    if n.a in free[v]:
                        raise INVALID
                    remaining.append(v)
            deps = remaining^
        env.append(arena.infer(n, i, env))
        free.append(deps^)
    var results = List[Int]()
    for root in graph.roots:
        arena.spend()
        if root < 0 or root >= len(env) or len(free[root]) != 0:
            raise INVALID
        var r = env[root]
        if goals:
            if r.ty != PROP:
                raise INVALID
            results.append(r.value)
        else:
            if r.sort != PROP:
                raise INVALID
            results.append(r.ty)
    return results^


def check(proof: Terms, expected: Terms, fuel: Int = 2_000_000) -> Int:
    """Compare all closed conclusions with independently submitted goals."""
    if len(expected.roots) == 0 or len(proof.roots) != len(expected.roots):
        return INVALID
    var arena = _Arena(fuel)
    try:
        var required = _check(arena, expected, True)
        var actual = _check(arena, proof, False)
        if actual != required:
            return MISMATCH
        return ACCEPTED
    except reason:
        return reason

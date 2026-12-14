"""Untrusted terms. A variable's identity is its position in the graph."""

comptime PROP = 1
comptime NAT = 2
comptime ZERO = 3
comptime SUCC = 4
comptime VAR = 5
comptime PI = 6
comptime LAM = 7
comptime APP = 8
comptime EQ = 9
comptime REFL = 10
comptime SUBST = 11
comptime CASE = 12
comptime USE = 13
comptime REC = 14
comptime INDUCT = 15


@fieldwise_init
struct Node(TrivialRegisterPassable):
    """A tag followed by up to three earlier node indices."""

    var tag: Int
    var a: Int
    var b: Int
    var c: Int


struct Terms(Copyable, Movable):
    """A shared syntax graph with an ordered list of theorem roots."""

    var nodes: List[Node]
    var roots: List[Int]

    def __init__(out self):
        self.nodes = List[Node]()
        self.roots = List[Int]()

    def add(mut self, tag: Int, a: Int = -1, b: Int = -1, c: Int = -1) -> Int:
        """Append a proposed node without claiming it is well formed."""
        self.nodes.append(Node(tag, a, b, c))
        return len(self.nodes) - 1

    def nat(mut self) -> Int:
        return self.add(NAT)

    def prop(mut self) -> Int:
        return self.add(PROP)

    def zero(mut self) -> Int:
        return self.add(ZERO)

    def one(mut self) -> Int:
        return self.add(SUCC, self.zero())

    def variable(mut self, domain: Int) -> Int:
        return self.add(VAR, domain)

    def n(mut self) -> Int:
        return self.variable(self.nat())

    def eq(mut self, x: Int, y: Int) -> Int:
        return self.add(EQ, x, y)

    def pi(mut self, x: Int, body: Int) -> Int:
        return self.add(PI, x, body)

    def lam(mut self, x: Int, body: Int) -> Int:
        return self.add(LAM, x, body)

    def app(mut self, f: Int, x: Int) -> Int:
        return self.add(APP, f, x)

    def pis(mut self, args: List[Int], result: Int) -> Int:
        var term = result
        for i in range(len(args)):
            term = self.pi(args[len(args) - 1 - i], term)
        return term

    def lams(mut self, args: List[Int], result: Int) -> Int:
        var term = result
        for i in range(len(args)):
            term = self.lam(args[len(args) - 1 - i], term)
        return term

    def apps(mut self, f: Int, args: List[Int]) -> Int:
        var term = f
        for x in args:
            term = self.app(term, x)
        return term

    def use(mut self, slot: Int) -> Int:
        """Refer to an earlier closed proof by its root node."""
        return self.add(USE, self.roots[slot])

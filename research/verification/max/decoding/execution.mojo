"""The flat execute region of the reviewed pre-JIT models.

Resolve temporary names by definition, including forward uses. Keep argument
numbers, result selectors and every non-name byte. This reader is only used
with a final check of the complete normalized module against a known profile.
"""

comptime _EXEC = "\n  } execute ("
comptime _CALL = " = mogg.compiled.call @"


def _after(text: String, key: StaticString, at: Int = 0) raises -> Int:
    if text.startswith(key, at):
        return at + key.byte_length()
    var offset = text.find(key, at)
    if offset:
        var i = Int(offset.value())
        if (
            at <= i
            and i + key.byte_length() <= text.byte_length()
            and text.startswith(key, i)
        ):
            return i + key.byte_length()
    raise Error(String("missing execution edge ", key, " at ", at))


def _end(text: String, at: Int) raises -> Int:
    """A local name is decimal or an ASCII identifier. No quoted names."""
    var data = text.as_bytes()
    var j = at
    while j < len(data):
        var c = Int(data[j])
        if not (48 <= c <= 57 or 65 <= c <= 90 or 97 <= c <= 122 or c == 95):
            break
        j += 1
    if j == at or j - at > 64:
        raise Error("bad SSA name")
    if 48 <= Int(data[at]) <= 57:
        if j - at > 6 or (j > at + 1 and data[at] == 48):
            raise Error("noncanonical SSA number")
        for i in range(at + 1, j):
            if data[i] < 48 or data[i] > 57:
                raise Error("mixed SSA number")
    return j


def _canonical(body: String) raises -> String:
    # Number all locals before resolving uses. The argument ABI remains
    # fixed. A local cannot shadow a parameter or another local.
    var ids = Dict[String, Int]()
    for part in body.split("\n"):
        if not part.startswith("    %"):
            continue
        var line = String(part)
        var name = String(line[byte = 5 : _end(line, 5)])
        if name.startswith("arg") or name in ids or len(ids) >= 64:
            raise Error("ambiguous or excessive SSA definitions")
        ids[name] = len(ids)
    var normalized = String()
    var data = body.as_bytes()
    var start = 0
    for i in range(len(data)):
        if data[i] != 37:  # %
            continue
        var end = _end(body, i + 1)
        var name = String(body[byte = i + 1 : end])
        if name.startswith("arg"):
            continue
        if name not in ids:
            raise Error("unbound SSA use")
        normalized.write(body[byte = start : i + 1], ids[name])
        start = end
    normalized.write(body[byte=start:])
    return normalized^


@fieldwise_init
struct Call(Copyable, Movable):
    var callee: String
    var args: List[String]

    def operand(self, i: Int) raises -> String:
        if i < 0 or i >= len(self.args):
            raise Error("missing operand")
        return self.args[i].copy()


@fieldwise_init
struct Execution(Movable):
    var canonical: String
    var calls: Dict[String, Call]
    var outputs: List[String]

    def producer(self, value: String, field: Int = -1) raises -> Call:
        """Only accept an explicit result number where the consumer needs it."""
        var key = value.copy()
        if field != -1:
            var suffix = String("#", field)
            if not value.endswith(suffix):
                raise Error("wrong selected result")
            key = String(
                value[byte = : value.byte_length() - suffix.byte_length()]
            )
        if key not in self.calls:
            raise Error("expected call result")
        return self.calls[key].copy()

    def returned(self, i: Int, field: Int = -1) raises -> Call:
        if i < 0 or i >= len(self.outputs):
            raise Error("missing returned value")
        return self.producer(self.outputs[i], field)


def _args(text: String) -> List[String]:
    var values = List[String]()
    if text.byte_length():
        for value in text.split(", "):
            values.append(String(value))
    return values^


def read_execution(module: String) raises -> Execution:
    """Read one bounded region. Its signature is part of the fixed profile."""
    if module.count(_EXEC) != 1:
        raise Error("expected a single execution region")
    var begin = _after(module, "\n", _after(module, _EXEC))
    var end = _after(module, "\n  }\n", begin) - 5
    if end <= begin or end - begin > 65536:
        raise Error("unrecognized execute region")
    var body = _canonical(String(module[byte=begin:end]))
    var calls = Dict[String, Call]()
    var outputs = List[String]()
    for part in body.split("\n"):
        var line = String(part)
        if line.startswith("    mef.output "):
            var at = _after(line, "mef.output ")
            var stop = _after(line, " : ", at) - 3
            if outputs:
                raise Error("multiple returns")
            outputs = _args(String(line[byte=at:stop]))
        elif line.startswith("    %") and line.count(_CALL) == 1:
            var key = String(line[byte = 4 : _end(line, 5)])
            var at = _after(line, _CALL)
            var start = _after(line, "(", at)
            var stop = _after(line, ")", start) - 1
            calls[key] = Call(
                String(line[byte = at : start - 1]),
                _args(String(line[byte=start:stop])),
            )
    if not outputs:
        raise Error("missing execution results")
    var canonical = String(module[byte=:begin], body, module[byte=end:])
    return Execution(canonical^, calls^, outputs^)

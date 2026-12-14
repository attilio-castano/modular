"""Read the dynamic driver directly from two textual pre-JIT modules.

Temporary names are canonicalized within the execution region. Byte 31 marks
each number we interpret. Neither input may already contain this marker.
Every remaining byte, including other resources and code, is pinned.
"""

from fingerprint import sha256
from execution import read_execution, _after
from bindings import direct_gather, width_read

comptime _GAP = "\x1f"
comptime _SIZE = "dense_resource<mojo> : !M.array<"
comptime _PAYLOAD = '\n      mojo: "0x01000000'


def _hex(c: UInt8) raises -> UInt8:
    if c >= 48 and c <= 57:
        return c - 48
    if c >= 65 and c <= 70:
        return c - 55
    raise Error("expected uppercase resource hex")


def _number(text: String, at: Int, digits: Int) raises -> Int:
    var data = text.as_bytes()
    if at + digits > len(data):
        raise Error("short numeric field")
    var value = 0
    for i in range(at, at + digits):
        var c = Int(data[i]) - 48
        if c < 0 or c > 9 or (i == at and digits > 1 and c == 0):
            raise Error("noncanonical number")
        value = value * 10 + c
    return value


@fieldwise_init
struct _Cursor:
    var code: String
    var normalized: String
    var at: Int
    var args: List[Int32]
    var stores: List[Int32]

    def through(mut self, key: StaticString) raises:
        var end = _after(self.code, key, self.at)
        self.normalized.write(self.code[byte = self.at : end])
        self.at = end

    def read(mut self, literal: Bool = False) raises -> Int32:
        var bytes = self.code.as_bytes()
        var digits = 1
        if (
            self.at + 1 < len(bytes)
            and bytes[self.at + 1] >= 48
            and bytes[self.at + 1] <= 57
        ):
            digits = 2
        var k = _number(self.code, self.at, digits)
        if k > (1 if literal else 14):
            raise Error("out of domain operand")
        self.normalized.write(_GAP)
        self.at += digits
        return Int32(k + 15 if literal else k)

    def op(mut self, dest: StaticString, count: Int) raises:
        self.through(dest)
        self.through("](")
        for i in range(count):
            if i:
                self.through(", ")
            var literal = self.code.startswith(
                "SIMD[DType.int64, width](", self.at
            )
            if literal:
                self.through("SIMD[DType.int64, width](")
            else:
                self.through("var_____")
            var source = self.read(literal)
            self.args.append(source)

    def store(mut self) raises:
        self.through("managed_tensor_slice.simd_store_into_tensor_pointer[")
        self.through("]](var_____")
        var source = self.read()
        self.stores.append(source)

    def parse(mut self) raises:
        self.through("def __static_reshape_851643ee6a922418(")
        self.store()
        self.op("var var_____4 = builtin_kernels.elementwise.Or.", 2)
        self.op("var var_____6 = builtin_kernels.elementwise.Select.", 3)
        self.store()
        self.op("var var_____8 = builtin_kernels.elementwise.Add.", 2)
        self.op("var var_____9 = builtin_kernels.elementwise.Cast.", 1)
        self.op("var var_____10 = builtin_kernels.elementwise.Select.", 3)
        self.op("var var_____11 = builtin_kernels.elementwise.Select.", 3)
        self.store()
        self.op("var var_____12 = builtin_kernels.elementwise.Select.", 3)
        self.store()
        self.op("var var_____14 = builtin_kernels.elementwise.Add.", 2)
        self.store()
        self.normalized.write(self.code[byte = self.at :])

    def parse_direct(mut self) raises:
        # With no conditional on the gather, the compiler emits separate
        # functions for the later commit, the accepted count and prefill.
        # Read their definitions in textual order, independent of dispatch.
        self.through("def __static_reshape_dd34d1869bc2486b(")
        self.op("var var_____6 = builtin_kernels.elementwise.Add.", 2)
        self.op("var var_____7 = builtin_kernels.elementwise.Cast.", 1)
        self.op("var var_____8 = builtin_kernels.elementwise.Select.", 3)
        self.op("var var_____9 = builtin_kernels.elementwise.Select.", 3)
        self.store()
        self.op("var var_____11 = builtin_kernels.elementwise.Add.", 2)
        self.store()
        self.through("def __static_reshape_a9e5fc4153a7e99a(")
        self.op("var var_____4 = builtin_kernels.elementwise.Or.", 2)
        self.op("var var_____6 = builtin_kernels.elementwise.Select.", 3)
        self.store()
        self.through("def __static_broadcast_to(")
        self.store()
        self.normalized.write(self.code[byte = self.at :])

    def direct_operands(self) raises -> List[Int32]:
        # The third store supplies both the gather and the commit. The
        # fourth store supplies prefill to both functions. Keep these two
        # intermediate bindings fixed. Reindex the commit registers.
        if self.stores[2] != 6 or self.stores[3] != 0:
            raise Error("changed intermediate result")
        var rename: List[Int32] = [
            0,
            7,
            -1,
            -1,
            3,
            6,
            8,
            9,
            10,
            11,
            13,
            14,
            -1,
            -1,
            -1,
            15,
            16,
        ]
        var result = List[Int32]()
        for i in range(11, 16):
            result.append(self.args[i])
        for i in range(9):
            result.append(rename[Int(self.args[i])])
        # r12 is dead. The gather reads r6 in the pinned caller.
        result.extend([0, 15, 6])
        for i in range(9, 11):
            result.append(rename[Int(self.args[i])])
        result.extend(
            [0, 6, rename[Int(self.stores[0])], 6, rename[Int(self.stores[1])]]
        )
        return result^


def _profile(scan: Bool, direct: Bool) -> List[UInt32]:
    if direct and not scan:
        return [
            0x1845A5E4,
            0xF30564D0,
            0x5065BF27,
            0xFC697CC0,
            0x3682EEF7,
            0x6B290AB0,
            0x8BF712B0,
            0xDA2B2C62,
        ]
    if direct:
        return [
            0x4C89AA3F,
            0xD3E02BD8,
            0x5E58CB04,
            0x608C8668,
            0x550AD4B3,
            0x38FEAF16,
            0xDE72E328,
            0x99346D8B,
        ]
    # Both templates bind the same target choices and gather. Only the
    # first has a signed range from n+1, true sentinel and index selection.
    # The second invokes first_rejected on the materialized mismatch row.
    if scan:
        return [
            0x8B5DAEF7,
            0x2E72C57B,
            0x8F1C9903,
            0xDBFA06F3,
            0xA65726D6,
            0x08FDB8A3,
            0x3FD5C02A,
            0x9B6BFB45,
        ]
    return [
        0xC9B0DEC0,
        0x84E25A80,
        0x5C85ADBF,
        0xBB8A44D4,
        0xCF67DA37,
        0xCA90D963,
        0x687229CC,
        0xE22FBF46,
    ]


def _validate(module: String) raises:
    if module.byte_length() > 4_000_000 or module.byte_length() < 1_000_000:
        raise Error("unsupported module size")
    for byte in module.as_bytes():
        if byte >= 128 or byte == 31:
            raise Error("non-ASCII module or unexpected placeholder")


def _weighted(mut code: String) raises -> Tuple[Int32, Int32]:
    """Read the two variable fields of the signed weighted reduction.

    Both payload fields have type si64. Match the store in the integer
    reduction, leaving the unrelated logits ArgMax entirely pinned.
    Restore the reviewed spelling only for comparison of the residual code.
    """
    comptime TRUE = (
        "return rebind[SIMD[DType.bool, w]](SIMD[DType.bool, w](-1))"
    )
    comptime FALSE = (
        "return rebind[SIMD[DType.bool, w]](SIMD[DType.bool, w](0))"
    )
    comptime INDEX = (
        "oc, rebind[SIMD[param____7.dtype,"
        " params.emit_tile_width]](var_____4.acc_indices.slice[params.emit_tile_width]()))"
    )
    comptime VALUE = (
        "oc, rebind[SIMD[param____7.dtype,"
        " params.emit_tile_width]](var_____4.acc_values.slice[params.emit_tile_width]()))"
    )
    var sentinel = code.count(TRUE)
    var index = code.count(INDEX)
    if sentinel + code.count(FALSE) != 1 or index + code.count(VALUE) != 1:
        raise Error("unknown weighted sentinel or stored result")
    if not sentinel:
        code = code.replace(FALSE, TRUE)
    if not index:
        code = code.replace(VALUE, INDEX)
    return (Int32(sentinel), Int32(index))


def _operands(
    raw: String, scan: Bool, mut header: List[Int32]
) raises -> List[Int32]:
    _validate(raw)
    var execution = read_execution(raw)
    var direct = direct_gather(execution)
    ref module = execution.canonical
    if module.count(_SIZE) != 1 or module.count(_PAYLOAD) != 1:
        raise Error("unsupported module framing")
    var size = _after(module, _SIZE, 0)
    var length = _number(module, size, 6)
    var begin = _after(module, _PAYLOAD, size + 6)
    var end = begin + 2 * length
    if end + 2 > module.byte_length() or not module.startswith('"\n', end):
        raise Error("inconsistent loaded resource length")
    var text = module.as_bytes()
    var payload = List[UInt8](capacity=length)
    for i in range(begin, end, 2):
        payload.append((_hex(text[i]) << 4) | _hex(text[i + 1]))
    var code = String(from_utf8=Span(payload))
    if code.count(_GAP):
        raise Error("unexpected placeholder")
    if not scan:
        var sentinel, index = _weighted(code)
        header[4] = sentinel
        header[5] = index
    var out = String(module[byte=:size], _GAP, module[byte = size + 6 : begin])
    var parser = _Cursor(code^, out^, 0, List[Int32](), List[Int32]())
    if direct:
        parser.parse_direct()
    else:
        parser.parse()
    parser.normalized.write(module[byte=end:])
    if sha256(parser.normalized) != _profile(scan, direct):
        raise Error("unreviewed block template")
    if direct:
        return parser.direct_operands()
    var args = parser.args.copy()
    args.extend(parser.stores.copy())
    return args^


def project(chain: String, scan: String) raises -> List[Int32]:
    """Derive a v6 driver projection without a sidecar or proof producer."""
    # The scan start and default come from the pinned registration.
    var words: List[Int32] = [6, 0, 0, 1, -1, -1, 0, 1, 0, 0, 0, 0, 0]
    var left = _operands(chain, False, words)
    var right = _operands(scan, True, words)
    words.extend(left^)
    words.extend(right^)
    return words^


def rollback_source(raw: String) raises -> Int:
    """Derive the tensor feeding the correction, then check the residual bytes.
    """
    import handoff

    _validate(raw)
    var execution = read_execution(raw)
    var shared_read, tensor, buffer = width_read(execution)
    ref module = execution.canonical
    if shared_read:
        var shared: List[UInt32] = [
            0xEB0F3732,
            0xE3EACBDF,
            0x0A12260A,
            0x8C1E90AD,
            0x647E77BD,
            0x6D1084BD,
            0xFD015FA5,
            0x932E4204,
        ]
        if sha256(module) != shared:
            raise Error("unknown shared-width program")
        return handoff.CURRENT
    var source = -1
    for slot in [handoff.CURRENT, handoff.GENERATED, handoff.PREVIOUS]:
        if tensor == String("%arg", slot):
            source = slot
    if source == -1:
        raise Error("unexpected draft source")
    # Mask only the tensor selector on the shape read reached above.
    # The producer and all its uses remain bound to this particular buffer.
    var key = String("@__primitive_15_async(", tensor, ", ", buffer, ")")
    if module.count(key) != 1:
        raise Error("ambiguous shape binding")
    var fixed = module.replace(
        key, String("@__primitive_15_async(%arg", _GAP, ", ", buffer, ")")
    )
    # The two ordinary lowerings differ in three location references.
    # Neither location nor fingerprint determines the chosen width.
    var a: List[UInt32] = [
        0x23C3664E,
        0x820EFF3A,
        0x2D3FF3DE,
        0x305B51C2,
        0x0F3C6E86,
        0x2A96A6E3,
        0x5D500900,
        0x045801EB,
    ]
    var b: List[UInt32] = [
        0x8EA698BA,
        0x15B8BDF1,
        0x0885E20B,
        0xF48C896E,
        0x308B6E57,
        0x0D1CF5CC,
        0xC6F9E6ED,
        0x0210CCEE,
    ]
    var digest = sha256(fixed)
    if digest != a and digest != b:
        raise Error("unknown separate-width program")
    return source

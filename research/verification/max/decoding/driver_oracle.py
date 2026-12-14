"""Bind two dynamic block-driver programs to the store obligations.

Recognize a small typed skeleton. Keep every data operand of the eight
decisions and every value stored by this function. Pin everything else,
including load addresses, field order and dependencies on the two kernels.
"""

from __future__ import annotations

import re
from hashlib import sha256

from lowering import Module
from max_source import check_range, scan_loop
from program_edits import function_body, score_fields

DIRECT = (
    "b28f1dc135165127c569892db219007a58b517027b01d531dcefc632a3796253",
    "3cd61e4a8099635337c7f13971a227f7be795452b8a3ca2ba7e73801e0a30dc3",
)

_PROGRAM = "__static_reshape_[0-9a-f]+"
_TEMPLATES = (
    "3e78e542551bf47935fad032e606b47c947e5823230be55cb4617e5438db4d8d",
    "6736200fdb468fc498208e61c3950513d3e264ea87094eb65556014836907f33",
)
_OPERAND = re.compile(
    r"\bvar_____(0|[1-9][0-9]?)\b|SIMD\[DType.int64, width\]\(([01])\)"
)
_LAYOUT = {4: 2, 6: 3, 8: 2, 9: 1, 10: 3, 11: 3, 12: 3, 14: 2}


def _operands(module: Module) -> tuple[str, list[int]]:
    """Replace only operands, preserving all instructions, types and loads."""
    body = function_body(module, _PROGRAM)
    ops: dict[int, list[int]] = {}
    stores: list[int] = []
    args: list[int] = []

    def record(m: re.Match[str]) -> str:
        if m[1] is not None:
            if int(m[1]) > 14:
                raise ValueError("unknown decision register")
            args.append(int(m[1]))
            return "var_____R"
        args.append(15 + int(m[2]))
        return "SIMD[DType.int64, width](L)"

    def rewrite(line: str) -> str:
        args.clear()
        instr = re.match(r" *var var_____(\d+) = ", line)
        if instr and int(instr[1]) in _LAYOUT:
            i = int(instr[1])
            rest = _OPERAND.sub(record, line[instr.end() :])
            if i in ops or len(args) != _LAYOUT[i]:
                raise ValueError("ambiguous operands")
            ops[i] = args.copy()
            return line[: instr.end()] + rest
        if "managed_tensor_slice.simd_store_into_tensor_pointer" in line:
            line = _OPERAND.sub(record, line)
            if len(args) != 1:
                raise ValueError("expected one store source")
            stores.extend(args)
        return line

    normalized = "\n".join(rewrite(line) for line in body.split("\n"))
    if (
        tuple(ops) != tuple(_LAYOUT)
        or len(stores) != 5
        or module.code.count(body) != 1
    ):
        raise ValueError("missing decision instructions")
    code = module.code.replace(body, normalized)
    model, count = re.subn(
        r"dense_resource<mojo> : !M.array<[0-9]+xui8>",
        "dense_resource<mojo> : !M.array<LENxui8>",
        module.model,
    )
    if count != 1:
        raise ValueError("expected one loaded program")
    signature = sha256()
    for fragment in (module.envelope, model, code):
        signature.update(sha256(fragment.encode()).digest())
    return signature.hexdigest(), [
        v for row in ops.values() for v in row
    ] + stores


def _direct(module: Module, *, scan: bool) -> list[int]:
    """Normalize the split producer, gather and commit to the same row model.

    Compare the two generated functions with their own register numbering.
    The native reader consumes these operands independently from the hex.
    """

    def registers(name: str) -> list[int]:
        found = []
        for line in function_body(module, name).splitlines():
            store = "simd_store_into_tensor_pointer" in line
            if store or (".elementwise." in line and ".Equal." not in line):
                operands = line if store else line.split(" = ", 1)[1]
                for m in _OPERAND.finditer(operands):
                    found.append(int(m[1]) if m[1] else 15 + int(m[2]))
        return found

    # Accepted count is slice 8. Both continuations consume it, reuse
    # prefill at slice 1 and read the same comparison on slots 2 and 3.
    execute = module.model.split("  } execute ")[1]
    if scan:
        refs = (
            "%9, %5#7, %5#1, %5#8, %18)",
            "(%arg5, %28, %5#8)",
            "%9, %5#8, %5#7, %28)",
            "%5#1, %5#2, %5#3, %5#8, %5#10, %5#11, %28)",
            "mef.output %34, %29, %30#1, %32, %33, %19",
        )
        bindings = (
            "__first_rejected(var___27, var___29, var___4, var___3, var___8)",
            "__static_reshape_a9e5fc4153a7e99a(var___31, var___7, var___16, var___29,",
        )
    else:
        refs = (
            "%9, %5#1, %5#8, %19)",
            "(%arg5, %29, %5#8)",
            "%9, %5#8, %5#7, %29)",
            "%5#1, %5#2, %5#3, %5#8, %5#10, %5#11, %29)",
            "mef.output %35, %30, %31#1, %33, %34, %20",
        )
        bindings = (
            "__range(var___21, var___22, var___23, var___25, var___17, var___8)",
            "var___33, var___25, var___35, var___4, var___17, var___3, var___8)",
            "__static_reshape_a9e5fc4153a7e99a(var___37, var___7, var___16, var___35,",
        )
    if any(ref not in execute for ref in refs) or any(
        module.code.count(ref) != 1 for ref in bindings
    ):
        raise ValueError("direct gather inputs changed")
    count = registers("__static_reshape_a9e5fc4153a7e99a")
    commit = registers("__static_reshape_dd34d1869bc2486b")
    if (
        count != [0, 3, 4, 15, 5, 6]
        or commit != [5, 16, 6, 4, 1, 7, 0, 1, 8, 9, 10, 9, 11]
        or registers("__static_broadcast_to") != [0]
    ):
        raise ValueError("unexpected split decision")
    # Number the reloaded accepted value as 6, prompt as 7, prior as 13.
    # The inserted conditional in slot 12 is dead. Index reads slot 6.
    return [
        *count[:-1],
        6,
        16,
        8,
        3,
        7,
        9,
        0,
        7,
        10,
        0,
        15,
        6,
        13,
        11,
        0,
        6,
        11,
        6,
        14,
    ]


def _bind(chain: Module, scan: Module, split: tuple[bool, bool]) -> None:
    """Check successful-path bodies and the reviewed result order and slots."""
    for name in (
        "__static_reshape_reduce_arg_max_[0-9a-f]+",
        "__static_reshape_reduce_arg_max_[0-9a-f]+_async",
        "__range_static_reshape_equal",
        "__slice_slice_sub",
        "__static_reshape_slice_slice_[0-9a-f]+",
        "__gather_nd",
    ):
        if function_body(chain, name) != function_body(scan, name):
            raise ValueError(f"changed block dependency {name}")
    for m, refs, output, dispatch, ranges in (
        (
            chain,
            (
                "var var___27 = var___12 + 1",
                "__range(var___41, var___37, var___38, var___43, var___27, var___8)",
                "var___51, var___43, var___53, var___13, var___27, var___12, var___8)",
                "__static_reshape_851643ee6a922418(var___22, var___16, var___7, var___53, var___40,",
            ),
            "mef.output %33, %29, %32#1, %30, %31, %28",
            "%27",
            3,
        ),
        (
            scan,
            (
                "var___23, var___25, var___15, var___16, var___14, var___8)",
                "__first_rejected(var___25, var___51, var___15, var___14, var___8)",
                "__static_reshape_851643ee6a922418(var___33, var___27, var___7, var___51, var___49,",
            ),
            "mef.output %32, %28, %31#1, %29, %30, %27",
            "%26",
            2,
        ),
    ):
        if (
            m.code.count(".Range.execute[") != ranges
            or m.code.count(".NotEqual.elementwise(") != 1
        ):
            raise ValueError("unexpected comparison or range")
        if split[int(m is scan)]:
            continue
        execute = m.model.split("  } execute ")[1]
        if any(m.code.count(r) != 1 for r in refs) or output not in execute:
            raise ValueError("missing count, decision operands or output")
        # Planner slices 8..12 hold prefill, accepted, commit, gather index,
        # position. The final call consumes index 11 along with the tokens.
        for slot in (8, 9, 10, 12):
            if f"(%arg5, {dispatch}, %5#{slot})" not in execute:
                raise ValueError("unexpected result slot")
        if f"%9, %5#11, %5#6, {dispatch})" not in execute:
            raise ValueError("unexpected gather source")


def projection(chain: Module, scan: Module) -> str:
    """The version 5 mask and count record, followed by both store programs."""
    check_range()
    scan_loop()
    split = (
        sha256(chain.raw).hexdigest() == DIRECT[0],
        sha256(scan.raw).hexdigest() == DIRECT[1],
    )
    _bind(chain, scan, split)
    programs = []
    for side, m in enumerate((chain, scan)):
        if split[side]:
            programs.append(_direct(m, scan=bool(side)))
        else:
            digest, operands = _operands(m)
            if digest != _TEMPLATES[side]:
                raise ValueError("unreviewed block program")
            programs.append(operands)
    a, b = programs
    words = (
        6,
        0,
        0,
        1,
        *score_fields(chain, "__static_reshape_slice_[0-9a-f]+"),
        0,
        1,
        0,
        0,
        0,
        0,
        0,
        *a,
        *b,
    )
    return " ".join(map(str, words)) + "\n"

"""Construct both sides of the MAX sampling decision with local graph ops."""

from __future__ import annotations

import re
from dataclasses import dataclass
from types import SimpleNamespace

import block
from max.dtype import DType
from max.graph import DeviceRef, Graph, TensorType, TensorValue, ops
from max_source import bind


@dataclass(frozen=True)
class Case:
    name: str
    rows: int | str = 4
    width: int | str = 7
    inputs: tuple[int, ...] = (0,)
    returns: tuple[int, ...] = (0,)


SINGLE = Case("single")
PAIR = Case("pair", inputs=(0, 1), returns=(0, 1, 0))
SWAP = Case("swap", inputs=(1, 0), returns=(1, 0, 1))
REDIRECT = Case("redirect", inputs=(0, 1), returns=(0, 1, 1))
SURVEY = (
    Case("empty", width=0),
    Case("unit", width=1),
    Case("batch", rows="batch_size"),
    Case("dynamic", rows="batch_size", width="num_steps"),
)


def translate(
    text: str, count: int, *, extra_reductions: int = 0, driver: bool = False
) -> str:
    """Translate only reviewed registered spellings with empty declarations."""
    suffix = "outputParamDecls = #kgen<param.decls[]>"
    result = []
    names = ["range", "reduce.arg_max", "reduce.add", "gather_nd"]
    seen = [0] * len(names)
    for line in text.splitlines():
        for i, op in enumerate(names):
            old = f'"rmo.mo.{op}"'
            attr = f" <{{{suffix}}}>" if i == 0 else f", {suffix}"
            if old in line and attr in line:
                line = line.replace(old, f'"mo.{op}"').replace(attr, "")
                seen[i] += 1
        result.append(line)
    expected = (
        [3, 2, 1, 1] if driver else [count, count + extra_reductions, 0, 0]
    )
    if (any(seen) and seen != expected) or any(
        '"rmo.mo.' in line for line in result
    ):
        raise ValueError("unreviewed graph dialect")
    return "\n".join(result) + "\n"


@dataclass(frozen=True)
class _Call:
    symbol: str
    operand: TensorValue
    result: TensorType


class _Record:
    """Stop at the handoff to ops.custom. Leave the installed registry intact."""

    def __getattr__(self, name: str) -> object:
        return getattr(ops, name)

    def squeeze(
        self, x: TensorValue | _Call, *, axis: int
    ) -> TensorValue | _Call:
        if isinstance(x, _Call):
            if axis != -1:
                raise ValueError("expected squeeze on the final dimension")
            return x
        return ops.squeeze(x, axis=axis)

    def custom(
        self,
        symbol: str,
        *,
        device: DeviceRef,
        values: list[TensorValue],
        out_types: list[TensorType],
    ) -> list[SimpleNamespace]:
        (x,) = values
        (y,) = out_types
        if (
            device != DeviceRef.GPU()
            or device != x.device
            or y.device != device
            or symbol != "sampler.first_rejected"
            or x.rank != 2
            or x.dtype != DType.bool
            or y != TensorType(DType.int64, [x.shape[0], 1], device=device)
        ):
            raise ValueError("outside the reviewed custom ABI")
        return [SimpleNamespace(tensor=_Call(symbol, x, y))]


def _custom(
    xs: list[TensorValue], calls: list[_Call], outputs: tuple[int, ...]
) -> str:
    """Print the captured request for validation by the checkout's mo-opt."""
    rows, width = map(str, xs[0].shape)
    if not all(
        s.isdecimal() or s in ("batch_size", "num_steps") for s in (rows, width)
    ):
        raise ValueError("unreviewed dimension")
    symbols = ", ".join(s for s in (rows, width) if not s.isdecimal())
    params = f"<{symbols}>" if symbols else ""
    arg = f"!mo.tensor<[{rows}, {width}], bool, gpu:0>"
    out = f"!mo.tensor<[{rows}, 1], si64, gpu:0>"
    args = ", ".join(f"%arg{i}: {arg}" for i in range(len(xs)))
    results = ", ".join([out] * len(outputs))
    sig = f"({results})" if len(outputs) > 1 else results
    lines = [f"mo.graph @rejection{params}({args}) -> {sig} {{"]
    for i, call in enumerate(calls):
        (j,) = (j for j, x in enumerate(xs) if x is call.operand)
        lines.append(
            f'  %{i} = mo.custom [symbol = "{call.symbol}", device = #M.device_ref<"gpu", 0>]'
            f"(%arg{j}) : ({arg}) -> {out}"
        )
    refs = ", ".join(f"%{j}" for j in outputs)
    lines.extend([f"  mo.output {refs} : {results}", "}", ""])
    return "\n".join(lines)


def build(case: Case, *, fold: bool, cpu: bool = False) -> tuple[str, str]:
    """Return the selected path and its MLIR. No model load or device needed."""
    device = DeviceRef.CPU() if cpu else DeviceRef.GPU()
    module = bind(_Record())
    ty = TensorType(DType.bool, [case.rows, case.width], device=device)
    with Graph("rejection", input_types=[ty] * len(case.inputs)) as graph:
        xs = [v.tensor for v in graph.inputs]
        results = [
            module._find_first_rejected(
                xs[i], device, rows=case.rows, fold_index_glue=fold
            )
            for i in case.inputs
        ]
        if all(isinstance(v, _Call) for v in results):
            custom = _custom(xs, results, case.returns)
            graph.output(*xs)  # close the recording context, never lowered
            return "scan", custom
        graph.output(*(results[i] for i in case.returns))
    raw = graph.module.mlir_module.asm(print_generic_op_form=True)
    return "chain", translate(raw, len(case.inputs))


def check_dispatch() -> None:
    """Exercise the real opt-in, device, threshold and symbolic-size guards."""
    for case, fold, cpu, want in (
        (SINGLE, False, False, "chain"),
        (SINGLE, True, True, "chain"),
        (SINGLE, True, False, "scan"),
        (Case("limit", width=1024), True, False, "scan"),
        (Case("over", width=1025), True, False, "chain"),
        (Case("unknown", "batch_size", 4097), True, False, "scan"),
    ):
        got, _ = build(case, fold=fold, cpu=cpu)
        if got != want:
            raise AssertionError((case.name, got, want))


def greedy(
    rows: int | str = 4, width: int | str = 7, vocab: int = 256
) -> tuple[str, str]:
    """Reconstruct the greedy caller on each side of the custom-op handoff.

    Match the *entire* weighted fragment to the separately built graph,
    modulo its local SSA numbering. Keep target selection and all results.
    """
    device = DeviceRef.GPU()
    # Expressions are not legal at this graph signature. In the symbolic
    # case the sampler's real rebind checks num_logits = rows * (width + 1).
    logits = (
        rows * (width + 1)
        if isinstance(rows, int) and isinstance(width, int)
        else "num_logits"
    )
    types = [
        TensorType(DType.int64, [rows, width], device=device),
        TensorType(DType.float32, [logits, vocab], device=device),
    ]
    module = bind(_Record())
    for fold in (False, True):
        with Graph("rejection", input_types=types) as graph:
            drafts, logits = (v.tensor for v in graph.inputs)
            sampler = module.AcceptanceSampler(
                use_stochastic=False, fold_index_glue=fold
            )
            k, r, b = sampler(drafts, logits)
            if fold:
                if not isinstance(k, _Call):
                    raise ValueError("missing custom request")
                graph.output(k.operand, r, b)
                symbol = k.symbol
            else:
                graph.output(k, r, b)
        raw = graph.module.mlir_module.asm(print_generic_op_form=True)
        if fold:
            recorded = translate(raw, 0, extra_reductions=1)
        else:
            chain = translate(raw, 1, extra_reductions=1)
    # %9 is the comparison. The recorded branch must use it and return
    # the same recovery and bonus values as the weighted branch.
    if (
        '"mo.output"(%9, %5, %6)' not in recorded
        or '"mo.output"(%22, %5, %6)' not in chain
    ):
        raise ValueError("changed greedy result references")
    prefix = chain[chain.index("    %0 =") : chain.index("    %10 =")]
    if (
        prefix
        != recorded[
            recorded.index("    %0 =") : recorded.index('    "mo.output"')
        ]
    ):
        raise ValueError("different comparison or target values")
    _, reference = build(Case("reference", rows, width), fold=False)
    fragment = reference[
        reference.index("    %1 =") : reference.index('    "mo.output"')
    ]
    renamed = re.sub(
        r"%(\d+)", lambda m: f"%{9 + int(m[1])}", fragment
    ).replace("%arg0", "%9")
    if chain.count(renamed) != 1:
        raise ValueError("non-matching weighted fragment")
    custom = (
        '    %21 = "mo.custom"(%9) <{device = #M.device_ref<"gpu", 0>, '
        "outputParamDecls = #kgen<param.decls[]>, parameters = {}, "
        f'symbol = "{symbol}"}}> : (!mo.tensor<[{rows}, {width}], bool, gpu:0>) '
        f"-> !mo.tensor<[{rows}, 1], si64, gpu:0>\n"
    )
    return chain, chain.replace(renamed, custom)


def driver(
    rows: int | str,
    width: int | str,
    sampler: tuple[str, str],
    *,
    direct: bool = False,
) -> tuple[str, str]:
    """Follow the verdict through the five driver outputs on a single device.

    The installed registry lacks the scan. Require an exact match of the
    complete sampler prefix and leave every downstream operation intact.
    """
    gpu = DeviceRef.GPU()
    logits = (
        rows * (width + 1)
        if isinstance(rows, int) and isinstance(width, int)
        else "num_logits"
    )
    entries = rows + 1 if isinstance(rows, int) else "row_offsets_len"
    types = [
        TensorType(dtype, list(dims), device=gpu)
        for dtype, dims in (
            (DType.int64, (rows, width)),
            (DType.float32, (logits, 256)),
            (DType.uint32, (entries,)),
            (DType.uint32, (rows,)),
        )
    ]
    module = bind(ops, driver=True, amd=direct)
    with Graph("rejection", input_types=types) as graph:
        drafts, targets, offsets, prior = (v.tensor for v in graph.inputs)
        batch = block.batch_inputs(drafts, offsets, prior)
        accepted = block.accept(module, batch, targets, fold=False)
        graph.output(*block.observations(module, batch, accepted))
    raw = graph.module.mlir_module.asm(print_generic_op_form=True)
    chain = translate(raw, 1, driver=True)
    before, after = (
        s[s.index("    %0 =") : s.index('    "mo.output"')] for s in sampler
    )
    out = (
        '"mo.output"(%63, %75, %72, %76, %38)'
        if direct
        else '"mo.output"(%63, %78, %72, %79, %38)'
    )
    if chain.count(before) != 1 or out not in chain:
        raise ValueError("driver no longer contains the reviewed greedy call")
    return chain, chain.replace(before, after)

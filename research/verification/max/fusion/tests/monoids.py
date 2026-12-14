"""Isolate two pinned MAX reduction methods for a CPU comparison."""

from __future__ import annotations

from hashlib import sha256
from pathlib import Path

KERNELS = Path(__file__).resolve().parents[5] / "max/kernels/src"
SOURCE = KERNELS / "graph_compiler/builtin_kernels/monoids/__init__.mojo"
FRAGMENT = "56ddf5368a96c220ef7c4fd2af1bb4d656ba7c09bce6d927a2a0390a4c76ad7b"
REDUCE_OP = "83540846168d353a5c5924473828192233e4e2bacd1845f512429741427c2197"


def isolate() -> str:
    """Retain the accumulator code. Adapt registration and a scalar spelling."""
    source = SOURCE.read_text(encoding="utf-8")
    start = source.index("@inline(.always)\ndef _has_inf")
    end = source.index("# ===", source.index("struct ArgMin[", start))
    body = source[start:end]
    trait = (KERNELS / "algorithm/reduce_op.mojo").read_bytes()
    if sha256(body.encode()).hexdigest() != FRAGMENT:
        raise ValueError(
            "ArgMax or ArgMin changed. Review the isolation boundary."
        )
    if sha256(trait).hexdigest() != REDUCE_OP:
        raise ValueError("ReduceOp changed. Review the SIMD behavior.")
    for name in ("arg_max", "arg_min"):
        body = body.replace(
            f'@extensibility.register("mo.reduce.{name}")\n', ""
        )
    body = body.replace(
        "Scalar[Self.index_dtype].max", "max_finite[Self.index_dtype]()"
    )
    return (
        source[: source.index('"""')]
        + """\
from std.sys.info import simd_width_of
from std.utils.numerics import inf, max_finite, min_finite, neg_inf
from algorithm.reduce_op import ReduceOp

"""
        + body
    )

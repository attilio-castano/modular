"""Narrow, untrusted edits and probes of the embedded Mojo in a MAX module."""

from __future__ import annotations

import re

from lowering import Module


def replace_once(data: bytes, old: bytes, new: bytes) -> bytes:
    if data.count(old) != 1:
        raise ValueError(f"ambiguous control {old!r}")
    return data.replace(old, new)


def edit_body(module: Module, old: str, new: str) -> bytes:
    """Change the actual resource and its declared length, never a sidecar."""
    data = module.code.encode()
    altered = replace_once(data, old.encode(), new.encode())

    def declaration(n: int) -> bytes:
        return f"dense_resource<mojo> : !M.array<{n}xui8>".encode()

    def hex_bytes(code: bytes) -> bytes:
        return code.hex().upper().encode()

    raw = replace_once(
        module.raw, declaration(len(data)), declaration(len(altered))
    )
    return replace_once(raw, hex_bytes(data), hex_bytes(altered))


def wrong_position(module: Module) -> Module:
    """Replace the committed length by the prompt in just the position add."""
    prior = "DType.uint32](var_____13, var_____"
    return Module.read(edit_body(module, prior + "11)", prior + "7)"))


def function_body(m: Module, pattern: str) -> str:
    """Compare a generated function up to its diagnostic handler."""
    (body,) = re.findall(r"(?ms)^def " + pattern + r"\(.*?(?=^\S|\Z)", m.code)
    return body.split("\n    except")[0].rstrip()


def score_fields(
    chain: Module, pattern: str = "__static_broadcast_to_[0-9a-f]+"
) -> tuple[int, int]:
    weighted = function_body(chain, pattern)
    (sentinel,) = re.findall(r"\(SIMD\[DType.bool, w\]\((-1|0)\)\)", weighted)
    (field,) = re.findall(r"\.acc_(indices|values)\.slice\[", weighted)
    return int(sentinel == "-1"), int(field == "indices")

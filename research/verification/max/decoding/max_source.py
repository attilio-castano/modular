"""Read only reviewed fragments of the local MAX tree.

Python runs the graph builders. Mojo runs the scan with CPU containers.
These digests detect drift. They are not semantic proofs.
"""

from __future__ import annotations

import ast
import logging
import textwrap
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
KERNELS = ROOT / "max/kernels/src"
PACKAGE = ROOT / "max/python/max"
SPEC = PACKAGE / "pipelines/speculative"
ADAPTER = (
    PACKAGE / "pipelines/architectures/kimi_k3_modulev3/dspark/spec_adapters.py"
)
PIN = {
    "policy": "32137cf465b6bbdcefc4047603d7c4ab89eee79571afcdd4a1098931bf198b83",
    "metrics": "e368656954aa9ac1f4227a7bfdf9b18fced65c281e9538e462270d474e7a18e4",
    "realize": "0107c93836e415d4d84f4e5331b76afd9ee179c65cbd61509b1e43f67f0ee239",
    "scatter": "56084552919b28cdcd3eb4d1da97f15af31aec70df1f5f2c5094715000bb01c1",
    "scatter_registration": "66e7e63be95408067ef228f2f10402e9debd1c21a1e9008ea6eb3c3ff55ebc1d",
    "mirror": "e0e7f0db2459b1c82f3941ad35f151b499724424cbb7c42d48eecef1bd6e1457",
    "row_maps": "87f4f8e164f1a6d1f1f21df0a455af088255fd32495854850daed5841741b5f9",
    "optimistic": "cb663bfe47cd15e7d2356c26f1dd373ea0b8a0737b785e2d72187f49126b0578",
    "tree": "d2784c9b055548abb5fe31974a7d16cd91c22401ceb703f745737127799f6d5e",
    "response": "ad81fdb499a2c5155b357dbb46a59d64ac639aed634e9e94e581ceed21c74355",
    "accept": "28e9f2af405adbeaf426986152bf3ed859dc4282ad01a1bea294a34ead5a59ef",
    "sampler": "1b9d3e072163445040d1b3242427bdd93a2a4778af79f22ae4236350426ffdca",
    "budget": "63deb94e93b777df80c187027b8b386832e18c8d51527c89937ce1740a0e191d",
    "greedy": "24a8ea558d0f04768e046b7188a90172d78304bb999723c39cef988667e77fb7",
    "range": "7054be8e27a017701be7ad217ffb7bc5637a2f29c01a3b437011eca73674e558",
    "adapter": "a775908b0d2deb1e25fd5512ad25628f6065913910d8a63b11286a5ac518e06d",
    "sampling": "fedb5b94f94083f2c5e30336af17dfb7a206b8fb7bd272ec60157e00a9e97379",
    "driver": "35692471a88bfe851cdabd7836e59f6967f0889e6b5bc0865aa307f21f1e5d3b",
    "registration": "012d8850ea792746a0111f0f229f331a6a7c676c6d600fd9b7dd083d0e3cad6f",
    "scan": "04188a027ac238a48604e86635f3609e36a358cb462ebd1bc5be1811d2937d70",
}


def _checked(key: str, text: str) -> str:
    digest = sha256(text.encode()).hexdigest()
    if digest != PIN[key]:
        raise ValueError(f"review changed MAX {key} before replay ({digest})")
    return text


def _slice(path: Path, start: str, end: str) -> str:
    src = path.read_text()
    if src.count(start) != 1:
        raise ValueError(f"ambiguous {start!r} in {path}")
    i = src.index(start)
    return src[i : src.index(end, i)].rstrip() + "\n"


def check_range() -> None:
    """Confirm the production start + step * iota implementation."""
    _checked(
        "range",
        _slice(
            KERNELS / "graph_compiler/builtin_kernels/kernels/__init__.mojo",
            '@extensibility.register("mo.range")',
            '@extensibility.register_shape_function("mo.range")',
        ),
    )


def scan_loop() -> str:
    """Keep the six lines from initialization through the int64 store."""
    op = "sampler.first_rejected"
    registration = _slice(
        KERNELS / "graph_compiler/builtin_kernels/kernels/__init__.mojo",
        f'@extensibility.register("{op}")',
        '@extensibility.register("sampler.accept_pair")',
    )
    _checked("registration", registration)
    fn = _checked(
        "scan",
        _slice(
            KERNELS / "nn/sampling/spec_glue.mojo",
            "def first_rejected_index(",
            "def accept_pair(",
        ),
    )
    return textwrap.dedent(
        fn[fn.index("        var first =") : fn.index("\n\n    elementwise")]
    )


def _definitions(path: Path, *names: str, cls: str = "") -> str:
    src = path.read_text()
    body = ast.parse(src).body
    if cls:
        (parent,) = (
            d for d in body if isinstance(d, ast.ClassDef) and d.name == cls
        )
        body = parent.body
    pieces = []
    for name in names:
        (part,) = (
            d
            for d in body
            if (isinstance(d, ast.FunctionDef) and d.name == name)
            or (
                isinstance(d, ast.Assign)
                and len(d.targets) == 1
                and isinstance(d.targets[0], ast.Name)
                and d.targets[0].id == name
            )
        )
        if isinstance(part, ast.FunctionDef) and part.decorator_list:
            raise ValueError(f"unexpected decorator on {name}")
        lines = src.splitlines(keepends=True)
        pieces.append(
            textwrap.dedent("".join(lines[part.lineno - 1 : part.end_lineno]))
        )
    return "\n".join(pieces)


def sampling() -> str:
    _checked("adapter", _definitions(ADAPTER, "ADAPTER"))
    return _checked(
        "sampling",
        _definitions(
            PACKAGE / "nn/_graph_ops/sampling.py",
            "_INDEX_GLUE_MAX_ELEMENTS",
            "_static_numel",
            "_first_rejected_index_fused",
            "_find_first_rejected",
        ),
    )


def _greedy() -> str:
    return _checked(
        "greedy",
        _definitions(
            PACKAGE / "nn/_graph_ops/sampling.py",
            "_reshape_target_logits",
            "_compute_target_tokens",
            "greedy_acceptance_sampler",
        ),
    )


def _sampler() -> str:
    return _checked(
        "sampler",
        _slice(
            PACKAGE / "nn/_graph_ops/sampling.py",
            "class AcceptanceSampler:",
            "def _sampled_draft_verdict(",
        ),
    )


def _driver() -> str:
    # Keep the suffix of _accept after sampling, with those results as inputs.
    path = SPEC / "block_driver.py"
    fn = _checked("accept", _definitions(path, "_accept", cls="BlockDriver"))
    suffix = fn[fn.index("    steps_dim = (") :]
    head = "def verdict(batch, device, num_accepted, recovered, bonus):\n"
    budget = _checked(
        "budget",
        _definitions(
            SPEC / "verify_budget.py", "unverified_draft_placeholders"
        ),
    )
    return (
        budget
        + "\n"
        + fn
        + "\n"
        + _checked(
            "driver",
            "\n".join(
                (
                    _definitions(SPEC / "config.py", "MAGIC_DRAFT_TOKEN_ID"),
                    _definitions(
                        SPEC / "ragged_token_merger.py", "_shape_to_scalar"
                    ),
                    _definitions(
                        SPEC / "verify_budget.py", "rows_without_proposals"
                    ),
                    _definitions(
                        SPEC / "unified_graph_ops.py", "broadcast_per_device"
                    ),
                    _definitions(
                        path,
                        "_commit_lengths_per_device",
                        "_block_caches",
                        cls="BlockDriver",
                    ),
                    head + suffix,
                )
            ),
        )
    )


def review(*, greedy: bool, driver: bool) -> None:
    """Recheck the caller fragments without importing MAX or executing Python."""
    sampling()
    if greedy:
        _greedy()
        _sampler()
    if driver:
        _driver()
        response()


def bind(
    ops: object, *, driver: bool = False, amd: bool = False
) -> SimpleNamespace:
    """Supply the installed graph ops and simple value containers."""
    from dataclasses import replace

    from max.dtype import DType
    from max.graph import DeviceRef, Dim, StaticDim, TensorType

    scope = dict(
        ops=ops,
        logger=logging.getLogger(__name__),
        DeviceRef=DeviceRef,
        Dim=Dim,
        StaticDim=StaticDim,
        TensorType=TensorType,
        DType=DType,
        Accepted=SimpleNamespace,
        BlockCaches=SimpleNamespace,
        replace=replace,
        _is_amd_gpu=lambda: amd,
    )
    source = "\n".join(
        (sampling(), _greedy(), _sampler(), _driver() if driver else "")
    )
    exec(compile(source, "<reviewed MAX fragments>", "exec"), scope)
    return SimpleNamespace(
        **{k: v for k, v in scope.items() if k != "__builtins__"}
    )


def response() -> str:
    """Keep the checkout's per-token termination and response construction."""
    lib = PACKAGE / "pipelines/lib"
    utils = lib / "pipeline_variants/utils.py"
    return _checked(
        "response",
        "\n".join(
            (
                _definitions(lib / "utils.py", "upper_bounded_default"),
                _definitions(utils, "build_response"),
                _slice(
                    utils,
                    "@traced\ndef update_spec_decode_context_and_prepare_responses(",
                    "def get_rope_theta(",
                ),
            )
        ),
    )


def cpu_fixture(dest: Path, *, remove_break: bool = False) -> Path:
    """Stage existing production monoids and the unchanged scan in a temp dir."""
    import sys

    # The shared CPU fixture pins both the graph monoids and the ReduceOp trait.
    sys.path.insert(0, str(HERE.parent / "fusion/tests"))
    try:
        from monoids import isolate
    finally:
        sys.path.pop(0)
    (dest / "monoids.mojo").write_text(isolate())
    loop = scan_loop()
    if remove_break:
        loop = loop.replace("        break\n", "")
    client = (HERE / "tests/test_scan_source.mojo").read_text()
    marker = "    # INSERT_REVIEWED_LOOP"
    if client.count(marker) != 1:
        raise ValueError("missing scan template")
    source = dest / "cpu_source.mojo"
    source.write_text(client.replace(marker, textwrap.indent(loop, "    ")))
    return source


def check_policy() -> None:
    """Identify the configuration and width policy loaded by width_probe."""
    inputs = [
        PACKAGE / "config" / name
        for name in ("__init__.py", "config_file_model.py", "base_model.py")
    ]
    inputs.extend(
        SPEC / name
        for name in (
            "spec_width_policy.py",
            "config.py",
            "depth_schedule.py",
            "adaptive_width.py",
        )
    )
    _checked("policy", "\n".join(p.read_text() for p in inputs))


def metrics() -> str:
    """Expose the two host decisions on either side of the response update."""
    path = (
        PACKAGE / "pipelines/lib/pipeline_variants/overlap_text_generation.py"
    )
    absent = _slice(
        path,
        "            is_dummy_draft_tokens: list[bool] = [",
        "            outputs = update_spec_decode_context_and_prepare_responses(",
    )
    totals = _slice(
        path,
        "            num_draft_tokens_to_verify = draft_tokens_np.shape[1]",
        "            metrics = _SpeculativeDecodingMetrics(",
    )
    _checked("metrics", absent + totals)
    return "\n".join(
        [
            "def missing(draft_tokens_np, batch_size):",
            textwrap.indent(textwrap.dedent(absent), "    "),
            "    return is_dummy_draft_tokens",
            "def measure(draft_tokens_np, batch_size, is_dummy_draft_tokens, num_accepted_draft_tokens):",
            textwrap.indent(textwrap.dedent(totals), "    "),
            "    return num_verifications, accepted_per_position",
        ]
    )


def overlap() -> tuple[str, str, str]:
    """Source of the one-device transition and both sides of the row map."""
    here = PACKAGE / "pipelines"
    path = here / "lib/pipeline_variants/overlap_text_generation.py"
    cache = here / "kv_cache/paged_kv_cache/kv_graph_inputs.py"
    _checked(
        "scatter_registration",
        _slice(
            KERNELS
            / "graph_compiler/builtin_kernels/gather_scatter/__init__.mojo",
            '@extensibility.register("gather_scatter.scatter_nd.skip_oob_indices")',
            '@extensibility.register("mo.scatter_nd.add")',
        ),
    )
    scatter = _checked(
        "scatter",
        _definitions(
            PACKAGE / "nn/_graph_ops/__init__.py", "scatter_nd_skip_oob_indices"
        ),
    )
    graph = _checked(
        "realize",
        _slice(
            path,
            "@tree.dataclass(kw_only=True)\nclass _RealizeFutureTokenSpecDecodeInputs",
            "class RealizeFutureTokenProcessor:",
        ),
    )
    mirror = _checked(
        "mirror",
        _definitions(
            path,
            "_OOB_IDX",
            "_host_mirror_realized_drafts",
            "in_flight_draft_placeholders",
        ),
    )
    # Supply NumPy arrays in place of the GPU processor's pinned allocations.
    maps = _checked(
        "row_maps",
        _slice(
            path,
            "        # Initialize the scatter indices with an oob_idx.",
            "        if np.all(prev_to_curr_map",
        ),
    )
    lengths = _checked(
        "optimistic",
        _slice(
            cache,
            "            cache_length = ctx.tokens.processed_length + len(",
            "            # Update the maximum",
        ),
    )
    host = "\n".join(
        [
            mirror,
            "def maps(prev_batch, inputs, prev_to_curr_map, curr_to_prev_map):",
            textwrap.indent(textwrap.dedent(maps), "    "),
            "def stage(ctx, cache_lengths_np, batch_idx):",
            textwrap.indent(textwrap.dedent(lengths), "    "),
        ]
    )
    _checked("tree", (PACKAGE / "tree.py").read_text())
    return scatter, graph, host

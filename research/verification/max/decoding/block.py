"""Supply a single device and the value inputs of a MAX block decision."""

from __future__ import annotations

from dataclasses import dataclass
from types import SimpleNamespace

from max.graph import Dim, TensorValue


@dataclass
class Cache:
    cache_lengths: TensorValue


def batch_inputs(
    drafts: TensorValue,
    offsets: TensorValue,
    pre: TensorValue,
    dummy: TensorValue | None = None,
    packed: int | None = None,
    lengths: TensorValue | None = None,
) -> SimpleNamespace:
    """Expose only the batch fields used by this single-device branch."""
    return SimpleNamespace(
        device0=drafts.device,
        draft_tokens=drafts,
        no_proposals=dummy,
        verify_lengths=lengths,
        packed_drafts=None if packed is None else Dim(packed),
        num_draft_tokens=drafts.shape[1],
        input_row_offsets=offsets,
        n_devs=1,
        data_parallel_degree=1,
        signal_buffers=[],
        draft_kv_collections=[Cache(pre)],
    )


def accept(
    module: SimpleNamespace,
    batch: SimpleNamespace,
    logits: TensorValue,
    *,
    fold: bool,
) -> SimpleNamespace:
    """Use the full _accept method and AcceptanceSampler's greedy branch."""
    driver = SimpleNamespace(
        acceptance_sampler=module.AcceptanceSampler(
            use_stochastic=False, fold_index_glue=fold
        )
    )
    return module._accept(
        driver,
        batch,
        logits,
        seed=None,
        temperature=None,
        top_k=None,
        max_k=None,
        top_p=None,
        min_top_p=None,
        in_thinking_phase=None,
        token_bitmasks=None,
        draft_probs_full=None,
    )


def observations(
    module: SimpleNamespace,
    batch: SimpleNamespace,
    decision: SimpleNamespace,
) -> tuple[TensorValue, ...]:
    """Read the actual position after the block driver applies commit lengths."""
    cache = SimpleNamespace()
    cache._commit_lengths_per_device = lambda b, c: (
        module._commit_lengths_per_device(cache, b, c)
    )
    pre = batch.draft_kv_collections[0].cache_lengths
    updated = module._block_caches(cache, batch, [pre], decision.commit_lengths)
    return (
        decision.num_accepted,
        decision.next_tokens,
        decision.commit_lengths,
        updated.block[0].cache_lengths,
        decision.is_prefill,
    )

"""Run the checkout's host loop on both MAX CPU block outputs.

Use installed MAX contexts with a pending future token and a one-token EOS.
The checkout's tracing decorator becomes the identity. We exercise the
actual token buffer, its response, and the saved drafts on a continuing row.
"""

from __future__ import annotations

from collections.abc import Callable
from functools import cache
from typing import Any

import numpy as np
from max.pipelines.context import (
    EOSTracker,
    GenerationStatus,
    TextContext,
    TokenBuffer,
)
from max_source import response


@cache
def _advance() -> Callable[..., Any]:
    scope = {"GenerationStatus": GenerationStatus, "traced": lambda f: f}
    exec(
        compile(
            "from __future__ import annotations\n" + response(),
            "<checkout response>",
            "exec",
        ),
        scope,
    )
    return scope["update_spec_decode_context_and_prepare_responses"]


def check(
    proposals: np.ndarray,
    target: np.ndarray,
    counts: np.ndarray,
    tokens: np.ndarray,
) -> int:
    """Exercise every cap and first EOS position, including neither event."""
    advance = _advance()
    rows, n = proposals.shape
    prompt = np.arange(4, dtype=np.int64)
    prefix = len(prompt)
    upcoming = np.arange(rows * n, dtype=np.int64).reshape(rows, n)
    tested = 0
    for room in range(1, n + 3):
        for eos in range(n + 2):
            # The last value lies beyond all candidates. Target IDs are
            # unique within a row so an EOS at index j cannot fire earlier.
            contexts = [
                TextContext(
                    max_length=prefix + room,
                    tokens=TokenBuffer(prompt.copy()),
                    eos_tracker=EOSTracker(
                        eos_token_ids={int(t[eos])} if eos <= n else set()
                    ),
                )
                for t in target
            ]
            for ctx in contexts:
                ctx.update_with_future_token()
            outputs = advance(
                draft_tokens=proposals,
                next_draft_tokens=upcoming,
                num_accepted_draft_tokens=counts,
                next_tokens=tokens,
                context_batch=contexts,
                max_seq_len=prefix + n + 3,
            )
            for i, ctx in enumerate(contexts):
                size = min(int(counts[i]) + 1, room, eos + 1)
                status = (
                    GenerationStatus.END_OF_SEQUENCE
                    if size == eos + 1
                    else GenerationStatus.MAXIMUM_LENGTH
                    if size == room
                    else GenerationStatus.ACTIVE
                )
                expected = target[i, :size].tolist()
                saved = [] if status.is_done else upcoming[i].tolist()
                if (
                    ctx.status != status
                    or ctx.tokens.generated.tolist() != expected
                    or outputs[ctx.request_id].tokens != expected
                    or ctx.spec_decoding_state.draft_tokens_to_verify != saved
                ):
                    raise AssertionError((room, eos, i, ctx.status, expected))
                tested += 1
    return tested


def control() -> list[list[int]]:
    """Clipping the count while retaining the bonus changes the final token."""
    advance = _advance()
    drafts = np.tile(np.arange(50, 57, dtype=np.int64), (2, 1))
    contexts = [
        TextContext(
            max_length=7, tokens=TokenBuffer(np.arange(4, dtype=np.int64))
        )
        for _ in range(2)
    ]
    for ctx in contexts:
        ctx.update_with_future_token()
    outputs = advance(
        draft_tokens=drafts,
        next_draft_tokens=drafts,
        num_accepted_draft_tokens=np.array([7, 2]),
        next_tokens=np.array([57, 57]),
        context_batch=contexts,
        max_seq_len=99,
    )
    tokens = [outputs[c.request_id].tokens for c in contexts]
    if tokens != [[50, 51, 52], [50, 51, 57]]:
        raise AssertionError("changed cap control")
    return [list(map(int, t)) for t in tokens]

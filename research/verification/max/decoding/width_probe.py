"""Resolve one valid, synthetic DSpark batch-size schedule in isolation.

The installed MAX package is older than this checkout's configuration.
Use a fresh Python process for those classes, without importing the
pipelines registry or changing the MAX used by the CPU graphs.
"""

from __future__ import annotations

import importlib.util
import json
import sys

from max_source import PACKAGE, SPEC, check_policy


def schedule() -> list[tuple[int, int, int]]:
    """Return (batch size, verified width, draft width) on decode steps."""
    check_policy()
    sys.path.insert(0, str(PACKAGE.parent))
    entry = importlib.util.spec_from_file_location(
        "_width",
        SPEC / "spec_width_policy.py",
        submodule_search_locations=[str(SPEC)],
    )
    if entry is None or entry.loader is None:
        raise ImportError("width policy unavailable")
    policy = importlib.util.module_from_spec(entry)
    sys.modules[entry.name] = policy
    entry.loader.exec_module(policy)
    if sys.modules["max.config"].__file__ != str(
        PACKAGE / "config/__init__.py"
    ):
        raise ImportError("expected checkout configuration")
    config = policy.SpeculativeConfig(
        speculative_method="dspark",
        num_speculative_tokens=8,
        num_speculative_tokens_per_batch_size=[
            dict(batch_start=1, batch_end=4, num_tokens=7),
            dict(batch_start=5, batch_end=5, num_tokens=4),
            dict(batch_start=6, batch_end=7, num_tokens=1),
        ],
    )
    widths = policy.SpecWidthPolicy.from_config(
        config,
        config.num_speculative_tokens,
        max_batch_size=7,
        mixed_steps_verify=False,
    )
    return [
        (b, widths.verify_width(b, mixed_step=False), widths.draft_width(b))
        for b in (4, 5, 6)
    ]


if __name__ == "__main__":
    print(json.dumps(schedule()))

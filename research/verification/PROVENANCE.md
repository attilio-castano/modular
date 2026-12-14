# What the evidence identifies

This independent study starts at Modular revision
[`0f0d62da`](https://github.com/modular/modular/tree/0f0d62da9d2f3c75bf7e7841d7909cdb281eb62d).
The branch groups the implementation by review topic. It preserves the
proof code, compiler changes, example inputs and measured record from
the investigation. The [results](RESULTS.md) describe those earlier runs.

## What you can check from a checkout

| Question | Where to start | Limit |
| --- | --- | --- |
| Does a proposed proof establish the requested conclusion? | [One-step example](first_proof.mojo) and [kernel](core/kernel.mojo) | The calculus, kernel implementation and Mojo toolchain remain trusted. |
| Which result did fusion route to the caller? | [Typed examples](max/fusion/examples/README.md) and [reader](max/fusion/replay.mojo) | Replay starts at the recorded graph projection. The live pass also has to extract that projection. |
| Which width restores the right cache position? | [Decoding examples](max/decoding/README.md) and [tour](demo.mojo) | The portable tour uses recorded graphs and explicit width choices. The compiler run reads complete pre-JIT modules. |
| Can a shortcut remove the absent-row check? | [Store claims](tests/inspect_store.mojo) and [proofs](tests/store_proofs.mojo) | The necessary and sufficient condition covers five modeled stores. It supplies no scheduler guarantee. |

Run the [portable tour](README.md#try-the-ten-minute-tour) with an
installed Mojo toolchain. The [scope test](max/decoding/tests/test_scope.mojo)
contains its own reference digest for the ordered proof and goal terms.
No historical checkout is needed.

## How to compare a compiler run

The [reference record](measurements.json) came from Apple Silicon with
Mojo 1.1.0 and MAX 26.6.0. The [compiler path](README.md#run-with-local-max)
also needs the experimental optimizer and the corresponding kernel
packages. A new run writes its own `report.json` and `native-max.zip`.
Keep the recorded measurements intact when comparing them.

| Fields | What a match establishes |
| --- | --- |
| `kernel`, `mo_opt`, `mojoc` | The same bytes for the logical kernel source, optimizer binary and 32 compiled packages. The kernel digest covers one file. |
| `bundle.evidence`, `calibration.edits_sha256` | The same named inputs and proofs across 189 files, plus the separately hashed index of 150 edits. |
| `bundle.archive` | Byte identity of the entire ZIP, including the reading guide, article, file manifest and compression. |

The [inventory function](distribution.py#L135) checks the member hashes
and recomputes the data digests. The [comparison command](verify.py#L182)
also checks stable observations and tool identities, skipping timings
and peak memory. Its final check pins two [historical editions](RESULTS.md#interactive-article-edition).
The current HTML differs from both. A matching data digest alone cannot
establish that a proof is valid or that a compiler ran the checked program.

The [reader edition](PUBLICATION.md) instead fingerprints the projection
tour's code and example inputs separately from the downloadable ZIP.
It has its own checksum and does not change either historical record.

## Source and distribution

- The work under `research/verification/` includes the experiment's Mojo
  logic, models, proof terms, readers, tests and explanatory material.
  The [capture harness](experiments.py) uses the checkout's MAX sources.
  [Source fingerprints](max/decoding/max_source.py) detect changes to
  reviewed program fragments.
- The [compiler changes](../../GraphCompiler/tools/mo-opt/CheckedReductionFusion.cpp)
  extend the existing MAX compiler. The repository [license](../../LICENSE),
  [MAX terms](../../Licenses/MAX_LICENSE), [Apache license with LLVM
  exceptions](../../Licenses/APACHE_LICENSE) and component notices remain
  in place. This guide grants no additional rights.
- The branch includes small typed projections, requests, proofs and a
  measurement record. Generated archives, captured modules containing
  embedded code, local binaries and caches stay outside Git. The
  [packaging code](distribution.py) copies the license texts into local
  bundles. Review redistribution terms separately before sharing generated
  artifacts.

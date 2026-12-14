# What does acceptance buy us?

The checker answers a narrow question. Given these modules, this ordered
request and the interpretation below, do the selected results satisfy the
[stated propositions](THEORY.md)? A successful check can release the
exact candidate bytes. It does not run them. There is no hook in ordinary
MAX compilation or serving.

## Follow one decision in the checkout

1. The [K3 DSpark adapter](../../../../max/python/max/pipelines/architectures/kimi_k3_modulev3/dspark/spec_adapters.py#L325)
   sets `fold_index_glue=True`. The [greedy sampler](../../../../max/python/max/nn/_graph_ops/sampling.py#L758)
   compares proposals with target IDs and returns a count, recoveries and
   a bonus. We keep the [target computation](../../../../max/python/max/nn/_graph_ops/sampling.py#L514)
   common. The proof starts with arbitrary choices of those IDs.
2. [`_find_first_rejected`](../../../../max/python/max/nn/_graph_ops/sampling.py#L443)
   chooses a descending integer ArgMax or a [custom operation](../../../../max/python/max/nn/_graph_ops/sampling.py#L301).
   The [size guard](../../../../max/python/max/nn/_graph_ops/sampling.py#L291)
   needs a non-CPU rank-two mask and opt-in. A known element count must
   be at most 4,096. An unknown count passes without a runtime test.
   The [registration](../../../../max/kernels/src/graph_compiler/builtin_kernels/kernels/__init__.mojo#L4040)
   calls a [forward loop](../../../../max/kernels/src/nn/sampling/spec_glue.mojo#L29).
   Its default is the row width. The first hit terminates the loop.
   The alternative [ArgMax](../../../../max/kernels/src/graph_compiler/builtin_kernels/monoids/__init__.mojo#L976)
   carries scores and indices together.
3. [`BlockDriver._accept`](../../../../max/python/max/pipelines/speculative/block_driver.py#L1656)
   can [mask unverified positions](../../../../max/python/max/pipelines/speculative/verify_budget.py#L439)
   for the sampler. It reads the original drafts for the
   [absence test](../../../../max/python/max/pipelines/speculative/verify_budget.py#L92).
   Packed prefill and a dummy row can zero the count. The
   [gather](../../../../max/python/max/pipelines/speculative/block_driver.py#L1764)
   reads recovery or bonus. [`_block_caches`](../../../../max/python/max/pipelines/speculative/block_driver.py#L1956)
   adds the commit length to the prior position.
4. The [response loop](../../../../max/python/max/pipelines/lib/pipeline_variants/utils.py#L186)
   can stop within the committed sequence. Separately, for a request
   carried into another batch, [in-flight placeholders](../../../../max/python/max/pipelines/lib/pipeline_variants/overlap_text_generation.py#L511)
   affect the [staged cache length](../../../../max/python/max/pipelines/kv_cache/paged_kv_cache/kv_graph_inputs.py#L249).
   The [row map](../../../../max/python/max/pipelines/lib/pipeline_variants/overlap_text_generation.py#L1774)
   routes the adjustment. Distinguish the [three tensors supplied](../../../../max/python/max/pipelines/lib/pipeline_variants/overlap_text_generation.py#L1846)
   from the [width used for rollback](../../../../max/python/max/pipelines/lib/pipeline_variants/overlap_text_generation.py#L1560).
   The next trim width and the previous generated width can both differ
   from the previous verification width.

This is a one-device slice of the shared driver. The dynamic widths and
per-row budget experiments explore that interface. They do not assert
that every configuration is available in K3. For example, the
[budget guard](../../../../max/python/max/pipelines/speculative/block_driver.py#L1011)
depends on confidence outputs absent from this
[K3 proposer](../../../../max/python/max/pipelines/architectures/kimi_k3_modulev3/dspark/proposer.py#L105).

## How real compiler output enters

[`max_source.py`](max_source.py) selects and fingerprints source fragments.
These run with installed graph ops, small containers and explicit choices
for configuration and device. [`graphs.py`](graphs.py) checks dispatch
separately from the experiment that forces each branch. The installed
MAX 26.6 registry predates this custom op. The adapter records the checkout's
actual `ops.custom` request, checks its tensor signature and prints the
typed call. For greedy and driver examples it matches the existing
weighted subgraph first and preserves the surrounding uses. It translates
four reviewed `rmo.mo.` spellings and empty declarations to the checkout
dialect. The installed registry is unchanged.

[`overlap.py`](overlap.py) uses the checkout's realization graph. Its CPU
path uses the installed `mo.scatter_nd.skip_neg_indices`. GPU capture
restores the [checkout registration](../../../../max/kernels/src/graph_compiler/builtin_kernels/gather_scatter/__init__.mojo#L698),
translates the range spelling and renames the graph for the fixture.
The maps use MAX's large negative out-of-bounds marker. This comparison
does not establish agreement on arbitrary negative indices. In particular,
[the checkout wraps −1](../../../../max/kernels/src/graph_compiler/builtin_kernels/gather_scatter/__init__.mojo#L717).

[The flag experiment](row_flags.py) uses a separate CPU graph with synthetic
source flags. It supplies the resulting Boolean to the next decision in
the test. No pre-JIT driver in the package uses this new graph. The
[scatter theorem](THEORY.md#6-the-request-moves-to-another-row) permits
Boolean payloads by taking 0 and 1. It assumes the initial values and
previous flags faithfully describe actual drafting.

The [width probe](width_probe.py) instantiates the checkout's
`SpeculativeConfig` and `SpecWidthPolicy` in a separate Python process.
The installed MAX has an older configuration API. This checks one
synthetic decode schedule. It loads no checkpoint and does not run
a scheduler. [The second decision](test_driver_cpu.py) uses the actual
trimmed proposals and cache positions with new synthetic logits.
[Two host fragments](max_source.py) infer absence and compute acceptance
totals from those decisions. The experiment supplies either the inferred
or the carried flags to the same counting code. No proof covers these
counters or how an adaptive policy would use them.

[`lowering.py`](lowering.py) calls an existing `mo-opt` through the
pre-JIT pipeline. The full module retains the executable model and its
resources. The reader locates the single compiled load, checks the resource
length and alignment prefix, decodes the Mojo bytes and compares them to
the optimizer's separate source dump. An excerpt of the model alone
cannot establish what was loaded.

## The release decision

[The standalone reader](review_block.mojo) checks a claim against the caller's
request and the complete modules. Only a full handoff can release a scan.
The [common checker](../admission.mojo) constructs negations from single
positive observations. A refutation never authorizes release.

The [independent Python reader](driver_oracle.py) checks the four unmodified
driver pairs in the experiment. Its projection must agree with the Mojo
projection. The standalone reader works without Python or proof
construction code. [`native_block.mojo`](native_block.mojo) recognizes
four reviewed driver forms. It extracts the actual si64 field and
sentinel at the weighted reduction. The separate logits operator stays
fixed. In the combined form it reads 19 operands
and five store sources. In the split form it reads 16 and four, checks
the intermediate bindings and follows the reloaded count. It also [resolves local SSA names](execution.mojo) by definition in the
flat execution region. It [traces](bindings.mojo) the ordered returns,
accepted and gather buffers, position and commit chains. For the handoff
it follows the returned cache result through its increment and shape
writer. A repeated width read can become a single shared read. The
resource framing, immutable argument ABI and all bytes left after the
reviewed substitutions remain pinned by [SHA-256](fingerprint.mojo).
The reader retains the original input strings, including local
names. An unsupported binding stops emission before a kernel judgment.

**A template is a trust decision.** We reviewed the meaning of the fixed
parts, including typed input order and the meaning of the operations.
A digest only detects a change under the usual collision assumption.
A harmless printer change can also require a new review. Agreement
between the two readers is useful evidence, with shared assumptions.
Neither reader derives a semantics for arbitrary MLIR or Mojo.

## What the proof checker trusts

The [producer](construct.mojo) proposes a graph of terms. The
[proof format](../../core/evidence.mojo) has a version, node
and root counts, tagged nodes and ordered roots. The caller supplies
the request separately. The consumer rebuilds [the goals](contracts.mojo)
from its own inputs. No theorem statement in the certificate can replace
a goal. A proof can be reused when the relevant judgments agree.

The unchanged [kernel](../../core/kernel.mojo) checks both
term graphs, including child order, syntactic dependencies before
reduction, closure, types and equivalence by computation. Its
[language](../../core/syntax.mojo) has naturals, dependent
functions, equality, substitution, case analysis, recursion and induction.
The check compares all closed conclusions in order. A refutation proves
the negation of a particular proposition. A mismatch, unsupported input,
timeout or exhausted budget gives no such proof. The clients use
25,000,000 units of fuel and the kernel has a depth limit of 256.

This relies on the logic, its kernel implementation, the statement
builders, readers, execution of the checker and the independently supplied
intent. The producer can fail or propose bad evidence. It is absent from
the independent build. There is no separate consistency or compiler
correctness proof. The substantial work runs in a native Mojo process
before any proposed use of a candidate. Ordinary `comptime` constants
specialize the checker.

## Conditions for applying a receipt

* Keep the same input ordering, resource contents, caller and next-batch module.
  `--release` releases the scan only. A later replacement of the
  realization module or a different host binding needs a fresh check.
* Supply common greedy choices, nonnegative legal token IDs and the
  specified placeholder semantics. The unbudgeted driver captures take
  the full row. The budget law also covers a correctly masked input.
  The response theorem takes a first stop and positive available space.
* Ensure complete column coverage, valid score-index pairs, legal
  comparisons, correct row loads and stores and sufficient capacity.
  The [bounds](limits.mojo) are conditional. Shapes, offsets, signed
  intermediate arithmetic, narrowed indices and final unsigned lengths
  must fit. A real backend must implement those assumptions.
* For the handoff, use an active one-token decode with the stated
  optimistic position. Require the same request, correct accepted count
  and a write from exactly the intended source, with no competing source.
  The order proof permits repeated writes from that source in the model.
  It does not justify racing writes on hardware.

No proof here covers floating-point logits, sampled decoding, EOS
detection, scheduling policy, multi-device communication, buffer lifetime
safety, physical KV contents, the JIT, machine instructions or hardware.
See [the observed consequences](../../RESULTS.md) for the separate empirical checks.

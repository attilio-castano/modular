# Where the evidence begins and ends

The object of verification is a **particular pair of typed graph
projections and a caller request**. A proof about this data becomes
evidence about a compiler transformation under explicit assumptions about
extraction, primitive meaning and publication.

## Follow a value through the compiler

1. **Request.** In the [MO example](tests/map_compiler.py#L66) two ArgMax
   operations return three signed 64-bit tensors. The third output
   repeats the first. The [caller](examples/aba.request) separately
   requests input numbers 0, 1, 0 in that order. The pass accepts an
   explicit `--map-fusion-request` and otherwise defaults to 0,1,0.
   A real integration would need a trusted source of intent upstream.
   Deriving it from the graph being challenged could legitimize a mistake.

2. **Narrowing.** The real [symbolic pattern](../../../../GraphCompiler/lib/MODialect/Patterns/Algebraic.cpp#L504)
   replaces a signed 64-bit index with a signed 32-bit reduction followed
   by a widening cast. Its guards include a static axis length fitting
   signed 32 bits and consistent devices. The experiment starts with
   f32 scores. The [harness](tests/map_compiler.py) also
   substitutes si32 **after** this step to make exchanging the two fields
   type-correct. The proof here does not validate narrowing itself.

3. **Ownership.** The [MO-to-MAP lowering](../../../../GraphCompiler/lib/Conversion/MOToMAP/MOToMAP.cpp#L775)
   can emit `map.fold_owners`. For the example the score has no direct
   output (0), while the index owns the first output (1). The [compactor](tests/map_compiler.py#L54)
   retains the complete graph and two declarations, dropping unrelated
   imported declarations. This is a research fixture. Running the checker
   on a full imported package would exceed its deliberately small grammar.

4. **Fusion.** A [private pass manager](../../../../GraphCompiler/tools/mo-opt/CheckedReductionFusion.cpp#L115)
   runs the existing reduction fuser on a detached clone. The
   [fuser](../../../../GraphCompiler/lib/MAPDialect/Transforms/ReductionFuser.cpp#L166)
   discards stale ownership. For the supported case it [records](../../../../GraphCompiler/lib/MAPDialect/Transforms/ReductionFuser.cpp#L344)
   the actual forwarded field, remaining direct slot and consumer slot.
   The index goes straight to the cast. Its original store and subsequent
   load have disappeared. Their ownership annotation alone would no longer
   describe the program.

5. **Projection.** The [typed extractor](../../../../GraphCompiler/tools/mo-opt/FusionProjection.cpp#L155)
   walks MLIR operations. It checks the declarations, region shapes,
   coordinates, scalar types, result identity, output stores and actual
   load operands. It records field numbers derived from SSA separately
   from the attributes. It numbers original rows, cast sites and fused
   rows independently and follows output references in order. Source
   names, locations, provenance strings and most of the surrounding IR
   do not reach the proof. The checker cannot recover discarded facts.

6. **Checking.** [Native Mojo](fusion.mojo) receives borrowed signed
   32-bit words and separate requested source numbers through a C ABI.
   The compiler checks eight general facts once at pass initialization.
   Each pair also needs the [closed instance judgments](THEORY.md#how-a-concrete-transformation-is-checked)
   and a separate [finite walk](review.mojo). In capture mode it can
   export ordinary terms or refutations for independent checking. The
   strings in the log are never themselves permission to publish.

7. **Publication.** The [transaction](../../../../GraphCompiler/tools/mo-opt/CheckedReductionFusion.cpp#L130)
   accepts only status 1. It moves the candidate body into the original
   module. On failure it drops the clone and signals failure. It does
   not silently continue with the original. The [live test](tests/live.py)
   compares the actual module at entry, exit and the following
   canonicalization with separate ordinary fusion. A refusal must leave
   the original intact and produce no continuation or output module.

8. **Source emission.** In a separate live test, the same optimizer
   invocation that checks the pair continues through a selected sequence
   of MAX passes. It restores the available builtin declarations **after**
   the checked transaction with `--mogg-import-packages`. The compact
   fixture lacks primitives required by later passes. It outlines the
   kernels, converts MAP to MOGG, runs the MOGG pipeline, converts to MGP
   and runs the [pre-JIT pipeline](../../../../GraphCompiler/lib/GraphCompiler.cpp#L479)
   through Mojo emission. The [test](tests/emission.py) compares the
   complete printed downstream IR and generated source with ordinary
   fusion and requires exactly the previously replayed projection and
   proof bytes. It additionally checks the expected cast operands,
   dispatch arguments and output tuple. These are regression checks.

The compiler accepts a trusted local library. The normal library only
returns a status to the pass. Building it with `-D VF_CAPTURE=true` also
writes the projection and proof data to a diagnostic stream. The test
harness splits this stream into separate files and records the original
request. This is a research transport. No change to a MAX executable
format or runtime is required.

## What a positive verdict means

For this projected pair and request, the checker establishes all the
listed propositions in a small dependent calculus. At every output, for
any row and interpretation of the **same** reduction and widening, each
side reads the requested source and index. The checks also cover site
metadata and complete use. The [mathematical argument](THEORY.md) explains
why the four routing choices are forced by the request and the graphs.

A concrete refutation proves the negation of one such route equation.
The example specializes the equation at row 2 and derives a contradiction
from unequal values. It is possible for another output to satisfy the
request, or for a different caller to make the whole pair acceptable.

The [common checker](../admission.mojo) constructs the
negation from the selected positive route. The table gives the compiler's
v3 control codes. Code 3 can stop a rewrite without a proof of negation.

| Gate result | What follows |
| --- | --- |
| 1 · approved | Every required judgment checked and the finite walk agreed. |
| 2 · unsupported | The operation, shape, framing or request length is outside the supported interface. |
| 3 · refused | A signed range, observation or structural condition failed. A negative theorem needs its own checked term. |
| 4 · inconclusive | The submitted proof or checker agreement was insufficient. |
| 5 · budget | A count bound, normalization depth or work budget prevented approval. |

The general domain permits 1 to 256 inputs and 1 ≤ sites ≤ outputs ≤ 256.
These are preallocation limits. Valid instances can still exhaust the
25-million-unit instance budget or the 256-depth kernel limit. The
current grammar requires one compact `@narrow` graph, axis 1, [4,16]
inputs and [4,1] results, f32 or si32 scores, si32 indices and
si64 casts. Every original store has a corresponding count of casts
and fused sites. Graph inputs can go unused.

## What remains trusted

| Component | Assumption or limitation |
| --- | --- |
| Caller and decoder | The request expresses the intended contract. The projection belongs to the actual modules. Host-side length, range and bit encodings are correct. |
| Statement construction | [Goals](obligations.mojo) encode the intended mathematical assertions. A perfectly checked proof of the wrong theorem would still miss the error. |
| Kernel | [Typing, reduction, closure and comparison](../../core/kernel.mojo) implement a sound calculus. There is no machine proof of the kernel's consistency or of its compilation. |
| Runtime and compiler | The selected native library, Mojo compiler, runtime, memory, ABI, MLIR clone and body transfer behave as specified. The library is trusted executable code. The proof data cannot choose a library or supply the goals. |
| Primitive meaning | The ArgMax fields and cast mean the same thing before and after. Store/load at the same row preserves the value. Changing reduction order, NaN policy, tie resolution, layout or aliasing could invalidate the interpretation. |
| Downstream | The emission comparison covers these fixtures. It does not prove correctness of reimport, scheduling, code generation, JIT, caches, memory accesses, hardware or the behavior of a running inference service. |

The proof proposer need not be correct as a proof search procedure. Like
any native code loaded into the compiler process, it must still respect
process integrity. The isolated replayer excludes the proposer and
compiler entirely. It verifies terms against whatever projection and
request it receives. Equal propositions may reuse evidence. There is
no signature binding a particular invocation, executable or device.

## The numerical boundary

The primary f32 case proves a routing property under a common observer.
It does not order NaNs, establish floating-point reproducibility or
settle GPU tie semantics. The [integer calibration](calibration.mojo)
uses nonnegative natural numbers and a scalar strict scan. The
[production CPU comparison](tests/test_monoids.mojo) separately exercises
the [actual reduction methods](../../../../max/kernels/src/graph_compiler/builtin_kernels/monoids/__init__.mojo#L975)
for ArgMax and ArgMin. The [isolation script](tests/monoids.py) pins the
source and ReduceOp trait by hash, removes the registration decorators
and uses the installed compiler's spelling of a maximum finite index.
It tests the methods, without executing the emitted graph. The standalone
GPU kernel and its numerical assumptions remain outside this proof.

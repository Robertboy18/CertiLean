# CompCert Semantic Audit

These Rocq lemmas are checked against:

```text
repository: AbsInt/CompCert
tag:        v3.18
commit:     14d616046360a0b2611ebdfc2f98368af402e1f7
Rocq/Coq:   9.2.0
```

Identify a v3.18 tree by its tarball and commit, not by `ccomp -version`.
The release tag `v3.18` (tarball
`https://github.com/AbsInt/CompCert/archive/refs/tags/v3.18.tar.gz`, sha256
`564b312b3ed3162f02605f0108feb555bd28fe7a80b97ea269c546bcc60c1cf0`, commit
`14d616046360a0b2611ebdfc2f98368af402e1f7`) is the pristine 3.18 release:
its `Changelog.md` opens with "Release 3.18" and its `common/Memory.v` has the
3.18 bound checks. Its `VERSION` file still says `version=3.17`, so the built
`ccomp -version` and `clightgen -version` print "version 3.17". The check
scripts (`clightexec.sh`, `export.sh`, `binary.sh`, `audit/bridge/run.sh`)
therefore take the tree as `COMPCERT_TREE` and print its resolved path
(`CompCert tree: ...`); none reads `ccomp -version`.

## Module status

| Status | Modules |
| --- | --- |
| Checked reusable semantics | `LeanObjectTagSemantics.v`, `ClightAccessSemantics.v`, `LocalAllocationSemantics.v`, `BoxedArgumentSemantics.v`, `GlobalEnvironmentSemantics.v`, `ClightBackendSemantics.v`, `BackendCertificateSemantics.v`, `CompilerConfigurationSemantics.v`, `BackendInvocationSemantics.v`, `FrontendTranslationSemantics.v`, `MiddleendInvocationSemantics.v`, `ExternalPreludeSemantics.v`, `PostorderSemantics.v`, `BoundedIterationSemantics.v` |
| Checked fixtures | `LeanClightRepresentation.v`, `ClightCompilerPipeline.v`, `ClightCompilerComposition.v` |
| Clight runs, checked by script (not copied into the CompCert root) | `ClightExec.v`, `DeterminateTermination.v`, `LeanHeaderConstants.v` (generated), `LeanRuntimeContracts.v` (`clightexec.sh`) |
| Helper contracts, checked by the compose driver (`audit/bridge/compose/run.sh`, in `build/compose` under the logical name `Bridge`) | `LeanRuntimeHelpers.v`, `EntryHelpers.v`, `Internalize.v`, `InternalizeOn.v`, `HelperBodies.v`, `HelperAlloc.v`, `HelperArith.v`, `HelperHeader.v`, `HelperAccess.v`, `AllocCtorMatch.v`, `HelperSetters.v`, `HelperSetters1.v`, `HelperCtor.v`, `CallsAdmitted.v`, `SemK.v`, `SemKSimpl.v`, `SemKWrapOf.v`, `SemKCallChain.v` (`compose/semk-callchain.sh`) |
| The export equality of the helper bodies, checked by `helper_exports.sh` (run by the compose driver) | `HelperExports.v` |
| The allocator model and its link with an export, checked by `audit/bridge/compose/alloc-model.sh` and `alloc-link.sh` (sourced by the compose driver) | `AllocModel.v` (at the C model `audit/runtime/alloc-model/alloc_model.c`), `LinkPublic.v`, `AllocLink.v`, `AllocInject.v`, `AllocRoute.v`, `AllocAsm.v`, `AsmRename.v`, `AllocSep.v`, `AsmRenameLink.v`, `BuiltinInject.v`, `PermDefs.v`, `PermInit.v`, `PermExt.v`, `PermExtProps.v`, `PermStep.v`, `PermAsm.v`, `PermProg.v`, `PermPass.v`, `PermLink.v`, `AllocRowC.v` (after `compose/alloc-row.sh`), `AllocRowU.v` |
| Frozen earlier statements, pinned by SHA-256 and checked by `alloc-link.sh` (in `build/compose-frozen`; `AllocLinkFalse.v` proves the earlier `export_layout_sim` statement false) | `frozen/alloc_model.c`, `frozen/AllocModel.v`, `frozen/AllocLink.v`, `frozen/AllocLinkFalse.v` |
| The extracted driver and binary, run by `binary.sh` | `ProgramExtraction.v` (extraction settings, with the run's program appended), `AsmDriver.ml`, `lean_inline_exports.c`, `check_bool_results.py` |
| Scripts | `clightexec.sh` (Clight runs), `export.sh` (the exporter), `binary.sh` (the extracted driver), `ccomp_helpers.sh` (CompCert's own runtime helpers, run by the compose driver), `helper_exports.sh` and `helper_exports.py` (the export equality), `helper_exports_trust_test.sh` (test of the trust step of `helper_exports.sh`) |
| Runtime header adaptation and its target check | `lean_is_scalar_adapted.patch` (applied to the toolchain's `lean.h` by `ccomp_helpers.sh` and `helper_exports.sh`), `lean_is_scalar_compcert.c` (the out-of-line `lean_is_scalar`, compiled by the system C compiler in `audit/bridge/frontend/wrap-run.sh`), `lean_is_scalar_check.c` (run by hand: see "The modules") |

## Checking the audit

The files are compiled inside a built CompCert v3.18 tree (x86_64-linux,
Rocq 9.2.0), with CompCert's own load path. These steps check the 17 modules
that need nothing beyond CompCert.

1. Copy the checked audit files into the CompCert root.

   ```bash
   cd /path/to/LeanCodegen/audit/compcert
   cp LeanObjectTagSemantics.v ClightAccessSemantics.v \
     LocalAllocationSemantics.v BoxedArgumentSemantics.v \
     GlobalEnvironmentSemantics.v ClightBackendSemantics.v \
     BackendCertificateSemantics.v CompilerConfigurationSemantics.v \
     BackendInvocationSemantics.v FrontendTranslationSemantics.v \
     MiddleendInvocationSemantics.v LeanClightRepresentation.v \
     ExternalPreludeSemantics.v PostorderSemantics.v \
     BoundedIterationSemantics.v ClightCompilerPipeline.v \
     ClightCompilerComposition.v \
     /path/to/CompCert/
   ```

2. Compile them in dependency order. CompCert's `Makefile` does not track
   dependencies between these files, so the order matters.

   ```bash
   cd /path/to/CompCert
   for m in LeanObjectTagSemantics ClightAccessSemantics \
       LocalAllocationSemantics BoxedArgumentSemantics \
       GlobalEnvironmentSemantics ClightBackendSemantics \
       BackendCertificateSemantics CompilerConfigurationSemantics \
       BackendInvocationSemantics FrontendTranslationSemantics \
       MiddleendInvocationSemantics LeanClightRepresentation \
       ExternalPreludeSemantics PostorderSemantics BoundedIterationSemantics \
       ClightCompilerPipeline ClightCompilerComposition; do
     make "$m.vo" || break
   done
   ```

3. Check the compiled modules with `rocqchk`. Rocq 9 installs the checker as
   `rocqchk` and the compiler as `rocq compile`; the options are those of
   `coqchk` and `coqc`, which a Coq 8.20 toolchain uses instead (CompCert
   3.18's `Makefile` picks `rocq compile` by itself).

   ```bash
   INC=$(make -s print-includes)
   rocqchk -o $INC LeanObjectTagSemantics ClightAccessSemantics \
     LocalAllocationSemantics BoxedArgumentSemantics \
     GlobalEnvironmentSemantics ClightBackendSemantics \
     BackendCertificateSemantics CompilerConfigurationSemantics \
     BackendInvocationSemantics FrontendTranslationSemantics \
     MiddleendInvocationSemantics ExternalPreludeSemantics PostorderSemantics \
     BoundedIterationSemantics LeanClightRepresentation \
     ClightCompilerPipeline ClightCompilerComposition
   ```

Cost of this sequence on x86_64 with Rocq 9.2.0 and OCaml 4.14.4, one compile
at a time. Times are wall clock and memory is the maximum resident set size
reported by GNU `time`; every step passes.

| Step | Time | Memory |
| --- | ---: | ---: |
| each of the 15 reusable modules | at most 7 s | at most 0.7 GB |
| `rocqchk`, the 17 modules | 158 s | 1.5 GB |

`rocqchk` reports 90 axioms: only Rocq standard-library axioms and CompCert's
own parameters; none comes from these files. 3.18's `GenIter` takes
`constructive_definite_description` as a section hypothesis, so that axiom
does not appear.

## The modules

`LeanObjectTagSemantics.v` proves the primitive CompCert reductions used by
the tagged-scalar `lean_obj_tag` execution for every payload below `2^32`. It
also proves the four unsigned `sem_switch_arg` equations and the four LP64
comparison-and-truth laws used by generated case dispatch. The equality laws
cover both signed-`int` and signed-`long` decimal literal forms. The file
also records the heap-pointer mask reduction that prevents the unmodified
header body from obtaining a stock CompCert heap execution.

`lean_is_scalar_adapted.patch` is the opt-in header change made for that
reason: under `-DLEAN_COMPCERT` the header only declares `lean_is_scalar`,
and `lean_is_scalar_compcert.c` supplies the definition, compiled by the
system C compiler and linked with the CompCert output. The Lean model of the
declaration is `LeanCodegen.EmitC.AdaptedHeader`; the external-call relation
assumed for it, and why the target machine satisfies it, is
`IsScalarRuntimeLayer.Call`. `lean_is_scalar_check.c` runs the helper on
boxed scalars and on constructors, strings and large arrays from the pinned
toolchain's runtime; its header comment has the build commands.

`BoxedArgumentSemantics.v`, with the two files it builds on,
`ClightAccessSemantics.v` (memory accesses, casts, automatic arrays and
assignment readback) and `LocalAllocationSemantics.v` (the local blocks of
`function_entry1` and their writable storage), proves the signed-`int` and
signed-`long` LP64 pointer-addition equations selected by production
natural-literal emission. It also proves that both emitted integer shapes
convert successfully to `uint8_t`, `uint32_t`, and LP64 `uint64_t`. Those six
facts cover the natural-literal forms used for generated tags, indices,
counts, sizes, and string lengths. The file also checks successful-cast
idempotence, that every successful cast yields a memory-uniform canonical
target value, pointer canonicality, same-type pointer casts, scalar-local
readback after pointer assignment, preservation of another pointer read
across a store to a distinct block, and distinct local blocks allocated by
`function_entry1`. It also proves:

- a block valid before `function_entry1` differs from every freshly allocated
  local block;
- every singleton pointer parameter local has writable scalar storage after
  function entry;
- a pointer assignment preserves writable access to every other pointer local.

The `lean_by_value_assignment_laws_checked` package proves the two facts
consumed by every emitted scalar join-parameter assignment:

| Rocq field | Lean field |
| --- | --- |
| `by_value_casted_after_cast` | `ByValueAssignmentLaws.castedAfterCast` |
| `by_value_assignment_readback` | `ByValueAssignmentLaws.byValueReadbackAt` |

The first follows from `Cop.cast_val_is_casted` and `Cop.cast_val_casted`.
The second follows from `Mem.load_store_same` and
`SimplLocalsproof.val_casted_load_result` for every `By_value` access mode.

In 3.18, `Mem.loadv` and `Mem.storev` on `Vptr b ofs` also require
`Ptrofs.unsigned ofs + size_chunk chunk <= Ptrofs.modulus`. On x86_64 every
chunk's alignment is its size, so every valid access satisfies that bound
(`lean_valid_access_below_modulus`); `lean_loadv_of_load` and
`lean_storev_of_store` turn a successful `Mem.load`/`Mem.store` into the
`Mem.loadv`/`Mem.storev` equation, and 3.18's `Mem.loadv_load`/
`Mem.storev_store` go the other way. `ClightExec.v`'s executable `loadv_x`
and `storev_x` check the same bound (`loadv_x_eq`, `storev_x_eq`).

The automatic-array packages check the expression and memory boundaries used
by `lowerArrayInitializers`:

| Rocq field | Lean field |
| --- | --- |
| `automatic_array_rvalue` | `AutomaticArraySubscriptLaws.arrayRValue` |
| `automatic_array_signed_int_addition` | `AutomaticArraySubscriptLaws.signedIntAddition` |
| `automatic_array_by_value_assignment_laws` | inherited `ByValueAssignmentLaws` |
| `automatic_array_assignment_preserves_other` | `AutomaticArrayElementAssignmentLaws.preservesOtherElement` |

The array-element assignment package also records `Archi.ptr64 = true`, the
CompCert counterpart of the LP64 target equation of the Lean production
target package. Together with `index < 2^31`, it keeps the scaled byte
offsets unwrapped and distinct emitted subscripts non-overlapping.

These facts are the CompCert counterparts of
`FunctionEntry1PreexistingBlockDistinctFromLocals`,
`FunctionEntry1PointerLocalStoresAvailable`, and the recursive generated-store
construction used by the production Lean theorem.

The file bundles the twenty top-level semantic results in
`lean_boxed_entry_laws` and proves the constructor theorem
`lean_boxed_entry_laws_checked`. Some Lean fields are nested law structures,
so the correspondence is grouped:

| Rocq field | Lean field |
| --- | --- |
| `boxed_entry_assignment_preserves_other_dereference` | `assignmentSeparation.preservesOtherDereference` |
| `boxed_entry_cast_idempotent` | `castIdempotence.castIdempotent` |
| `boxed_entry_function_classification` | `classifyFunctionType` |
| `boxed_entry_pointer_add_int` | `pointerAddition.intLiteral` |
| `boxed_entry_pointer_add_long` | `pointerAddition.longLiteral` |
| `boxed_entry_signed_int_to_uint8_cast` | `generatedNatCasts.intToUInt8` |
| `boxed_entry_signed_long_to_uint8_cast` | `generatedNatCasts.longToUInt8` |
| `boxed_entry_signed_int_to_uint32_cast` | `generatedNatCasts.intToUInt32` |
| `boxed_entry_signed_long_to_uint32_cast` | `generatedNatCasts.longToUInt32` |
| `boxed_entry_signed_int_to_uint64_cast` | `generatedNatCasts.intToUInt64` |
| `boxed_entry_signed_long_to_uint64_cast` | `generatedNatCasts.longToUInt64` |
| `boxed_entry_by_value_assignment_laws` | `byValueAssignment` |
| `boxed_entry_pointer_same_type_cast` | `pointerMemory.pointerCasted` |
| `boxed_entry_pointer_assignment_readback` | `pointerMemory.pointerAssignmentReadback` |
| `boxed_entry_pointer_assignment_preserves_other_pointer` | `pointerMemory.pointerAssignmentPreservesOtherPointer` |
| `boxed_entry_function_entry1_memory_laws` | `entryMemory` |
| `boxed_entry_local_blocks_injective` | `entryLocalBlocksInjective` |
| `boxed_entry_preexisting_block_distinct_from_local` | `entryPreexistingBlockDistinctFromLocals` |
| `boxed_entry_singleton_pointer_local_stores_available` | `entryPointerLocalStoresAvailable` |
| `boxed_entry_pointer_assignment_preserves_store_availability` | `pointerMemory.pointerAssignmentPreservesLocalStoreAvailability` |

The Lean field `pointerAddition.target_eq` records that the checked Surface-C
target is LP64. The Rocq constructor theorem receives the corresponding
`Archi.ptr64 = true` equation, while the Lean pipeline establishes its own
target equation from the checked frontend configuration. Lean combines the
six raw cast equations with the emitter's signed-`int`, signed-`long`, and
defensive-zero literal split to derive one `GeneratedNatLiteralCastLaws`
package for all generated operation families.

The same file proves the by-value allocation and store facts used to
construct generated function entries. Its writable-storage invariant contains
both scalar locals and every representable in-bounds element of an automatic
array. `lean_function_entry1_memory_laws_checked` takes the pinned LP64
equation and corresponds to:

| Rocq field | Lean field |
| --- | --- |
| `function_entry_allocator_total` | `allocatorTotal` |
| `function_entry_allocated_stores_available` | `allocatedStoresAvailable` |
| `function_entry_assignment_preserves_stores_available` | `assignmentPreservesStoresAvailable` |

It also bundles the standard process-adapter computations in
`lean_process_entry_laws_checked`:

| Rocq field | Lean field |
| --- | --- |
| `process_entry_classification` | `classifyGeneratedMain` |
| `process_entry_signed_int_same_type_cast` | `signedIntSameTypeCast` |
| `process_entry_argv_zero_cast` | `argvZeroCast` |
| `process_entry_empty_blocks` | `wrapperBlocksEmpty` |
| `process_entry_free_empty` | `freeEmptyWrapperLocals` |

These laws classify the `int main(int, char pointer pointer)` type, reduce
the LP64 null argument to `Vlong Int64.zero`, prove every signed-32 same-type
return cast is identity, and prove that freeing the synthetic wrapper's empty
local environment leaves memory unchanged.

`GlobalEnvironmentSemantics.v` proves that a duplicate-free program-definition
list containing an internal function determines its global symbol block. At
the function's Clight type, dereferencing that block yields the canonical
zero-offset function pointer, and `Genv.find_funct` resolves that pointer to
the same internal function. `lean_program_global_environment_laws_checked`
corresponds to the Lean `ProgramGlobalEnvironmentLaws` package:

| Checked Rocq field | Lean field |
| --- | --- |
| `lean_program_internal_definition_resolution` | `internalDefinitionResolution` |
| `lean_program_function_dereference` | `functionDereference` |
| `lean_program_find_function_at_zero` | `findFunctionAtZero` |

`ClightBackendSemantics.v` proves the whole-backend theorem for CompCert's
`Compiler.transf_clight_program`. Successful compilation gives a forward
simulation from pre-`SimplLocals` `Clight.semantics1` through every
configured optimization pass to `Asm.semantics`. Starting from the four
arguments of Lean's `Clight.ProgramInput`, it runs `Ctypes.make_program` and
derives the complete-behavior refinement theorem:

- `lean_transf_clight_program_correct`;
- `lean_make_program_transf_clight_program_correct`;
- `lean_make_program_transf_clight_program_behavior`.

The proof is split in two, each for every program: `simpl_correct`
(SimplLocals, every program pair) and `back_correct` (the passes from Cshmgen
on, every compiled program); `lean_transf_clight_program_correct` is their
composition. The passes from Cshmgen on are stated at every Clight program,
with no SimplLocals preimage: `back_program` is CompCert 3.18's Clight
compiler after SimplLocals as a function, `back_of_clight` gives
`back_program p2 = OK tp` when SimplLocals gives `p2` from `p` and
`Compiler.transf_clight_program p = OK tp`, and `back_program_correct` (by
`back_program_match` and `match_back_correct`) gives CompCert's forward
simulation from `Clight.semantics2 p2` to `Asm.semantics tp`; `back_correct`
is `back_program_correct` at `back_of_clight`. `audit/bridge/compose/run.sh`
checks the seven theorems of its `cbs_names` (`simpl_correct`,
`back_of_clight`, `back_program_match`, `match_back_correct`,
`back_program_correct`, `back_correct`, `lean_transf_clight_program_correct`)
in fail mode against `audit/bridge/compose/trusted-assumptions.txt` and
`audit/bridge/frontend/compiler-statement.txt` together.

`BackendCertificateSemantics.v` converts that CompCert simulation, inside
Rocq, into the counted finite-path shape consumed by the Lean bridge. Because
CompCert existentially packages the simulation index type inside `Prop`, the
Rocq statement uses the same inductive-proposition packaging and adds no
choice principle. It proves:

- `lean_forward_simulation_of_compcert`, converting every forward simulation
  to counted target `starN` paths with the same well-founded stuttering
  disjunction;
- `lean_forward_simulation_preserves_termination`, transporting any finite
  terminating execution with the same event trace and `Int.int` result;
- `lean_transf_clight_program_certificate`, constructing that certificate
  from successful `Compiler.transf_clight_program`;
- `lean_make_program_transf_clight_program_certificate`, constructing it from
  the four `Ctypes.make_program` inputs of the Lean side.

`CompilerConfigurationSemantics.v` records, as an explicit proposition, the
ten opaque `Compopts` equations selected by the pinned x86_64-linux driver's
initial flags. CompCert's Rocq development leaves these option functions
opaque; extraction maps them to mutable `Clflags` cells. The record adds no
global assumption and makes the invocation-specific configuration evidence
visible.

`BackendInvocationSemantics.v` proves reusable whole-program composition for
the two backend stages whose extracted implementations propose candidates.
For register allocation, every internal function package names the LTL
candidate and the successful CompCert typing, sealed analysis, and
entry-validation equations. For linearization, every package names the
reachability map, proposed node order, duplicate-free node set, and successful
reachability check. Recursive traces preserve external definitions and globals
without per-program boilerplate. The theorems turn those packages into
`Allocation.transf_program` and `Linearize.transf_program` equations.

`FrontendTranslationSemantics.v` proves reusable trace composition for
`Cshmgen` and `Cminorgen`.

`MiddleendInvocationSemantics.v` proves reusable instruction-selection helper
transport and the general Selection-to-RTL invocation composition.

`LeanClightRepresentation.v` restates every constructor of the Lean-side
Clight representation and converts it to CompCert's types. Its
`LeanClight.make_program` invokes `Ctypes.make_program` on the four
translated fields, and its two backend theorems construct the counted
simulation and termination result from successful program construction and
compilation.

`ExternalPreludeSemantics.v` proves that CompCert's total and partial
whole-program transformations preserve an arbitrary prefix of external
declarations, reducing each compiler stage to its internal-main equation. It
also proves that the read-only-memory map used by value analysis is empty for
such a prefix followed by one internal function and no global variables.

`PostorderSemantics.v` evaluates the well-founded postorder iterator through
named state transitions, leaving accessibility evidence abstract. For the
generated two-node RTL main it proves the map `1 -> 1, 2 -> 2`, which turns
the first `Renumber` stage into a small explicit equality. CompCert 3.18's
`Iteration.v` defines `WfIter.iterate_rec` and `PrimIter.iter` by structural
recursion on an `Acc` argument; `wf_iter_rec_irrelevant` proves that the
iterator's result does not depend on that accessibility proof, which gives
the unrolling law.

`BoundedIterationSemantics.v` proves reusable trace laws for CompCert's
bounded primitive iterator. An explicit finite sequence ending in `inl`
determines the result of both `prim_iter` and `prim_iterate`; the unused
global analysis uses this theorem with a checked 20-step trace. Because
3.18's `PrimIter.iter` takes the accessibility proof `Acc Plt fuel` as an
argument, `prim_iter_eq_of_finishes` quantifies over every such proof
(`forall accessible : Acc Plt fuel, PrimIter.iter step fuel current
accessible = Some final`).

`ClightCompilerPipeline.v` contains a self-contained compilation fixture
produced from the Lean-to-Rocq checked-Clight representation. It constructs
the accepted Clight program with all 19 CompCert frontend helper declarations
and computes its internal `return 0` function through:

- local simplification, C#minor, Cminor, selection, and RTL generation;
- tail-call conversion, inlining, both renumberings, constant propagation,
  successful-result CSE and redundancy identities, and unused-global removal;
- the checked allocator candidate, branch tunneling, validated linearization,
  including a three-step in-kernel reachability trace, label cleanup, stack
  construction, and Mach-to-Asm generation.

The final `Asm.function` is `Pallocframe; Pxorl_r RAX; Pfreeframe; Pret`.
`ClightCompilerComposition.v` composes those stage equations into
`leancodegen_configured_clight_compile_eq`, an equation for CompCert's
`Compiler.transf_clight_program`. Its premises name the invocation facts that
Rocq cannot reduce from sealed or extracted implementations: successful CSE
and redundancy analyses, the allocator proposal and checked analysis map, the
linearizer enumeration, and the pinned non-Windows ABI equation. The
reachability result is proved by a bounded Kildall trace.
`leancodegen_backend_invocation_evidence` collects the six remaining
equations into one proposition-valued certificate, consumed by
`leancodegen_configured_clight_compile_of_invocation`. No global axiom is
added.

The pinned driver also exposes `-fno-cse -fno-redundancy`.
`lean_no_cse_redundancy_configuration` records that option environment, so
the compiler skips the two sealed optional analyses.
`leancodegen_no_cse_backend_invocation_evidence` then contains four
equations: the extracted allocator proposal, the sealed allocator analysis
result, the extracted linearizer enumeration, and the pinned non-Windows ABI
value. `leancodegen_no_cse_redundancy_compile_of_invocation` proves that
`Compiler.transf_clight_program` produces the same Asm program from that
smaller certificate.

The Lean renderer `LeanCodegen.CompCert.V318.RocqEncoding` emits a closed
Rocq term for every `Clight.ProgramInput` constructor. A fixture it renders
(not part of this repository) exercises that path: it checks a generated
term, proves that `Ctypes.make_program` accepts it, and applies the backend
certificate and termination theorems conditionally on the successful
compiler result.

These are independently compiled Rocq audits. Importing their theorems
mechanically into the Lean `ClightSemantics.Model` is an explicit bridge
obligation. The semantic reformulation is checked on both sides:
`LeanCodegen.CompCert.V318.BackendBridge` carries the corresponding indexed
simulation and counted termination theorem, while
`LeanCodegen.EmitC.BackendComposition` transports the checked
generated-program execution with the same trace and result. The open join is
theorem transport for the generated program, states, traces, and compiled
assembly value, plus evidence connecting each extracted compiler invocation
to its named option environment.

## A run in CompCert's Clight semantics and the backend theorem

The files of this section are compiled by these scripts against a built
CompCert 3.18 tree, in a work directory under `build/` of the repository:

```bash
COMPCERT_TREE=/path/to/CompCert audit/compcert/clightexec.sh
COMPCERT_TREE=/path/to/CompCert audit/compcert/export.sh <Module>
COMPCERT_TREE=/path/to/CompCert audit/compcert/binary.sh <Directory> LeanCodegenRun \
  leancodegen_run_program leancodegen_asm_terminates <Module>
```

- `ClightExec.v` is a functional interpreter for `Clight.step1`, proved sound
  once for every program: `run_program_rec_terminates` turns a run that
  reaches a final state into `program_behaves (semantics1 p) (Terminates t r)`,
  given that each external call the run recorded is a member of
  `external_call` (`CallSound`); `run_program_rec_answered` says that every
  recorded call is the oracle's own answer.
- `DeterminateTermination.v`: `clight_asm_terminates` transports a
  terminating Clight behaviour to `Asm.semantics tp` for every
  `transf_clight_program p = OK tp`, and with `Asm.semantics_determinate`
  shows that it is the only behaviour of `tp` (`terminates_unique`).
- `LeanRuntimeContracts.v` states what the runtime functions do and proves
  that the statement is consistent with CompCert (below).

### The runtime contracts

`LeanRuntimeContracts sem` (`LeanRuntimeContracts.v`) has one field per
runtime function an exported closed program calls. Each field is a positive
membership fact `sem name sg ge args m E0 v m'` for every argument list and
input memory that meet its premises; no field mentions a program or a run.
The module initializers of the imports, listed in `inits`, have their own
contract, `ModuleInitializerContracts inits sem`, a separate premise of every
theorem about a run.

**What the initializer contract assumes.** `contract_module_initializer`
states that each `initialize_M(builtin)` of `inits` has, at every call and
for every `builtin`, the behaviour with the footprint
`initializer_footprint m b m'`: `m'` is `m` with one new block `b` from
`Mem.alloc`, holding a 16-byte `IO.Result.ok (box 0)` object, and the result
is `b`. `initializer_footprint_frame` proves what that footprint changes:
`b = Mem.nextblock m`, no other block is allocated, and
`Mem.unchanged_on (fun _ _ => True) m m'`. The contract states three
assumptions, none of them checked:

- success: the result is `IO.Result.ok`, never an error result (tag 1, which
  the program would return to `main`, which prints it and returns 1; the
  extracted driver's binaries of ExitSeven, Twice, Arithmetic, Arithmetic64,
  ArithmeticUSize and ArithmeticNarrow exit with 7, 42, 250, 250, 250 and
  144);
- silence: no observable event (`E0`);
- isolation: the call changes no location of the program's memory and
  allocates no block but its result, and all its other effects are on state
  that no later step of the program reads or writes.

**The exact assumption.** The field is a membership fact, but with
`ec_determ` of the `extcall_properties` that CompCert's axiom
`external_functions_properties` gives every external function it leaves no
other behaviour: `module_initializer_behaviour` (closed under the global
context) proves that every behaviour `(t, v, m'')` of
`sem name sig_module_initializer ge (Vint builtin :: nil) m` has `t = E0`,
`v = Vptr b Ptrofs.zero` and `m'' = m'` for the `b` and `m'` of
`initializer_footprint m b m'`, and `module_initializer_external_behaviour`
(axioms `external_functions_sem` and `external_functions_properties`) states
it for `external_functions_sem`. So a premise
`ModuleInitializerContracts inits external_functions_sem` asserts of the real
initializer of each module of `inits`, at every call, from every memory `m`
and for every `builtin`: it returns, with no event; its result is the pointer
at offset 0 into the block `Mem.nextblock m`, one `Mem.alloc` of bounds
`[-8, 16)`; and the memory after the call is `m` with that block added,
holding the size word 16 at offset -8 and the object
`lean_io_result_mk_ok(lean_box(0))` at offset 0 (`io_ok_unit_stores`), with
the permissions `Mem.alloc` gives. Every other effect of the real call (its
`_G_initialized` flag, the globals of its module's constants, the runtime's
own state) is memory on the machine but is assumed to lie outside the
program's CompCert memory: that is the isolation assumption.

The real initializer does more. Lean 4.35's C backend prints it with
`emitInitFn` (`LeanCodegen/EmitC/Init.lean` reproduces the text). At its
first call it sets its `_G_initialized` flag, calls `lean_initialize` or
`lean_initialize_runtime_module`, calls the initializers of its imports,
passing `builtin` on, and returns when one gives an error, and initializes the
declarations of its module (`emitDeclInit`): it runs their `[init]`
functions, stores the constants of its module in their globals and marks them
persistent. A later call returns at once. Which `[builtin_init]` functions run
is fixed when the C file is printed, by the phase of the initializer, not by
`builtin`: `emitDeclInit`'s `isBuiltin` is `phases != .comptime`, so the
initializers of the runtime phase and of all phases call them without a test
of `builtin`, and the initializer of the compile-time phase does not.
`builtin` itself is only passed on to the import initializers.

The isolation assumption lets the contract leave these effects out, as
`contract_alloc_ctor` leaves out the allocator's own state. It is not
established. What is proved or checked about a run's program: a run under
`contract_oracle` calls no external function but the runtime functions of
`lean_runtime_names` and the initializers of `inits`
(`recorded_calls_contracted`); the contracts of the runtime functions return
scalars, `Vundef`, their argument `argv` or fresh blocks; and every global
variable of the run's program has an initializer (`variables_defined`), which
every run file checks by `vm_compute` (`leancodegen_variables_defined`,
`LeanCodegenCertify/CompCert.lean`). Neither shows that a real initializer
writes nothing the program reads: `variables_defined` is a syntactic check of
the declarations, not a reachability argument, and the C code of the other
compilation units is not modelled.

**What proving the contract needs.** `module_initializer_behaviour` is
proved; what is assumed is the field `contract_module_initializer`. Proving it
of the real initializers needs:

1. A CompCert model of their code. `initialize_M` is a C function of another
   compilation unit (the C file of module `M`, printed by `emitInitFn`), and
   it calls the runtime (`lean_initialize` or `lean_initialize_runtime_module`,
   the allocator) and the `[init]` and `[builtin_init]` functions of `M`. Each
   would have to be a Clight program linked with the run's program
   (`link_prog`, `common/Linking.v` of the CompCert tree), so that the call is
   an internal call of the linked program. The runtime and the allocator have
   no such model here.
2. A different statement. In the linked program the first call writes the
   `_G_initialized` flag and the globals of `M`'s constants, so the exact
   memory `m'' = m'` of `module_initializer_behaviour` is false. Isolation
   would become a frame statement, `Mem.unchanged_on` on the blocks of the
   run's own compilation unit, and a proof that no later step of the run's
   program reads or writes the other blocks. Such a proof would start from:
   the program declares no global variable of another unit
   (`variables_defined`), and no contract result is a pointer into them.
   Turning them into a reachability argument over the linked memory is the
   missing part.
3. Success and silence of the bodies. At the first call, every `[init]`
   function of every module that `M` imports, directly or not, is an
   arbitrary Lean `IO` action; each would need a proof that it returns
   `IO.Result.ok` with no event (the extracted driver's exit codes show it for six programs
   on one machine, not in general). A later call returns
   `lean_io_result_mk_ok(lean_box(0))` at once; the contract gives both calls
   the same footprint, which a proof would have to show of the two paths.
4. The allocator. The result block, of bounds `[-8, 16)` with the size word
   at `-8`, is the `malloc` model of `contract_alloc_ctor`; mimalloc keeps no
   such word (the allocator abstraction below). A proof against the real
   allocator needs that abstraction proved, or a statement up to a memory
   injection that hides the size word.

| Field | Function | Behaviour |
| --- | --- | --- |
| `contract_initialize`, `contract_initialize_runtime_module`, `contract_io_mark_end_initialization`, `contract_init_task_manager`, `contract_finalize_task_manager` | the five runtime set-up calls (a program whose imports use no `Lean` module calls `lean_initialize_runtime_module` instead of `lean_initialize`) | no change to program memory, result `Vundef` |
| `contract_setup_args` | `lean_setup_args(argc, argv)` | returns `argv` when `argc <= 0` (libuv's `uv_setup_args` returns `argv` then; the run passes 0) |
| `contract_box_uint32` | `lean_box_uint32(n)` | `(n << 1) \| 1` as a 64-bit value |
| `contract_uint32_binary`, `contract_uint32_unary`, `contract_uint32_compare` | the 15 `UInt32` functions of `lean.h` in `uint32_functions`: the binary `lean_uint32_add`, `_sub`, `_mul`, `_div`, `_mod`, `_land`, `_lor`, `_xor`, `_shift_left`, `_shift_right`; the unary `_complement`, `_neg`; the comparisons `_dec_eq`, `_dec_lt`, `_dec_le` (result `uint8_t`) | `Int.add`, `Int.sub`, `Int.mul`, `Int.divu`, `Int.modu`, `Int.and`, `Int.or`, `Int.xor`, `Int.shl a (Int.modu b 32)`, `Int.shru a (Int.modu b 32)`; `Int.not`, `Int.neg`; 1 or 0 by `Int.eq`, `Int.ltu`, `negb (Int.ltu b a)`. `Int.divu a 0 = 0` and `Int.modu a 0 = a` are the zero-divisor cases of `lean.h` |
| `contract_uint64_binary`, `contract_uint64_unary`, `contract_uint64_compare`, `contract_uint64_narrow` | the 16 `UInt64` functions of `lean.h` in `uint64_functions`: the 15 above with the prefix `lean_uint64_`, and `lean_uint64_to_uint32` (result `uint32_t`); the 16 `USize` functions in `usize_functions`, the same with the prefix `lean_usize_` (on x86-64 `size_t` is `uint64_t` and `sizeof(size_t) * 8` is 64) | the same operations of `Int64`, the shifts with `Int64.modu b 64`; `Int64.loword a`, the low 32 bits, for the cast `(uint32_t)a` |
| `contract_small_binary`, `contract_small_unary`, `contract_small_compare`, `contract_small_widen` | the 16 `UInt8` functions of `lean.h` in `uint8_functions`: the 15 of `uint32_functions` with the prefix `lean_uint8_`, and `lean_uint8_to_uint32` (result `uint32_t`); the 16 `UInt16` functions in `uint16_functions`, the same with the prefix `lean_uint16_`. The signature has `Xint8unsigned` or `Xint16unsigned` for the arguments and the result (`Xint8unsigned` for the comparisons, `Xint` for `_to_uint32`) | the operations of `uint32_functions` on the arguments' low 8 or 16 bits (`Int.zero_ext`, the C promotion to `int`), the shifts with `Int.modu b 8` or `Int.modu b 16`, and the result's low 8 or 16 bits (the conversion to `uint8_t` or `uint16_t`); the low bits of the argument for `_to_uint32` |
| `contract_mark_persistent` | `lean_mark_persistent(o)` | nothing, for a scalar `o` |
| `contract_io_result_is_error` | `lean_io_result_is_error(r)` | `m_tag(r) == 1`, read at offset 7 |
| `contract_alloc_ctor` | `lean_alloc_ctor(tag, num_objs, scalar_sz)` | a fresh block from `Mem.alloc` on the input memory, with the header of `ctor_spec` |
| `contract_ctor_set` | `lean_ctor_set(o, i, v)` | `Mem.storev Mptr` of `v` at `o + 8 + 8 i` |
| `contract_dec_ref` | `lean_dec_ref(o)` | frees `o` when its count is 1, it is a constructor and every field is a scalar (`unshared_scalar_ctor`) |
| `contract_module_initializer` | each name of `inits` | a fresh 16-byte `IO.Result.ok (box 0)` object |

The object layout is that of the pinned 4.35 `lean.h` in a release build,
which defines `LEAN_MIMALLOC`: `m_rc` (32 bits) at 0, then a 32-bit word with
`m_cs_sz` in bits 0-15 (the size rounded up to 8, set by
`lean_alloc_small_object`), `m_other` in bits 16-23 and `m_tag` in bits 24-31;
fields from offset 8. `lean_alloc_ctor_memory` zeroes the last word when the
rounded size exceeds the requested one (`padding_stores`).

**The constants of `lean.h`.** The contracts state no tag, limit, offset or
bit position by hand: `LeanRuntimeContracts.v` imports
`LeanHeaderConstants.v`, which `audit/fixtures/header_constants.py` generates
from the pinned `lean.h` (its header names the script and the sha256 of
`lean.h`). The script compiles a C program against `lean.h` that prints each
macro, the bit positions of `m_cs_sz`, `m_other` and `m_tag`, and `sizeof` and
`offsetof` of the object structures; it writes the same values to
`LeanCodegen/Runtime/Header/Constants.lean`, whose restatements
`LeanCodegen/Runtime/Header/ConstantsAgree.lean` proves equal to them. From
the repository root,

```bash
python3 audit/fixtures/header_constants.py --check
```

exits with status 1 when either file differs from what the script computes
from the toolchain's `lean.h` (and when the ground-object tags of the
toolchain's `EmitC.lean` differ from `lean.h`);
`audit/fixtures/check_header_models.py` runs the same check first.
`lean_max_ctor_tag` is 243 (`LeanMaxCtorTag`), so `ctor_spec` rejects
`LeanPromise`. The boundary lemmas: `ctor_spec_max_ctor_tag` accepts tag 243
with fewer than `lean_max_ctor_fields` fields and fewer than
`lean_max_ctor_scalars_size` scalar bytes; `ctor_spec_above_max_ctor_tag`
rejects every tag above 243 and `ctor_spec_promise_tag` the promise tag 244;
for `lean_dec_ref`, `unshared_scalar_ctor_max_ctor_tag` accepts an object with
count 1, no fields and tag 243, and `unshared_scalar_ctor_above_max_ctor_tag`
and `unshared_scalar_ctor_promise_tag` reject every object whose tag byte is
above 243.

**The allocator abstraction.** The contracts model the runtime allocator as
CompCert's `malloc`: an object of size `sz` is a block with bounds
`[-8, sz)` whose word at `-8` holds `sz`, so that `lean_dec_ref` frees it
with CompCert's own `extcall_free_sem`. The real mimalloc keeps the size in
its page metadata instead, so the 8 bytes before an object are part of the
model and not of the machine. This is a trusted modelling choice: nothing
here proves that the generated code never accesses them.

**The model.** `lean_runtime_model inits` interprets every name and
signature: each runtime function above at its declared signature, each name
of `inits` as an initializer, and the empty relation elsewhere. It is built
from four combinators proved once: `readonly_sem` (no memory change),
`alloc_init_sem` (`Mem.alloc` followed by stores of numeric values),
`map_args_sem` (an argument transformation in front of CompCert's
`volatile_store_sem Mptr`) and `guard_sem` (a memory condition stable under
injections and extensions in front of `extcall_free_sem`).

- `lean_runtime_model_properties`: `forall inits name sg,
  extcall_properties (lean_runtime_model inits name sg) sg`.
- `lean_runtime_model_contracts`: `forall inits,
  LeanRuntimeContracts (lean_runtime_model inits)`.
- `lean_runtime_model_initializers`: `initializers_disjoint inits =
  true -> ModuleInitializerContracts inits (lean_runtime_model inits)`.
- `lean_runtime_contracts_satisfiable`: `initializers_disjoint inits
  = true -> exists sem, (forall name sg, extcall_properties (sem name sg) sg)
  /\ LeanRuntimeContracts sem /\ ModuleInitializerContracts inits sem`. So
  the premises `LeanRuntimeContracts external_functions_sem` and
  `ModuleInitializerContracts inits external_functions_sem` are consistent
  with CompCert's axiom `external_functions_properties`.

**The oracle.** `contract_oracle ge inits` answers each runtime call by its
contract, computing the allocation with `Mem.alloc` on the memory of the call.
`contract_oracle_answered_in` proves every answer a member of every
interpretation that satisfies the contracts; `recorded_calls_in`,
`recorded_calls_sound` and `recorded_calls_in_model` lift this to the
`Forall` over the calls a run records, for `external_functions_sem` and for
the model. `contract_oracle_answered_contracted` and
`recorded_calls_contracted` prove that every answered call, and so every call
a run records, is a call of a function of `lean_runtime_names` or of `inits`
(`CallContracted`). `run_contracts_terminates`: `LeanRuntimeContracts
external_functions_sem -> ModuleInitializerContracts inits
external_functions_sem ->` (the run with `contract_oracle` ends with `t` and
`r`) `-> program_behaves (semantics1 p) (Terminates t r)`, for every program
`p`.

**Which contracts are external calls.** CompCert gives a function that a
translation unit declares but does not define the semantics
`external_functions_sem` (an `EF_external` call), so its contract can only be
a premise. A `static inline` function of `lean.h` is defined in the unit:
ccomp compiles its body, and its contract is a claim about compiled code that
a proof of that body can discharge (`HelperBodies.v`, below). Of the 23
fields of `LeanRuntimeContracts`, 7 are external calls and 16 are inline
functions of `lean.h`; the comment of each field ends with its class. "Entry
run" marks the fields that the 25 calls of the ExitSeven run exercise
(`entry_recorded_calls`, `audit/bridge/entry/EntryRun.v`); `entry_end_to_end`
(`audit/bridge/compose/EntryCompose.v`) and `run_contracts_asm_terminates`
take the whole record as a premise, as does `run_contracts_terminates`. The
short-path theorems take no contract: `box_squash` and
`lean_asm_behaves_unique_of_calls` (`audit/bridge/compose/ShortPath.v`) state
each external call step as a premise (`step1_lean_matched` for every allowed
`External`), and `entry_runs_behaves` discharges it at `no_runtime`
(`audit/bridge/rocq/External.v`, by `step1_lean_matched_no_runtime`) for
every external check `R` with `bridge_check` at the entry program
(`entry_runs_instance` gives it from `entry_check` by `entry_bridge_check`,
`audit/bridge/rocq/EntryCheck.v`): every checked program whose run calls no
runtime function, as `flip_loop_entry_runs_asm_behaves_unique`
(`audit/bridge/compose/ToneEntry.v`) at the check that admits every external
function. The whole-program check `bridge_check` is sound by
`bridge_check_sound` (`audit/bridge/rocq/BridgeCheck.v`).

| Field | Function | Class | External calls of the inline body | Entry run |
| --- | --- | --- | --- | --- |
| `contract_initialize` | `lean_initialize` | external; not in `lean.h`, the emitted C declares it | - | yes |
| `contract_initialize_runtime_module` | `lean_initialize_runtime_module` | external; declared by the emitted C | - | no |
| `contract_io_mark_end_initialization` | `lean_io_mark_end_initialization` | external | - | yes |
| `contract_init_task_manager` | `lean_init_task_manager` | external | - | yes |
| `contract_finalize_task_manager` | `lean_finalize_task_manager` | external | - | yes |
| `contract_setup_args` | `lean_setup_args` | external; declared by the emitted C | - | yes |
| `contract_mark_persistent` | `lean_mark_persistent` | external | - | yes |
| `contract_box_uint32` | `lean_box_uint32` | inline | none | yes |
| `contract_uint32_binary` | `lean_uint32_add` ... `_shift_right` | inline | none | no |
| `contract_uint32_unary` | `lean_uint32_complement`, `_neg` | inline | none | no |
| `contract_uint32_compare` | `lean_uint32_dec_eq`, `_dec_lt`, `_dec_le` | inline | none | no |
| `contract_uint64_binary` | the binary `lean_uint64_*`, `lean_usize_*` | inline | none | no |
| `contract_uint64_unary` | `lean_uint64_complement`, `_neg`, and `lean_usize_` | inline | none | no |
| `contract_uint64_compare` | the comparisons of `lean_uint64_*`, `lean_usize_*` | inline | none | no |
| `contract_uint64_narrow` | `lean_uint64_to_uint32`, `lean_usize_to_uint32` | inline | none | no |
| `contract_small_binary` | the binary `lean_uint8_*`, `lean_uint16_*` | inline | none | no |
| `contract_small_unary` | `lean_uint8_complement`, `_neg`, and `lean_uint16_` | inline | none | no |
| `contract_small_compare` | the comparisons of `lean_uint8_*`, `lean_uint16_*` | inline | none | no |
| `contract_small_widen` | `lean_uint8_to_uint32`, `lean_uint16_to_uint32` | inline | none | no |
| `contract_io_result_is_error` | `lean_io_result_is_error` | inline | none | yes |
| `contract_alloc_ctor` | `lean_alloc_ctor` | inline (through `lean_alloc_ctor_memory` and `lean_alloc_small_object`) | `lean_alloc_small_object_core` for a small size, and `lean_inc_heartbeat`, `mi_malloc` and `lean_internal_panic_out_of_memory` for a larger one, in the pinned build (`LEAN_MIMALLOC`) | yes |
| `contract_ctor_set` | `lean_ctor_set` | inline | none | yes |
| `contract_dec_ref` | `lean_dec_ref` | inline | `lean_dec_ref_cold` when the count is 1, or negative (a multi-threaded object) | yes |

`contract_module_initializer` (`ModuleInitializerContracts`) is the eighth
external: each initializer `initialize_<module>` is a function of another
translation unit, which the emitted C declares. The entry run calls three.
The fields in the "no" rows are premises that no proved run uses. The
externals that inline bodies reach are stated in the helper record below;
`lean_is_scalar` is inline.

**The helper record.** `LeanRuntimeHelperContracts init_run mark_run io_error
sem` (`LeanRuntimeHelpers.v`) states the externals that the inline bodies
reach, as positive fields where the function returns:

- `contract_dec_ref_cold` (the premises of `contract_dec_ref`);
- `contract_alloc_object` (the header word `h << 16` for some `h`);
- `contract_alloc_small_object_core` (the first 8 bytes 0 and `m_cs_sz` the
  size, for a size that `small_object_size_ok` accepts);
- the cold and warm rules of `lean_obj_once_cold`
  (`contract_obj_once_cold_cold`, `contract_obj_once_cold_warm`: the lock
  word at offset 4 is taken before the state word at offset 0 is read);
- `contract_io_result_show_error` and `contract_internal_panic_unreachable`,
  the two functions that the emitted C calls on its error paths;
- `contract_inc_heartbeat`, `contract_mi_malloc` and
  `contract_internal_panic_out_of_memory`, the externals of the branch of
  `lean_alloc_small_object` for a size above `MI_SMALL_SIZE_MAX`.

A CompCert external call cannot call back, so the run of `init` and the mark
walk are the parameters `init_run` and `mark_run`. Allocation is a contract on
the externals: in the pinned build (`LEAN_MIMALLOC`) `lean.h` allocates
through the runtime's `lean_alloc_small_object_core` and `lean_alloc_object`
and, for a size above `MI_SMALL_SIZE_MAX`, mimalloc's `mi_malloc`; the fields
state what those externals return, and no `lean.h` helper in the eight exports
calls `malloc`. The allocator fields are stated at CompCert's malloc layout: a
block `[-8, sz)` with the size word at `-8`, as `extcall_malloc_sem`. The real
runtime keeps no size word there (a mimalloc block from 0), so that word is
the model's bookkeeping, as in CompCert's model of `malloc`.

`helper_model` adds an entry for each helper to `lean_runtime_model`, and
`helper_contracts_satisfiable` proves that it satisfies `extcall_properties`,
both records of the runtime functions and the helper record at `init_box0`
(`init` returns `lean_box(0)`) and `mark_scalar`, for every `io_error`: the
premises are consistent, not vacuous, at that `init_run`. It does not show
that the real helpers satisfy the fields, nor consistency at another
`init_run`. Both disjointness premises hold at every list of names that start
with `initialize_`, Lean's names of module initializers
(`initializers_disjoint_initializers`, from `disjoint_of_prefix`;
`helpers_disjoint_initializers`), so
`helper_contracts_satisfiable_initializers` is the theorem at every such
list, and `EntryHelpers.v` instantiates both at the entry program's three
initializers `EntryCompose.entry_inits`. `lean_is_scalar_value` is the value
of `lean_is_scalar` on a boxed scalar; on a `Vptr` the test
`((size_t)o & 1) == 1` is stuck in CompCert C. With the opt-in
`lean_is_scalar_adapted.patch` above it is an external instead, whose
relation is the Lean side's `IsScalarRuntimeLayer.Call`; no field states it.
`audit/bridge/compose/run.sh` compiles `LeanRuntimeHelpers.v` and then
`EntryHelpers.v` (after `EntryCompose.v`).

The error-path fields:

- `contract_io_result_show_error`: `lean_io_result_show_error(r)` (the
  emitted `main` calls it on an error result, in `mainDefinition`,
  `LeanCodegen/EmitC/Main.lean`) reads `e = lean_ctor_get(r, 0)`, increments
  its count, runs the compiled Lean `IO.Error.toString`
  (`lean_io_error_to_string`, which consumes `e`), writes
  `uncaught exception: `, the string and a newline to the standard error and
  frees the string. The field states that when the word at offset 8 of `r` is
  a pointer `e` at which `io_error m e` holds, the call returns, with no value
  and the memory unchanged; the trace is left open (`exists t`), since no
  contract records writes to the standard error as CompCert events.
  `io_error m e` (the object `e` of `m` represents a Lean `IO.Error` value at
  which `IO.Error.toString` returns without changing program memory) is a
  parameter, as `init_run` is. A scalar `e` is outside the premise: the
  nullary constructor `IO.Error.unexpectedEof` is `lean_box(17)`, and the real
  call increments the count of that scalar without a scalar check and crashes
  (a bug of the pinned runtime: `def main : IO Unit := throw
  IO.Error.unexpectedEof` ends by SIGSEGV, exit 139).
- `contract_internal_panic_unreachable`: `lean_internal_panic_unreachable()`
  (`LEAN_NORETURN`; the C of the IR statement `unreachable`, in
  `emitBasicBlock` of `LeanCodegen/EmitC/Direct/Body.lean`) writes
  `INTERNAL PANIC: unreachable code has been reached` and a newline to the
  standard error and calls `exit(1)`, so `sem` has no behaviour of it:
  `noreturn sem "lean_internal_panic_unreachable"`, where `noreturn` is
  `forall sg ge args m t v m', ~ sem name sg ge args m t v m'`. A CompCert run
  that calls it stops there, as `runtime_noreturn`
  (`audit/bridge/compose/EmptyByteCompose.v`) states on the Lean side.

The large-allocation fields:

- `contract_inc_heartbeat` is `forall ge m, sem "lean_inc_heartbeat" sig_void
  ge nil m E0 Vundef m`: `lean_inc_heartbeat()` adds 1 to a thread-local
  count of the runtime, which is not in the program's memory
  (`incq %fs:0x0`).
- `contract_mi_malloc`: `mi_malloc(sz)`, for `sz` of at least 8, returns a
  fresh block of `sz` bytes at the malloc layout whose 32-bit word at offset
  4, the header word of a `lean_object`, is some defined word `w` of no
  stated value (`exists w m3, Mem.store Mint32 m2 b lean_header_word_offset
  (Vint w) = Some m3 /\ sem "mi_malloc" ... m3`); the other bytes are
  `Undef`. The defined word is a modelling assumption, as for
  `contract_alloc_object`: C leaves the bytes of a fresh block indeterminate,
  while `o->m_cs_sz = sz` stores into a bitfield of that word and CompCert's
  `Cop.store_bitfield` stores only into a carrier word that loads as an
  integer. As `extcall_malloc_sem`, it states an allocation that succeeds and
  leaves out `NULL`.
- `contract_internal_panic_out_of_memory` is `noreturn sem
  "lean_internal_panic_out_of_memory"`: the function writes
  `INTERNAL PANIC: out of memory` and calls `exit(1)`.

`helper_model` gives `lean_io_result_show_error` and `lean_inc_heartbeat` the
semantics `readonly_sem (void_result 1)` and `readonly_sem (void_result 0)`
(one lemma `void_result_ok`), `mi_malloc` the model of `lean_alloc_object`
(`alloc_init_sem alloc_object_spec`, header word 0; `alloc_object_header` is
the one proof for both fields), and the two panics the empty semantics.

**The layout premises per allocator path.** The three allocation fields have
named types, one premise per external of `lean.h`'s mimalloc path:
`alloc_object_layout` (the type of `contract_alloc_object`),
`small_core_layout` (`contract_alloc_small_object_core`) and
`mi_malloc_layout` (`contract_mi_malloc`). Each states that the external has
the outcome of an allocation that succeeds at CompCert's malloc layout (a
block from `-8` with the size word at `-8`). Stock mimalloc gives neither: it
keeps no word in front of a block, and the calls can fail. These are premises
only, never axioms. The fallback path of `lean.h` (not compiled at the pinned
`config.h`) writes the prefix word itself through `malloc(sizeof(size_t) +
sz)`, CompCert's builtin `EF_malloc`; its object is at offset 8 of the
CompCert block, and no theorem here covers that path.

`audit/bridge/scripts/check_premises.py` checks that the contracts stay
premises: it reads the `Print Assumptions` block of each short-path and entry
theorem and fails if a record or field of `LeanRuntimeContracts.v` or
`LeanRuntimeHelpers.v`, a `lean_` name or string, or a second extcall
semantics is an Axiom or Parameter. It also reads the statement and lists its
contract premises. `audit/bridge/compose/run.sh` runs it on `box_squash`,
`lean_asm_behaves_unique_of_calls`, `run_contracts_asm_terminates`,
`entry_end_to_end`, `run_contracts_terminates`,
`initializers_disjoint_initializers`, `helper_contracts_satisfiable`,
`helpers_disjoint_initializers`, `helper_contracts_satisfiable_initializers`,
`entry_helpers_disjoint` and `entry_helper_contracts_satisfiable`, and runs
its tests (`audit/bridge/scripts/tests/run_tests.sh`: every committed log of
a real theorem, `audit/bridge/compose/logs/PA_*.log` and `tests/PS_*.log`,
must pass, and 9 hand-edited logs must fail; with `--allow`, an axiom that
the given file does not list fails).

**CompCert's own runtime helpers.** ccomp's code can also call functions of
CompCert's runtime library `libcompcert`, the symbols `__compcert_*`. They
are not externals of the Lean program and need no premise: CompCert declares
them itself (`cfrontend/C2C.ml`), checks the declarations when it selects
them (`backend/Selection.v`; `helper_declared` and
`helper_functions_declared` in `backend/SplitLongproof.v`), and calls them as
`EF_runtime`, whose semantics is the one of the builtin table
(`common/Builtins0.v`) through `builtin_or_external_sem`
(`common/Events.v`). CompCert 3.18 has no `i64_helpers_correct` axiom. What
is trusted is that `libcompcert`'s `runtime/x86_64/i64_dtou.S`, `i64_utod.S`
and `i64_utof.S` compute the functions of the table, as for every CompCert
program. On x86_64 (`ptr64`, `splitlong := negb ptr64`) the 64-bit integer
operations are inline; only the conversions between unsigned 64-bit integers
and floats are calls (`i64_dtou`, `i64_utod`, `i64_utof`, and `i64_dtou`
after a float-to-double conversion). The other `i64` helpers serve 32-bit
targets; the `va_arg` helpers serve `va_arg` and `va_start`, which neither
`lean.h` nor the emitted C uses.

`ccomp_helpers.sh` checks this on ccomp's output, under the pinned and the
default flag set of `audit/bridge/frontend/diff-asm.sh`: on the five C files
of `audit/bridge/frontend/EmitFiles.lean` (with the C0 wrappers when present)
ccomp calls no `__compcert_` symbol. On a unit that takes the address of each
of the 587 static inline functions of the patched `lean.h`, exactly 8 call
one, each once: `__compcert_i64_dtou` from `lean_float_to_uint64`,
`lean_float_to_usize`, `lean_float32_to_uint64` and `lean_float32_to_usize`,
`__compcert_i64_utod` from `lean_uint64_to_float` and `lean_usize_to_float`,
and `__compcert_i64_utof` from `lean_uint64_to_float32` and
`lean_usize_to_float32`. ccomp emits a static inline function only if the
unit uses it, so a program reaches a helper only through these 8 conversions
or its own unsigned conversions. The script fails if an emitted file calls a
helper or if the 8 pairs change, and `audit/bridge/compose/run.sh` runs it.
ccomp-cert (`CCOMP=...`) gives the same counts.

### Internal helper bodies

**`Internalize.v`: a helper called as an external function or compiled as an
internal one.** The Lean-side Clight program `p` calls a `lean.h` helper as
an external function; ccomp's export `p'` of the same C contains the
helper's `static inline` body as an internal function. `internalized fe p p'`
says the definitions match one to one as in `Linking.match_program`: each is
the same, or an `External ef` of `p` is replaced in `p'` by an `Internal f` of
the same type (`internalizes`), with a contract `K` that the external's
semantics meets (`ext_meets`: every outcome `external_call ef` allows, `K`
allows) and that the body meets (`body_meets`: for every outcome `K` allows
and every caller continuation, the call of `f` returns that result with that
trace and exactly that memory); the composite types are the same.
`internalize`: `fe_cenv fe -> internalized fe p p' -> forward_simulation (sem
fe p) (sem fe p')`, for every pair of programs and every set of replaced
helpers, by CompCert's `Smallstep.forward_simulation_plus`. The match
relation (`match_states`) is equality of states, except that the call state
of a replaced helper matches the call state of its body. `sem function_entry1
p` is `semantics1 p` and `sem function_entry2 p` is `semantics2 p`
(`sem_clight`), and `entry1_cenv`, `entry2_cenv` give `fe_cenv` for both. The
two programs make the same external calls and builtins (`ext_pres`) because
their symbol environments are equal (`senv_eq`, from `senv_ext`, by
functional extensionality and `Classical_Prop.proof_irrelevance`); CompCert's
own route, `Events.external_call_symbols_preserved`, uses its axiom
`external_functions_properties`, which the trusted list does not accept. With
`function_entry1` the parameters live in memory, so a body with parameters or
variables leaves a freed block and moves `Mem.nextblock`, and it meets no
contract that keeps the memory. `internalize_simpl` therefore joins at
`semantics2`: `forward_simulation (semantics1 p) (semantics2 q) ->
internalized function_entry2 q q' -> forward_simulation (semantics2 q') L ->
forward_simulation (semantics1 p) L`, with SimplLocals for `p` (`q`, its
output) and the backend from `q'` (the SimplLocals output of the export) as
CompCert's premises. With `L := Asm.semantics tp` its conclusion is
ShortPath.v's premise. `internalized_refl` is the instance where nothing is
replaced. `annot_sim` is the instance with a replaced helper: `int h(int x)`
through `__builtin_annot_intval` (`annot_fn`, `annot_body`,
`annot_internalized`), with no premise left, at a builtin whose semantics is
not CompCert's Parameter `external_functions_sem`.

`internalize` is not the route used for the `lean.h` helpers: `ext_meets`
bounds that Parameter from above at a helper that the compiled program never
calls as an external, while the contract records bound it from below, so no
record gives it; the route used is `HelperBodies.v`'s direct lemmas (below),
and the docstrings of `ext_meets` and `internalize` say so. The forward
direction is all CompCert offers at Clight level, since it proves no Clight
determinacy. Behaviors.v's `forward_simulation_same_safe_behavior` uses
`ClassicalEpsilon.constructive_indefinite_description`, which the trusted
list does not accept, so the file stops at the simulations.
`audit/bridge/compose/run.sh` compiles `Internalize.v` and checks its 10
theorems in fail mode.

**`InternalizeOn.v`** is `internalize` with `ext_meets` restricted to the
arguments that a predicate admits. `ext_meets_on A K ef ge` says that every
outcome of the external call `ef` at an argument list that `A` admits is one
that `K` allows. `internalizes_on` and `internalized_on` are `internalizes`
and `internalized` with `ext_meets_on (A ef)` in place of `ext_meets`.
`calls_admitted fe A p` says that at every call state of a run of `p` from an
initial state at an external function `ef`, `A ef` admits the arguments.
`internalize_on` is the forward simulation from `sem fe p` to `sem fe p'` for
every `fe` with `fe_cenv`, every `A` and every program pair with
`internalized_on fe A p p'` and `calls_admitted fe A p`. Its match relation is
`Internalize`'s, at the states a run of `p` reaches (`on_states`).
`ext_meets_on_all` derives `ext_meets_on` from `ext_meets`, so `internalize`
is the instance at the predicate that admits every argument. The `on_*`
lemmas repeat `Internalize`'s section lemmas at `internalizes_on`. This file
does not prove `calls_admitted`, which is a property of the source program's
runs; `CallsAdmitted.v` derives it from a check of the program text.
`audit/bridge/compose/run.sh` compiles `InternalizeOn.v` after
`Internalize.v` and checks its 19 lemmas and theorems in fail mode.

**`CallsAdmitted.v`** is a boolean check of a Clight program and its
soundness for `calls_admitted`. A table `adm : external_function -> option
(list val -> bool)` gives a test of the argument list for some externals
(`None`: every list is admitted), and `admits adm` is the predicate that
`internalize_on` takes. `prog_ok adm p` holds when every call in the body of
every internal function of `p` is direct (`Evar id` of a function type, `id`
not a parameter or variable of the function, so the call goes to the global
`id`), the arguments of each call of an external with a test are constants
(`const_args`: integer constants, sizes of `scalar` types and their casts,
not pointers) that pass the test, and `main`, if it is such an external,
passes the test at no arguments. Calls of internal functions and of externals
without a test are not constrained. `prog_ok_calls_admitted` proves
`calls_admitted fe (admits adm) p` from `prog_ok adm p = true`, for every
Clight program, every table and every function entry whose environment holds
only the function's parameters and variables, which `entry1_locals` and
`entry2_locals` show for both of Clight's; the proof is an invariant of the
states that a run reaches (`inv`). The check refuses calls through function
pointers or local names, and non-constant arguments of a tested helper.

- `ctor_calls_admitted` is the instance at the table with one entry,
  `EF_external "lean_alloc_ctor" sig_alloc_ctor` with the bounds of
  `ctor_spec` (`ctor_admits`, the predicate of `HelperCtor.v`'s
  `alloc_ctor_ext_meets_on`); every other internalized helper takes its own
  entry of the table (`adm_table`).
- `ctor_internalizes_on` is the step `ion_body` of `internalized_on` at
  `lean_alloc_ctor`: an internal function of the external's type whose body
  meets the field `alloc_init_sem ctor_spec` replaces the external, at the
  arguments `ctor_adm` admits.
- `ext_prog t p` is `p` with each definition at an identifier of the table of
  helpers `t` replaced by the table's function there (`ext_find`).
  `ext_bodies fe A t p` says that at each identifier of `t` every definition
  of `p` is an internal function that internalizes the table's function;
  `ext_internalized_on` then gives `internalized_on` from `ext_prog t p` to
  `p`, and `ext_internalize_on` gives `forward_simulation (semantics2
  (ext_prog t p)) (semantics2 p)` when `ext_prog t p` passes `prog_ok adm`.
  `ctor_bodies` is `ext_bodies` at the one-entry table at `lean_alloc_ctor`.
- `simpl_ext_prog` shows that SimplLocals commutes with `ext_prog` at a table
  of externals (`ext_only`). `ext_route` composes CompCert's SimplLocals proof
  (`ClightBackendSemantics.simpl_correct`), the internalization simulation and
  CompCert's proofs from Cshmgen on (`back_correct`) into
  `Compiler.transf_clight_program p = OK tp -> forward_simulation (semantics1
  (ext_prog t p)) (Asm.semantics tp)`; the full compiler runs on `p`, never on
  `ext_prog t p`. `ctor_route` is `ext_route` at `lean_alloc_ctor`. These hold
  for every program and every table.

`helper_exports.sh --adm` writes `Adm<X>.v` for each of the eight exports:
`export_check` evaluates (`vm_compute`, in both cases of `Compopts.debug`)
distinct names and `prog_ok ctor_adm` at the export after SimplLocals with
the external at `lean_alloc_ctor`; `export_internalize_on` gives
`forward_simulation (semantics2 q) (semantics2 tp)` from that program `q` to
the export after SimplLocals `tp`, given the helper and runtime records
(`extcall_properties` at `lean_alloc_ctor` is CompCert's
`Events.external_functions_properties`); and `export_route` gives
`forward_simulation (semantics1 q0) (Asm.semantics asm)`, where `q0` is the
export before SimplLocals with the external at `lean_alloc_ctor`, at the
assembly `asm` of every compilation of the export. Each holds for one program
(eight programs), with the real body of `lean_alloc_ctor` and its final memory
in `tp`. ExitSeven and ExitSevenWrap call `lean_alloc_ctor`, and pass the
check only through the `Esizeof` case of `const_val`: in `lean_box_uint32`,
the branch for 4-byte pointers calls `lean_alloc_ctor(0, 0,
sizeof(uint32_t))`.

`audit/bridge/compose/WrapOfInternalize.v` states
`ContractEntry.wrapof_field_behaves` along `ctor_route`
(`wrapof_field_route`, one program, every word) at a compiled program with
the real body of `lean_alloc_ctor`. `wrapof_export_route` is its instance at
ccomp's export of WrapOfWrap.c (WrapOf.c with a `main` that returns
`lean_unbox(lean_ctor_get(wrapOf(7), 0))`) and the word 7: SimplLocals
translates the export to some `E2`, and the facts at `E2` are
`CtorWrapOfWrap.alloc_ctor_export` and `AdmWrapOfWrap.export_check`. Its
remaining premises are the runtime, initializer and helper records,
`Box FieldRunsOfRules` and the front-end comparison at the one-entry table,
the record `BackendCertificateSemantics.lean_forward_simulation
(Clight.semantics1 cq) (Clight.semantics1 (CallsAdmitted.ext_prog ((i,
ext_fd ctor_ef f) :: nil) E))`, composed with `ctor_route` by
`LeanSim.lean_compose_fsim` (`audit/bridge/frontend/rocq/LeanSim.v`). The
plain CompCert form `forward_simulation (semantics1 cq) (semantics1 (ext_prog
t E))` would be vacuous there: it forces equal public symbols
(`WrapOfComparison.comparison_public`,
`audit/bridge/compose/WrapOfComparison.v`), and at the export it is false
(`wrapof_export_comparison_false`). The record-form premise is not proved at
WrapOf, and it must also match wrapOf's external calls of `lean_box_uint32`
and `lean_ctor_set` with the export's bodies. The assembly is that of every
compilation of the export `E` (the compiler never runs on `E2`), and its
determinacy is CompCert's `Asm.semantics_determinate`. run.sh compiles
`CallsAdmitted.v` after `HelperCtor.v`, checks its 34 lemmas, theorems and
corollaries in fail mode, and then runs `helper_exports.sh --adm` (21
theorems in fail mode).

**`HelperBodies.v`, `HelperAlloc.v`, `HelperHeader.v`.** They prove `body_meets
function_entry2` for `lean.h` `static inline` helpers in the form
`SimplLocals.transf_function` gives them. `HelperAlloc.v` holds the `allows`
form of the contract records and the `lean_alloc_ctor` and
`lean_io_result_mk_ok` bodies, and `HelperHeader.v` the header invariant at
the call sites. Each body is a Rocq function of the identifiers ccomp chose
and of a wrapper `dbg` that stands for the debug annotations SimplLocals adds
around a body under `-g`; every theorem holds for every `dbg` that runs to the
body with no event (`debug_ok`), and `debug_ok_plain` is the wrapper without
annotations (ccomp without `-g`, as `ccomp_helpers.sh` runs it). No theorem
depends on CompCert's Parameter `Compopts.debug`, and the files restate no
SimplLocals definition: neither `HelperBodies.v` nor `Internalize.v` imports
SimplLocals; the name `SimplLocals.transf_function` appears in the docstrings
as the form of the bodies, and CompCert's theorem
`SimplLocalsproof.transf_program_correct` is the premise `S` of
`internalize_simpl`. The `-g` instance is in `HelperExports.v`, which imports
SimplLocals and restates none of its definitions (the export equality,
below).

The theorems of `HelperBodies.v`, one per helper body:

- `box_meets` (`lean_box`), `box_uint32_meets` (`lean_box_uint32`, given a
  `lean_box` body that meets `box_out`), `unbox_meets` (`lean_unbox`) and
  `unbox_uint32_meets` (`lean_unbox_uint32`, given a `lean_unbox` body that
  meets `unbox_out`);
- `ptr_tag_meets` (`lean_ptr_tag`, given the `lean_object` layout
  `obj_layout`); `is_result_meets`: `lean_io_result_is_error` at `c = 1` and
  `lean_io_result_is_ok` at `c = 0`, given a `lean_ptr_tag` body that meets
  `ptr_tag_out`;
- `to_ctor_meets` (`lean_to_ctor`) and `obj_cptr_meets`
  (`lean_ctor_obj_cptr` returns `o + 8`, given `lean.h`'s `lean_ctor_object`
  layout `ctor_layout`);
- `ctor_set_meets`: `lean_ctor_set(o, i, v)` stores `v` by `Mptr` at
  `o + 8 + 8 i`, the outcomes of `contract_ctor_set` when `v` is a pointer or
  a boxed scalar (`ptr_val`); `ctor_get_meets` (`lean_ctor_get`) and
  `get_value_meets` (`lean_io_result_get_value`, given a `lean_ctor_get` body
  that meets `ctor_get_out`);
- the scalar setters `set_scalar_meets`, for the setter of a scalar of every C
  type `ty` whose access mode is `By_value chunk`, with the instance
  `set_uint32_meets` (`lean_ctor_set_uint32`); the scalar getters
  `get_scalar_meets`, with the instance `get_uint32_meets`
  (`lean_ctor_get_uint32`);
- `get_rc_meets`, `set_rc_meets` and `sub_rc_meets` read, set and decrease
  the 32-bit `m_rc` word through one lvalue lemma, `rc_lvalue`;
  `align_meets` is `lean_align` for a nonzero alignment;
- `add_checked_meets` and `mul_checked_meets` are `lean_usize_add_checked`
  and `lean_usize_mul_checked` for arguments whose exact result is at most
  `SIZE_MAX`; for the others the bodies call the external
  `lean_internal_panic_overflow`, and the contracts leave them out;
- `st_header_meets` is `lean_set_st_header`, given a `lean_internal_set_rc`
  body that meets `set_rc_out`: its two bitfield stores go through
  `assign_bits_star`, a store into any `int` bitfield of a 32-bit carrier;
- `dec_ref_meets` is `lean_dec_ref` for every count `n` at `o`: above 1 the
  body stores `n - 1` through `lean_internal_sub_rc`, at 0 it changes
  nothing, and otherwise it calls the external `lean_dec_ref_cold` (through
  `ext_call_star`), whose outcomes are those of any contract `C` that the
  external's semantics allows. `dec_ref_free_meets` is its instance at the
  outcomes of `contract_dec_ref` (`free_out`), given a `lean_dec_ref_cold`
  that allows them: that premise is the statement of `contract_dec_ref_cold`,
  not proved here;
- `alloc_small_object_meets` is `lean_alloc_small_object` on both branches,
  for every `n`: its outcomes are `alloc_small_out` or `alloc_big_out`.
  `alloc_small_meets` is the branch for every `n` whose aligned size
  `align8 n` `small_object_size_ok` accepts: the body calls `lean_align(n,
  8)`, then the external `lean_alloc_small_object_core` at the aligned size,
  and returns its result, the outcomes `core_out` of
  `contract_alloc_small_object_core`. Its premises are a `lean_align` body
  that meets `align_out`, the conversion `st` of the aligned size to
  `unsigned` (`sets_l2i`; `sset_debug_l2i` in `HelperExports.v` proves it of
  SimplLocals' `Sset_debug`, with and without `-g`) and an external that
  allows `core_out`, which `core_field_allows` gives at every semantics that
  meets the helper record. `alloc_big_meets` is the branch for every `n`
  whose aligned size is above `128 * 8`, the statement `alloc_big`: the body
  calls `lean_inc_heartbeat`, then `mi_malloc` at the aligned size, compares
  the result with `NULL`, which a valid pointer never is, so it does not call
  `lean_internal_panic_out_of_memory`, casts it and stores the aligned size
  into the bitfield `m_cs_sz` (`cs_offset` places it in the header word at
  offset 4, bits 0-15), and returns the block. Its outcomes `alloc_big_out
  mi` are those of the `mi_malloc` external `mi` followed by that store. Its
  premises are the same `lean_align` body and conversion, the two pointer
  copies `st_mem` and `st_o` (`sets_ptr`; `sset_debug_ptr` in
  `HelperExports.v` proves it of `Sset_debug` at a pointer type), a
  `lean_inc_heartbeat` external that returns with the memory unchanged and a
  `mi_malloc` external that allows `mi`. `alloc_big_out_exists` shows that
  the contract is not empty;
- `ctor_memory_meets` is `lean_alloc_ctor_memory` for every `n`, the
  statement `ctor_memory_fn`: the body calls `lean_align(n, 8)` and
  `lean_alloc_small_object(n)` (`call_star`) and, when `align8 n` is above
  `n`, stores the 64-bit 0 into the last 8 bytes below it (`align8_ge`,
  `last_word_offset`). Its outcomes `ctor_memory_out K` are an outcome of `K`
  at `n` followed by that store, for every contract `K` that the
  `lean_alloc_small_object` body meets. `ctor_memory_out_exists` shows that
  the outcome is not empty (`align8_div`).

In `HelperAlloc.v`, `alloc_ctor_meets` is `lean_alloc_ctor` for every
argument: the body calls `lean_usize_mul_checked`, `lean_usize_add_checked`
twice (none overflows), `lean_alloc_ctor_memory` and `lean_set_st_header` and
returns the object, the outcomes `alloc_ctor_out KM` at the outcomes `KM` of
`lean_alloc_ctor_memory`, given the bodies of its callees and the size of
`lean_ctor_object` (8, `export_ctor_size` in each generated Check file).
`mk_ok_meets` is `lean_io_result_mk_ok` for every pointer or boxed scalar:
`lean_alloc_ctor(0, 1, 0)`, then `lean_ctor_set`, given their bodies.

The field `contract_alloc_ctor` states the final memory as one `store_list`
on the fresh block (`object_stores`: the size word, `padding_stores` and
`header_stores`), while the body reaches a memory with the same bytes by
another sequence of stores. The final memories are equal: `mem_exact` shows
that two memories that stores into one block reach from the same memory
(`from_stores`) are equal when that block's cells agree and the same cells
were written (`zkey`), by `PTree.extensionality` and proof irrelevance
(`Classical_Prop.classic`, on the list). Every outcome of the
`lean_alloc_ctor` body at the outcomes of its callees' bodies, at the
arguments `ctor_spec` accepts, is an outcome of the field itself, final
memory included (`alloc_ctor_out_exact`, through `alloc_ctor_small_exact` and
`alloc_ctor_big_exact`).

`HelperCtor.v` gives the other direction: at every argument `ctor_spec`
accepts and every memory, the body has an outcome (`alloc_ctor_exists`, at a
semantics that meets `LeanRuntimeHelperContracts`), and the field has one
outcome per arguments and memory (`alloc_init_det`), so the body's outcomes
there are the field's (`alloc_ctor_field_iff`) and the body meets the field
(`alloc_ctor_field_meets`). `mk_ok_exists` is an outcome of the
`lean_io_result_mk_ok` body over the field at every pointer or boxed scalar.
CompCert's `external_functions_sem` and `ec_determ` are unchanged; the field
stays a premise of the external route (a body cannot constrain the
Parameter), and these theorems show that it states what `lean.h`'s body does.

The exports contain 26 distinct `lean.h` helpers as internal functions, 168
occurrences in all, and every one has a body theorem: `lean_align` (8),
`lean_alloc_ctor_memory` (8), `lean_alloc_small_object` (8), `lean_box` (8),
`lean_ctor_obj_cptr` (8), `lean_ctor_set` (8), `lean_dec_ref` (8),
`lean_internal_get_rc` (8), `lean_internal_set_rc` (8),
`lean_internal_sub_rc` (8), `lean_io_result_is_error` (8), `lean_ptr_tag` (8),
`lean_set_st_header` (8), `lean_to_ctor` (8), `lean_usize_add_checked` (8),
`lean_usize_mul_checked` (8), `lean_box_uint32` (4), `lean_ctor_set_uint32`
(4), `lean_ctor_get` (4), `lean_unbox` (4), `lean_ctor_get_uint32` (2),
`lean_io_result_get_value` (2), `lean_io_result_is_ok` (2), `lean_unbox_uint32`
(2), and, in terms of their callees' outcomes, `lean_alloc_ctor` (8) and
`lean_io_result_mk_ok` (8). The eight exports are those of
`helper_exports.sh`: ToneOf, ExitSeven, EmptyByte and WrapOf, and the
wrappers ToneOfWrap, ExitSevenWrap, WrapOfWrap and CallChainWrap. The scope of
"26 of 26": each is proved for one body at the pinned `lean.h` and every
argument and memory its contract allows, with the premises named here; the
equality with the exports is the `vm_compute` check of `helper_exports.sh`,
for its eight exports at the pinned flags; `add_checked_meets` and
`mul_checked_meets` cover only results that fit in `size_t`; `dec_ref_meets`
and `dec_ref_free_meets` take the outcomes of the external
`lean_dec_ref_cold` as a premise; only four of the 26 (`lean_box_uint32`,
`lean_io_result_is_error`, `lean_ctor_set`, `lean_dec_ref`) have a field in
the contract records, and the other `*_out` are the contracts that their
callers' theorems take as premises. run.sh compiles `HelperBodies.v`,
`HelperAlloc.v`, `HelperHeader.v`, `HelperAccess.v`, `AllocCtorMatch.v`,
`HelperCtor.v` and `CallsAdmitted.v` and checks every theorem, lemma and
corollary in them in fail mode.

**The field at the exported `lean_alloc_ctor`.** `alloc_ctor_field_meets`
takes the body's `body_meets` at `ctor_body_out` as a premise.
`alloc_ctor_chain` (`HelperCtor.v`) discharges it in every global environment
`ge` in which `lean_alloc_ctor`'s callees are `found` at their symbols with
the bodies of `HelperBodies.v` and `HelperAlloc.v`, the three externals
`lean_alloc_small_object_core`, `lean_inc_heartbeat` and `mi_malloc` at the
helper record's names and signatures, under `obj_layout` and
`lean_ctor_object_size`, with distinct temporaries, given
`LeanRuntimeHelperContracts` at `external_functions_sem`: the function then
meets `alloc_init_sem ctor_spec se` for every `se` (`alloc_init_se`: the field
does not use `se`). `found_transf`, `found_simpl`, `found_simpl_ext` and
`cenv_simpl` carry `found` and the composites over CompCert's
`SimplLocals.transf_program` (SimplLocalsproof's `symbols_preserved`,
`function_ptr_translated`). `helper_exports.sh --ctor` writes and proves
`Ctor<X>.alloc_ctor_export` for each of the eight exports: for every `tp` with
`SimplLocals.transf_program prog = OK tp` and every `init_run mark_run
io_error` with `LeanRuntimeHelperContracts init_run mark_run io_error
external_functions_sem`, there is `f` at `_lean_alloc_ctor` of `tp` with
`forall se, body_meets function_entry2 (alloc_init_sem ctor_spec se) f
(globalenv tp)`. The callees are found by computation (`found_src`) and equal
`HelperBodies.v`'s bodies by `Check<X>.v`'s equalities; each theorem has 7
assumptions, all on the list. Scope: `lean_alloc_ctor` only, at each of the
eight exports at the pinned flags; allocation enters only through the
record's success-only layout premises.

**`ext_meets` of the field at `lean_alloc_ctor`.** `alloc_init_ctor_exists`
(`HelperCtor.v`) shows that the field `alloc_init_sem ctor_spec se` has an
outcome with the empty trace at every argument `ctor_spec` accepts, every
memory and every `se`, from `alloc_ctor_exists` at the model of
`LeanRuntimeHelpers.helper_contracts_satisfiable`; the field's relation does
not mention the semantics of the external functions, so the statement does
not depend on the model. `alloc_ctor_ext_meets_on` is
`InternalizeOn.ext_meets_on` of that field at `EF_external "lean_alloc_ctor"
sig_alloc_ctor`, at the arguments `ctor_spec` accepts, for every `ge`. Its
premises are the record `LeanRuntimeContracts` at `external_functions_sem`
and `extcall_properties` of `external_functions_sem "lean_alloc_ctor"
sig_alloc_ctor`: the record's `contract_alloc_ctor` makes the field's outcome
an outcome of the call, and `ec_determ` makes the call's outcome unique. The
determinism enters as a premise at this one name, not through CompCert's
`external_functions_properties`. Outside those arguments the field has no
outcome, so the unrestricted `ext_meets` would say that the call has none
there either, and no premise gives that; `InternalizeOn.internalize_on`
therefore takes the restricted form, at the price of `calls_admitted`, which
`CallsAdmitted.ctor_calls_admitted` gives at every program that passes
`prog_ok ctor_adm`. run.sh checks both in fail mode (4 and 6 assumptions, all
on the list).

**`HelperAccess.v`: the allocation on the Lean side's memory.** It composes
the allocation and free outcomes with Bridge.Access's `malloc_sem_match` and
`free_sem_match`, on states related by `mem_match`. `free_out_state` shows
that an outcome of `free_out` is `State.mallocFree`. `alloc_ctor_state` shows
that an outcome of the field `contract_alloc_ctor` is `State.malloc` followed
by the field's header and padding stores as CompCert stores. `lean_stores` is
the Lean side of `store_list`, and `lean_stores_match` shows that on related
states both fail or both give related states, for every store list and block.
`ctor_lean` is the Lean side of the field: `State.malloc` at the field's size,
then `lean_stores` of its header and padding stores at the new block.
`alloc_ctor_match` gives both directions between the field and `ctor_lean`,
for every argument list and all related states. `alloc_ctor_call_compcert`
is the bridge step at `lean_alloc_ctor`, from the record
`LeanRuntimeContracts` alone: Bridge.External's `external_call_compcert`, for
every Lean runtime whose `lean_alloc_ctor` calls from a Lean memory related to
a CompCert one are `ctor_lean` with the empty trace. The converse step,
`external_call_lean`, would also need the outcome of `external_functions_sem`
to be unique. That uniqueness is `ec_determ` of CompCert's
`external_functions_properties`, which is not on
`audit/bridge/compose/trusted-assumptions.txt`, so this file does not state
that step.

**`AllocCtorMatch.v`: the Lean allocation rule and the field.** It relates
the transition `ConstructorAllocationMemory` of the generated runtime's
allocation rule (`ConstructorRuntimeLayer.Call.allocation`,
`LeanCodegen/Simulation/Concrete/Layers.lean`) to the outcomes of
`answer_alloc_init ctor_spec`, the field `contract_alloc_ctor`, through the
final memories: after `State.malloc` (the block and its size word) the Lean
side stores the carrier at offset 4, the padding word, the reference count and
then the header word at offset 4 again, the field stores the size word, the
padding word, the reference count and the header word, and
`lean_order_ctor_stores` (`HelperAlloc.v`) shows by `mem_exact` that both
lists end in the same memory. `block_bytes_Z` gives the Lean block size as
`object_size` of the field's size, `size_carrier_match` and
`set_header_match` the carrier and header words. `alloc_ctor_fields_match`
shows that from memories related by `mem_match`, the two fields of
`ConstructorAllocationMemoryCore` and an outcome `m2` of the field at `Vint
itag :: Vint ino :: Vint iss :: nil`, whose unsigned values are the tag, the
object field count and `8 * usizeFields + scalarBytes`, end in related
memories, for every state, every pair of related memories and every argument
(the bounds are those of `ctor_spec`; outside them the field has no outcome).
It is stated without the imported Prop structure
`ConstructorAllocationMemoryCore`, whose import and constructor carry
unsafe-hierarchy flags that `audit/bridge/compose/trusted-assumptions.txt`
does not list, and has no assumption outside the list. `contract_alloc_rule`
(`audit/bridge/compose/ContractEntry.v`) uses `alloc_ctor_fields_match` as
premise P of `contract_alloc_ctor_includes`. `uint32_to_lean_ofNat` turns the
argument encoding `UInt32.ofNat n` of the generated call into `Int.unsigned i
= n`.

**The export equality.** `helper_exports.sh`, the last step of
`audit/bridge/compose/run.sh`, exports its eight modules with ccomp-cert at
the pinned flags of `audit/bridge/frontend/diff-asm.sh`. `helper_exports.py`
lists the `lean.h` helpers of each export (its functions named after a
`static inline` function of the patched `lean.h`) and writes one
`Check<X>.v` per module: for each helper with a body in `HelperBodies.v`,
`HelperAlloc.v` or `HelperArith.v`, `SimplLocals.transf_function` of the
export's function is `OK` of that body at the export's identifiers and at
`SimplLocals.add_debug_params`, by `vm_compute` in both cases of
`Compopts.debug`; and the export's `lean_object` and `lean_ctor_object`
composites satisfy `obj_layout` and `ctor_layout`, and `lean_ctor_object` has
the size that `alloc_ctor_meets` takes (`export_ctor_size`). The step fails
the run on a body that differs, on a helper that has no body, and unless the
counts are 26 helpers (168 occurrences), all with a body (`EXPECTED` in
`helper_exports.py`). For `lean_alloc_small_object` the body is
`alloc_small_fn` with `alloc_big` as its large branch, at the export's
identifiers, with `st`, `st_mem` and `st_o` SimplLocals' `Sset_debug`, and for
`lean_alloc_ctor_memory` it is `ctor_memory_fn` with `st1`, `st_r` and `st_e`
SimplLocals' `Sset_debug`. `debug_ok_simpl` (`HelperExports.v`) is `forall
ge, debug_ok ge SimplLocals.add_debug_params`: under `-g` the wrapper adds one
`Sdebug_temp` per parameter, a builtin `EF_debug` that gives no event and
changes no memory, and without `-g` it is the identity. So every `*_meets`
theorem holds at the bodies SimplLocals gives, with or without `-g`, with
`dbg := SimplLocals.add_debug_params` and `DBG := debug_ok_simpl ge`. The
Print Assumptions of `debug_ok_simpl`, `sset_debug_l2i`, `sset_debug_ptr` and
each `Check<X>.helper_bodies` (the conjunction of a module's equalities) are
checked in fail mode against `audit/bridge/compose/trusted-assumptions.txt`,
the one list of trusted names, which lists `Compopts.debug`, CompCert 3.18's
Parameter for the flag `-g` (`driver/Compopts.v`), which
`SimplLocals.transf_function` reads. The script adds no name to the list; an
assumption outside the list fails it with a line that names the assumption,
and `helper_exports_trust_test.sh`, which `audit/bridge/compose/run.sh` runs
after `helper_exports.sh --ctor`, tests that (a listed log passes; an axiom, a
flag, and `Compopts.debug` against the list without it fail with their
names). Each equality is about one function of one export at the pinned
`lean.h` and flags; other modules, another `lean.h` or other flags give other
exports, and the step checks those only when they are among the eight.

**The direct route.** For a helper that ccomp compiles as an internal
function the compiled program makes no external call, so the statement used
is that the compiled body produces every outcome that the helper's field in
the contract records grants the external of the Lean-side program. `allows
sem name sg K` says that `sem` allows at `name` and `sg` every outcome of `K`
in each symbol environment, and `under P K` is `K` at the arguments and
memory that satisfy `P`. `box_uint32_field_eq`, `is_error_field_eq`,
`ctor_set_field_eq` and `dec_ref_field_eq` prove that the fields
`contract_box_uint32`, `contract_io_result_is_error`, `contract_ctor_set` and
`contract_dec_ref` are `allows` of `box_uint32_out`, `is_error_field`,
`ctor_set_field` and `free_out`, and `fields_allowed` is their instance at
every semantics that meets `LeanRuntimeContracts`. `is_result_out_field`
proves that `is_result_out 1` implies `is_error_field`, and
`ctor_set_out_field` that `ctor_set_out` implies `ctor_set_field` at a block
that is not volatile. The direct lemmas are `is_error_direct`, `body_meets
function_entry2 (under obj_arg is_error_field)` for the body of
`lean_io_result_is_error`, and `ctor_set_direct`, `body_meets function_entry2
(under stored_repr (ctor_set_field se))` for the body of `lean_ctor_set` in
every symbol environment `se`; for `lean_box_uint32` and `lean_dec_ref`,
`box_uint32_meets` and `dec_ref_free_meets` are stated at their fields'
relations. None takes a premise on CompCert's Parameter
`external_functions_sem`, and no theorem of the file uses `ext_meets`. The
outcome-restriction route (`Internalize.int_body`) would need `ext_meets` at
each replaced helper: an upper bound on that Parameter at a name the compiled
program never calls, while the records bound it from below and do not imply
it.

**Preconditions stronger than the field, and what closes each gap.**

- `is_result_meets` needs the header word to load as an integer and the
  object not to wrap around the address space. At an object pointer `Vptr b
  Ptrofs.zero`, the pointer the allocation contracts return, the second
  holds, and the first is `hdr_init m b` (`obj_arg`): the 32-bit header word
  at offset 4 loads as an integer. `hdr_init_ctor_alloc`,
  `hdr_init_small_object_core` and `hdr_init_alloc_object` establish it from
  the outcomes of `contract_alloc_ctor`, `contract_alloc_small_object_core`
  and `contract_alloc_object`, and keep it at every other object.
  `set_rc_hdr`, `sub_rc_hdr`, `ctor_set_hdr`, `set_scalar_hdr` and
  `st_header_hdr` keep it across every outcome of the helpers that write into
  objects, and `free_hdr` at every object but the freed one;
  `is_error_field_out` is the implication to `is_result_out 1` under
  `obj_arg`.
- The header word of `contract_alloc_object` is `h << 16` for some `h`:
  `m_cs_sz` 0, and bytes 6 and 7 (`m_other`, `m_tag`) defined bytes of a
  value the field does not state. That is a modelling assumption about the
  external allocator. The real `lean_alloc_object` stores `m_cs_sz` as a
  32-bit word that keeps the two bytes at offset 6 of the `mi_malloc` block
  (`movzwl 0x6(%rax)`, `shl $0x10`, `mov` to offset 4), bytes the C program
  never wrote, which CompCert would model as `Undef` while the hardware gives
  some value; `lean_set_st_header` then stores the `m_tag` and `m_other`
  bitfields, and a CompCert bitfield store loads its 32-bit carrier as an
  integer (`Cop.store_bitfield`) and has no step when it does not. A field
  that left those bytes `Undef` would give `st_header_out` no outcome. The
  field is stated for sizes of at least the 8 bytes of a `lean_object`.
- `ctor_set_meets` needs the stored value to be a pointer or a boxed scalar
  (`ptr_val`; `stored_repr`): the body converts it to `lean_object *`, which
  CompCert's `sem_cast` defines on a 64-bit target for those values only.
  That is the value representation of the Lean side, a premise of
  `ctor_set_direct` at each call; `ctor_set_field_out` is the implication,
  and the field's premise that the block is not volatile is not used.
- `box_uint32_meets` and `dec_ref_free_meets` have no extra premise beyond,
  for the second, the outcomes of `contract_dec_ref_cold` for the external
  `lean_dec_ref_cold` that the compiled body calls, a lower bound in the
  records' direction.

Open: a relation between the two SimplLocals outputs. `HelperBodies.v` and
`HelperAlloc.v` are about the bodies after SimplLocals (`semantics2`), while
the Lean side's front-end classes are stated before it (`semantics1`), and
nothing here relates them.

### The internal `lean_run_main`

CompCert's external functions cannot call back into the program, so an
external `lean_run_main` cannot run the generated `main` inside
`Clight.semantics1`. `wrap_run_main p` (`LeanRuntimeContracts.v`) replaces
the declaration of the external `lean_run_main` by the internal forwarder
`run_main_forwarder`, which calls its first argument on the other two and
returns the result; `run_main_forwarder_type` proves that it has the type of
the external it replaces. The callback then runs in Clight as part of the
program, and no contract is assumed for `lean_run_main`. The binary must be
compiled from `wrap_run_main p`, with the forwarder emitted under a name of
its own so that the runtime's `lean_run_main` is not used. The pinned
runtime's `lean_run_main` does two things the forwarder does not: it reads the
thread stack size from the environment
(`lean::set_thread_stack_size_from_env`) and runs `main_fn` on a thread with
that stack (`lean::run_with_thread_stack`). These are the differences between
the wrapped program and the default Lean `main`.

### ExitSeven

The exported run of `LeanCodegen.EndToEnd.ExitSeven.Source` (`export.sh`,
below) runs `wrap_run_main` of its program with `contract_oracle` for its
three initializers. The run makes 25 external calls (the 24 of the outer run
without `lean_run_main`, and the `lean_alloc_ctor` and `lean_ctor_set` of the
callback), has the empty trace and returns 7. `Print Assumptions` of its four
theorems and of the theorems of `LeanRuntimeContracts.v` lists only Rocq's
standard-library axioms (`classic`, `functional_extensionality_dep`, the two
`ClassicalDedekindReals` decisions, `proof_irr`) and CompCert's own
parameters (`external_functions_sem`, `inline_assembly_sem`; for the Asm
theorem also the extracted compiler parameters and
`external_functions_properties`); none comes from these files. The model
theorems use no CompCert parameter.

### The extracted driver

`audit/compcert/binary.sh <Directory> <RocqModule> <Program> <Theorem>
[<LeanModule>]` compiles the program `<RocqModule>.<Program>` of a run file
with CompCert's own extracted compiler, links the result with the Lean
4.35.0 runtime, runs it and fails unless the exit code is the one the Asm
theorem `<RocqModule>.<Theorem>` states. The script reads that exit code from
the statement in Rocq (`BinaryExitCode.v`, written next to the extraction):
the statement must apply `Compiler.transf_clight_program` to
`<RocqModule>.<Program>`, and the code is `Int.unsigned r mod 256` for its
`Terminates t r`. For a module exported by `export.sh` they are
`LeanCodegenRun.leancodegen_run_program` and `leancodegen_asm_terminates` in
the export directory. The input of the compiler is the Rocq value that the
theorems name, not a C file:

1. `ProgramExtraction.v`, followed by `Require <RocqModule>.` and
   `Separate Extraction <RocqModule>.<Program>.`, extracts the program with
   the extraction directives of CompCert 3.18's `extraction/extraction.v`
   and `extractionMachdep.v` (without the three for `Cabs`, which the
   program does not use). Of the extracted modules, the script keeps the
   ones that the CompCert tree does not have (for an export
   `LeanCodegenProgram`, `LeanCodegenRun`, `LeanRuntimeContracts`); the
   others are the tree's own.
2. `AsmDriver.ml`, with `ProgramValue.ml` (`let program =
   <RocqModule>.<Program>`), is linked with every module of `ccomp` except
   `driver/Driver.cmx`. Like `Driver.compile_c_file`, it computes
   `Compiler.apply_partial (Compiler.transf_clight_program p)
   Asmexpand.expand_program` and prints the result with
   `PrintAsm.print_program`, with `ccomp`'s default options. The
   `transf_clight_program p = OK tp` of `leancodegen_asm_terminates` is
   therefore this run of the extracted function on the extracted value.
3. `gcc -m64 -c` (the `asm_options` of the tree's `compcert.ini`) assembles
   the output; `leanc` links it with `lean_inline_exports.c` and the object
   files of the modules that `<LeanModule>` imports, directly or not, from
   the source directories of the package (`LEAN_SOURCE_DIRS`, default
   `. tests`): the program calls their module initializers.

What the binary depends on beyond the Rocq proofs:

- **Extraction and OCaml.** Rocq's extraction of the compiler and of the
  program value, and `ocamlopt` 4.14.4.
- **CompCert's unverified OCaml.** The OCaml realizations of the
  compiler's `Parameter`s (`Allocation.regalloc` and the heuristics in the
  `Print Assumptions` list of the Asm theorem; their results are validated
  inside `transf_clight_program`), `Asmexpand.expand_program` (expansion of
  builtins and of the frame pseudo-instructions, after the verified pipeline)
  and the printer `PrintAsm`/`TargetPrinter`. These are part of every `ccomp`
  run.
- **The symbol table of the driver.** `ccomp` fills `C2C.decl_atom`
  (section, size, alignment, whether a symbol is defined here) from the C
  declarations; the driver fills it from the program: every internal
  function is in `.text`, every variable in `.data` (`.rodata` when it is
  read-only), with its size and alignment from `Ctypes.sizeof` and
  `Ctypes.alignof`, and external functions are not registered, so that the
  printer accesses them through the PLT. These entries change directives
  only, not instructions.
- **Three names.** Identifiers are printed as the strings they encode
  (the inverse of `lean_source_ident`, 21 bits per character), except
  that `prog_main` (`lean_codegen_process_entry`) is printed as `main`, so
  that the C start-up code calls it; the program's own `main` (the generated
  Lean `main`) as `lean_codegen_main`; and the forwarder `lean_run_main` of
  `wrap_run_main` as `lean_codegen_run_main`, so that the runtime's
  `lean_run_main` is not used. Asm refers to symbols by identifier, so an
  injective renaming does not change the program; the driver stops if two
  identifiers get the same name.
- **The start of the run.** The C start-up code calls `main` with `argc`
  and `argv`; `lean_codegen_process_entry` has no parameters, ignores them
  and calls the generated `main` with 0 and `NULL`, as the Clight run does.
  Its return value is the exit status.
- **Assembler, linker and runtime.** gcc's assembler, `leanc` and its
  linker, the Lean 4.35.0 runtime and libraries, and the object files of
  `LeanCodegen.Tactic.Codegen.Record`, `LeanCodegen.Tactic.Kernel` and their
  27 LeanCodegen imports, built by lake with Lean's C backend. Their module
  initializers, with `initialize_Init`, are the `inits` whose contract is
  `contract_module_initializer`, with its isolation assumption.
- **`lean_inline_exports.c`.** `lean_dec_ref`, `lean_alloc_ctor`,
  `lean_ctor_set`, `lean_box_uint32`, the 79 functions of `uint_functions`
  and `lean_io_result_is_error` are static inline in `lean.h`, so the runtime
  has no symbol for them. The file defines each one by calling the `lean.h`
  function, and is compiled with `cc -O2`. Their behaviour is assumed by the
  contracts above. A function of the header table whose Clight body the
  program carries (`headerBodies` under "Limits" below: `lean_uint32_add` for
  Twice, 15 functions for Arithmetic, 16 for Arithmetic64, 9 for
  ArithmeticUSize, 32 for ArithmeticNarrow) is defined by `program.o` too;
  `binary.sh` makes the definition of `lean_inline_exports.o` local
  (`objcopy --localize-symbol`), so the link has one global definition of
  the symbol and the program calls its own CompCert-compiled body.

**A `_Bool` result.** CompCert 3.18 on x86-64 does not normalize a result of
type `Xbool` after a call (`return_value_needs_normalization` in
`x86/Conventions1.v` is true only for the 8- and 16-bit integer types; the
aarch64 version includes `Xbool`), and Asm's external call puts the whole
32-bit value 0 or 1 in `RAX`. The x86-64 System V ABI defines only the low 8
bits of a `_Bool` result, and gcc compiles `bool f(...) { return
lean_io_result_is_error(r); }` to `sete %al`, which leaves the rest of `%eax`
as it was. A program compiled that way reads a nonzero `%eax` as an error,
returns from the module initializer before it sets the boxed constant, and
the final `lean_dec_ref` reads a NULL field (SIGSEGV).
`lean_inline_exports.c` therefore defines `lean_io_result_is_error` with
result type `unsigned int` (0 or 1 in all of `%eax`), which meets the
contract.

The problem arises for every `_Bool` function that another compiler compiled
and CompCert-compiled code calls. The C++ runtime defines 11 of them, the
out-of-line `lean.h` functions with a `bool` result: `lean_nat_big_eq`,
`lean_nat_big_le`, `lean_nat_big_lt`, `lean_int_big_eq`, `lean_int_big_le`,
`lean_int_big_lt`, `lean_int_big_nonneg`, `lean_string_eq_cold`,
`lean_string_lt`, `lean_sarray_eq_cold` and `lean_io_check_canceled_core`.
When `ccomp` compiles C that includes `lean.h`, the inline functions
`lean_nat_eq`, `lean_nat_le`, `lean_nat_lt` (and so the big-number branch of
`lean_nat_dec_eq`, `lean_nat_dec_le` and `lean_nat_dec_lt`), `lean_int_eq`,
`lean_int_le`, `lean_int_lt`, `lean_int_dec_nonneg`, `lean_string_eq`,
`lean_string_dec_lt` and `lean_sarray_eq` call them: compiled by `ccomp -O`,
`lean_nat_dec_eq` tests `cmpl $0, %eax` right after `call lean_nat_big_eq`.
The binaries of the extracted driver call none of them. CompCert compiles only the exported
program, whose `_Bool` header functions are `lean_io_result_is_error`, defined
here with an `unsigned int` result, and `lean_io_result_is_ok`, `lean_is_st`
and `lean_is_exclusive`, whose Clight bodies are in the program
(`transparentNames`, `internalNames` of `LeanCodegen/Runtime/Header`); the
generator names none of the 11. The other narrow results need no wrapper:
CompCert extends `uint8_t`, `int8_t`, `uint16_t` and `int16_t` results after
the call (`movzbl %al` after `call lean_uint32_dec_eq` in `program.s`), which
covers the 13 `uint8_t`, 2 `uint16_t`, 1 `int8_t` and 1 `int16_t` out-of-line
functions and the `uint8_t` and `uint16_t` definitions of this file. So the extracted driver
needs no patched `ccomp`; the fix in CompCert is to add `Xbool` to
`return_value_needs_normalization`.

`check_bool_results.py` checks this, and `binary.sh` runs it on `program.o`
and `program.s` of every binary. It fails if the out-of-line `lean.h`
functions with a result of fewer than 32 bits are not the 28 above (so that a
new one is classified), if a definition of `lean_inline_exports.c` has a
`_Bool` result or does not return `unsigned int`, `int` or `uint32_t` for a
`_Bool` `lean.h` function, if the generator's Lean sources name a `_Bool`
function that is out of line or neither defined here nor a Clight body, if an
object file calls a `_Bool` function that this file does not define, or if an
external call with a result of fewer than 32 bits in an assembly file is not
followed by the extension of that result. On an object compiled by
`ccomp -O` from calls of `lean_nat_dec_eq`, `lean_string_dec_lt` and
`lean_name_eq`, it reports `lean_nat_big_eq` and `lean_string_lt` and accepts
`lean_name_eq` (`uint8_t`).

Cost of `binary.sh` on four cores, with a CompCert 3.18 tree built from
scratch:

| Program | Time | Memory | Globals | Undefined symbols | Linked Lean modules | Exit code |
|---|---|---|---|---|---|---|
| ExitSeven exported | 11.2 s | 0.86 GB | 111 | 15 | 29 | 7 |
| Twice | 9.0 s | 0.72 GB | 109 | 12 | 0 | 42 |
| Arithmetic | 9.7 s | 0.77 GB | 124 | 12 | 0 | 250 |
| Arithmetic64 | 10.1 s | 0.77 GB | 125 | 12 | 0 | 250 |
| ArithmeticUSize | 10.1 s | 0.77 GB | 125 | 19 | 0 | 250 |
| ArithmeticNarrow | 12.8 s | 0.79 GB | 143 | 12 | 0 | 144 |

The undefined symbols are the initializers (ExitSeven: 3, Twice,
Arithmetic, Arithmetic64, ArithmeticUSize and ArithmeticNarrow:
`initialize_Init`) and runtime functions: those of the contracts, and
`lean_io_result_show_error`, which the runs do not call; `lean_run_main` is
the forwarder.

### The exporter

`lake exe certify --compcert [--package P] <Module> <Directory>`
(`run` in `LeanCodegenCertify/CompCert.lean`) exports any Lean module that
defines `main` and writes the Rocq files of a run for its program:

1. It elaborates the module, records `main` and its callees, and adds
   `main.codegen.exported` with the theorem `main.codegen.exported_eq :
   RocqExport.program? main.codegen.record = some main.codegen.exported`,
   where the value is computed by the interpreter and the equation is
   proved by kernel definitional equality (`addValueReusing`,
   `LeanCodegen/Tactic/Kernel.lean`); it prints the axioms of that theorem.
   `RocqExport.program?` (`LeanCodegen/EndToEnd/RocqExport.lean`) is the
   program of the lowering under `Config.lp64InlineClosure` with a header
   that declares the initializers of the imported modules
   (`RocqExport.importedInitializers?`), with the zero-argument wrapper
   `lean_codegen_process_entry` of `EntryAdapter.adaptProgram` as its entry.
   For ExitSeven it is the program the Lean theorems of
   `LeanCodegen.EndToEnd.ExitSeven` name (`ExitSeven.program?_eq`,
   `LeanCodegen/EndToEnd/ExitSevenRocq.lean`). It then adds
   `main.codegen.exported_offsetsInRange :
   Clight.ProgramInput.OffsetsInRange main.codegen.exported`, the instance at
   `main.codegen.exported_eq` of the general theorem
   `RocqExport.program?_offsetsInRange`
   (`LeanCodegen/EndToEnd/ExportOffsets.lean`): every `addressOf` initializer
   of the program has its offset in `[0, 2^64)`. It prints the axioms of that
   theorem too (`propext`, `Classical.choice`, `Quot.sound`).
2. `LeanCodegenProgram.v` is `RocqEncoding.renderBackendCertificateFile` of
   that value, the renderer of `ExitSeven.rocqFile?_eq`.
3. `LeanCodegenRun.v` defines `leancodegen_run_program := wrap_run_main
   LeanCodegenProgram.leancodegen_source_program` and `leancodegen_inits`,
   computes the run of `run_program_rec` with `contract_oracle` in at most
   100000 steps by `vm_compute` (its trace `leancodegen_trace`, exit code
   `leancodegen_result` and external calls are printed), and proves four
   theorems for that program from the general lemmas above:
   `leancodegen_clight_terminates` (`LeanRuntimeContracts
   external_functions_sem -> ModuleInitializerContracts leancodegen_inits
   external_functions_sem -> program_behaves (semantics1
   leancodegen_run_program) (Terminates leancodegen_trace
   leancodegen_result)`), `leancodegen_recorded_calls` (each recorded call is
   `CallSound`, a member of the model and `CallContracted`),
   `leancodegen_contracts_satisfiable` and `leancodegen_asm_terminates`
   (`forall tp`, the contracts and `transf_clight_program
   leancodegen_run_program = OK tp` give that behaviour for `Asm.semantics
   tp` and no other), then prints their `Print Assumptions`. If the run gets
   stuck (a call that no contract answers, or a step the interpreter cannot
   take) or does not end within the fuel, the file does not compile.

`audit/compcert/export.sh <Module> [<Directory>]` runs the exporter and
compiles both files with `ClightExec.v`, `DeterminateTermination.v` and
`LeanRuntimeContracts.v` (default directory `build/compcert/<Module>`):

```bash
COMPCERT_TREE=/path/to/CompCert audit/compcert/export.sh LeanCodegen.EndToEnd.ExitSeven.Source
COMPCERT_TREE=/path/to/CompCert audit/compcert/export.sh LeanCodegenTest.CompCert.Twice
COMPCERT_TREE=/path/to/CompCert audit/compcert/export.sh LeanCodegenTest.CompCert.Arithmetic
COMPCERT_TREE=/path/to/CompCert audit/compcert/export.sh LeanCodegenTest.CompCert.Arithmetic64
COMPCERT_TREE=/path/to/CompCert audit/compcert/export.sh LeanCodegenTest.CompCert.ArithmeticUSize
COMPCERT_TREE=/path/to/CompCert audit/compcert/export.sh LeanCodegenTest.CompCert.ArithmeticNarrow
```

Cost on four cores, with a CompCert 3.18 tree built from scratch:

| Module | Lean kernel check | `LeanCodegenProgram.v` | Run | Calls | `export.sh` |
| --- | --- | --- | --- | --- | --- |
| `LeanCodegen.EndToEnd.ExitSeven.Source` | 21.2 s | 6227430 bytes | `E0`, 7 | 25 | 61 s, 4.7 GB |
| `LeanCodegenTest.CompCert.Twice` | 17.8 s | 5701752 bytes | `E0`, 42 | 18 | 63 s, 3.9 GB |
| `LeanCodegenTest.CompCert.Arithmetic` | 29.3 s | 7272719 bytes | `E0`, 250 | 18 | 71 s, 4.9 GB |
| `LeanCodegenTest.CompCert.Arithmetic64` | 30.2 s | 7309437 bytes | `E0`, 250 | 18 | 73 s, 4.9 GB |
| `LeanCodegenTest.CompCert.ArithmeticUSize` | 20.2 s | 7344333 bytes | `E0`, 250 | 34 | 61 s, 4.9 GB |
| `LeanCodegenTest.CompCert.ArithmeticNarrow` | 31.3 s | 9111841 bytes | `E0`, 144 | 18 | 75 s, 6.2 GB |

For ExitSeven, `LeanCodegenProgram.v` is byte-identical to the file of
`ExitSeven.rocqFile?`. The axioms of `main.codegen.exported_eq` are
`propext`, `Classical.choice` and `Quot.sound`; `Print Assumptions` of the
four Rocq theorems lists the axioms named for ExitSeven above.

Limits:

- **Runtime functions.** A run succeeds only if every external call it
  makes is one of the 91 functions of `LeanRuntimeContracts`
  (`lean_runtime_names`) or a module initializer of the imports. A module
  whose imports use no `Lean` module calls `lean_initialize_runtime_module`
  (contract `contract_initialize_runtime_module`). The generated C of
  `twice` calls `lean_uint32_add`, that of `mix` and `order` of
  `LeanCodegenTest.CompCert.Arithmetic` all 15 functions of
  `uint32_functions`, that of `LeanCodegenTest.CompCert.Arithmetic64` with
  its `main` all 16 of `uint64_functions`, that of
  `LeanCodegenTest.CompCert.ArithmeticUSize` with its `main` all 16 of
  `usize_functions`, and that of `LeanCodegenTest.CompCert.ArithmeticNarrow`
  with its `main` all of `uint8_functions` and `uint16_functions` but
  `lean_uint8_dec_eq`. The lowering defines each function of the table
  `EmitC.UIntHeaderClight.definitions`
  (`LeanCodegen/Runtime/Header/Inline/UIntDefinitions.lean`) that a unit
  declares and does not define as an internal Clight function of the unit
  (`headerBodies` in `lowerTranslationUnit`,
  `LeanCodegen/ToClight/Function.lean`), so these functions are internal and
  their contracts are not used for these programs. The table has a row for
  all 16 functions of `usize_functions`; their contracts are those of a
  64-bit `size_t`. `lean_uint8_dec_eq`, which `order8` does
  not call, has a table body too: the header of the export
  (`Config.lp64InlineClosure`) does not define it, and the lowering adds its
  body to a unit that calls it, so `lake exe certify --compcert` exports a
  program that compares two `UInt8` with `==`
  (`LeanCodegenTest.CompCert.UnresolvedHeaderCallee`,
  `program?_main_isSome`). The lowering adds no body for
  `lean_usize_to_nat`, the one function of `headerFunctionNames`, which every
  header build defines, and lowers its prototype to no external function;
  `RocqExport.assembled?` checks `Program.unresolvedHeaderCallees`, so a
  program whose header does not define a function of that list is not
  exported. Other `lean.h` functions that the lowering keeps external
  (`lean_uint32_log2`, the conversions to `Float`) need a contract each; a
  width is one more table like `uint64_functions` in `uint_functions`, with a
  constructor of `uint_function` for each new shape and a contract field for
  each constructor.
- **Once cells.** Lean 4.35 extracts closed terms of `main` into once cells
  (`lean_uint32_once` and its siblings), runtime functions that call back
  into the program; the contracts do not model them.
  `LeanCodegenTest.CompCert.Twice` and `LeanCodegenTest.CompCert.Arithmetic`
  set `compiler.extract_closed false`.
- **The binary.** `binary.sh` (section "The extracted driver") compiles
  `leancodegen_run_program` of an export directory, links and runs it, and
  compares its exit code with the one it reads from the statement of
  `leancodegen_asm_terminates`. The steps between that statement and the
  process (the driver's changes, the assembler, the linker, the runtime and
  `lean_inline_exports.c`) are the trusted ones listed there. For Twice:
  `audit/compcert/binary.sh build/compcert/LeanCodegenTest.CompCert.Twice
  LeanCodegenRun leancodegen_run_program leancodegen_asm_terminates
  LeanCodegenTest.CompCert.Twice` runs a binary that exits with 42.

### The store setters

`HelperSetters.v` proves the bodies of the nine store setters of `lean.h`
that the generated runtime calls besides `lean_ctor_set`: the six scalar
setters `lean_ctor_set_float`, `_float32`, `_uint8`, `_uint16`, `_uint32` and
`_uint64`, `lean_ctor_set_usize`, `lean_ctor_set_tag` and `lean_closure_set`
(static inline, asserts off; each body is one Clight assignment). It holds the
record `setter` and the list `lean_setters`, at which
`audit/bridge/compose/ContractEntry.v` states `setter_table`, and proves one
theorem for the family, `setter_meets`: for every setter `s` of
`lean_setters`, its body `setter_fn s` (the form that
`SimplLocals.transf_function` gives it, computed from the record) meets
`setter_out s` under `function_entry2`: at every object `Vptr b o`, index `i`
and value `x` of the parameter type, the call returns `Vundef` with no event
in exactly the memory of the Clight `assign_loc` of `x` at the setter's type,
bit field and offset. The value premise is `val_casted`, a narrowing that
every Clight call supplies, since the call casts each argument to its
parameter type and a cast's result is normalized at its target
(`Cop.cast_val_is_casted`); outside that domain the body need not fail:
`Vint (Int.repr 256)` casts to 0 at `unsigned char`. The other premises are
distinct identifiers, `lean.h`'s composites (`obj_layout`, `closure_layout`)
and the callees `lean_ctor_obj_cptr` and `lean_to_closure` with the outcomes
`HelperBodies.v` proves of their bodies (`objs_out`, `same_out`); it holds in
every global environment and at every debug wrapper with `debug_ok`.

- `setters_meet_at` carries it over `SimplLocals.transf_program`: at every
  program `p` and every list of functions of `p` that the computable check
  `export_ok` pairs with `lean_setters` (the function is at its symbol and
  equals `setter_fn s` after SimplLocals, with distinct identifiers), each of
  them after SimplLocals is at its symbol in `tp` and meets `setter_out` of
  its setter there, given `p`'s composites and callees.
- `setters_ok` is the setter check as one boolean. `setters_ok_sound` gives
  the premises of `setters_meet_at` wherever the check is true.
  `setters_ok_meet` and `setters_ok_includes` then give, at every program
  after SimplLocals that passes the check, the nine bodies at their symbols,
  each meeting `setter_out` and running from its call to its return through
  its body (`setter_runs`, by `setter_body_includes`).
- `setter_call_casted` (with `eval_exprlist_casted`) shows that every call of
  a setter at its prototype passes a value of the parameter type, so the
  narrowing of `setter_table` to such values costs no call.
  `setter_name_inj` says the nine names are distinct.

No export of `helper_exports.sh` calls a setter, so
`audit/bridge/compose/run.sh`'s HelperSetters block (before
`ContractEntry.v`, which Requires the file) writes `Setters.c`, one call of
each of the nine, exports it with ccomp-cert at `helper_exports.sh`'s pinned
flags against the same patched `lean.h`, and generates `CheckSetters.v`:
`setters_export_meet` is `setters_meet_at` at that export, every premise
proved by evaluation (`vm_compute`, in both cases of `Compopts.debug`), so
the nine instances are the exported bodies, with no premise left;
`setters_export_ok` evaluates the check to `true`, and `setters_export_runs`
states the nine runs, with no premise. The block checks the 28 theorems of
the two files in fail mode against
`audit/bridge/compose/trusted-assumptions.txt`. Scope: `setter_meets` is
every setter of the nine; `setters_meet_at` is every program whose functions
pass `export_ok`; `setters_export_meet` is the nine at one program, the
export of `Setters.c` at the pinned flags.

`ContractEntry.setter_table_meets` (`audit/bridge/compose/ContractEntry.v`)
covers every setter and every function that runs. `setters_ok_table` covers
every program after SimplLocals that passes the check. Both prove that the
bodies have every outcome of `ContractEntry.setter_table`, in the
`Internalize.body_meets` form under `function_entry2`.
`CheckSetterTable.setters_export_table`, generated by run.sh's ContractEntry
block, is the instance at the export: one program, no premise.

The nine setters have no external contract. An external form would bound
CompCert's Parameter `external_functions_sem` from below and could not be
proved. `runtime_table_allows` gives each outcome of `runtime_table` as a
setter's Clight assignment or an outcome of `sem`, and
`audit/bridge/compose/SetterMain.v`'s `main_runs_terminates_setters` runs the
nine as their bodies before SimplLocals (`HelperSetters1.setter_runs1`,
below) in `semantics1` of a program `cq'` with them internal
(`setters_internal cq cq'`, shown only at ccomp-cert's export pair,
`setters_internal_export`, not at any translation). That run matches Lean's
memory only up to a memory injection, because under `function_entry1` each
body allocates its parameters, so every other external call needs
`ec_mem_inject`: the premises `SetterInject.es_inject external_functions_sem`
and `es_inject inline_assembly_sem` (`audit/bridge/compose/SetterInject.v`,
the `ec_mem_inject` and `ec_valid_block` clauses at every name and signature;
satisfiable, `es_inject_exists`) take the place of an axiom; run.sh checks
the theorem against `audit/bridge/compose/trusted-assumptions.txt`. The
internalization at `semantics2` (`Internalize.ion_body`) is not a route: its
body premise is `setter_table_meets`, but its external premise
`ext_meets_on` is an upper bound on the same Parameter.

`HelperSetters1.v` states the runs of the nine setters in every global
environment under `function_entry1`, ccomp's semantics before SimplLocals,
where the entry puts each parameter in a fresh block of memory and the return
frees it. `setter_runs1` is the run of a body from the call, at every value of
the parameter type, to `Returnstate Vundef` with no event, into a memory that
agrees with the memory of the Clight assignment on every block of the memory
at the call (`Mem.unchanged_on`). `setter1_runs` proves it for every setter of
`lean_setters`, given `lean.h`'s composites and the runs of the callees.
`setter1_inject` carries every memory injection into the assignment's memory
over to the setter's memory. `setters_run1` is `setter1_runs` with the callees
`lean_ctor_obj_cptr`, `lean_to_ctor` and `lean_to_closure` at their symbols,
with no premise about their runs. `setters1_ok` checks these bodies at a
program before SimplLocals (the functions at the nine symbols and at the
three callees, `lean.h`'s composites, distinct identifiers), and
`setters1_ok_runs` is `setters_run1` in `globalenv p` wherever the check is
true; the generated `CheckSetters1.v` evaluates it to true at ccomp-cert's
Clight export of `Setters.c` at `helper_exports.sh`'s pinned flags, without
`-g` (`setters_export1_ok`), so `setters_export_run1` states the nine runs in
that export's global environment with no premise (one program; with `-g` the
bodies carry `__builtin_debug` statements and that export is not checked).
`audit/bridge/compose/run.sh`'s HelperSetters1 block checks the file's 41
theorems and the two of `CheckSetters1.v` in fail mode against
`audit/bridge/compose/trusted-assumptions.txt` (43 in all, a count the block
pins). `SetterMain.setters_internal` (`audit/bridge/compose/SetterMain.v`)
asks for `setter_runs1` at each of the nine, and `setters_internal_export`
has them at the export from `setters_export_run1`.

### The unsigned arithmetic helpers

`HelperArith.v` treats `lean.h`'s unsigned arithmetic helpers as one family.
Lean 4.35's `lean.h` has 135 `static inline` helpers named `lean_uint8_*`,
`lean_uint16_*`, `lean_uint32_*`, `lean_uint64_*` and `lean_usize_*`. 95 of
them are the family: the 15 operations `add`, `sub`, `mul`, `div`, `mod`,
`land`, `lor`, `xor`, `shift_left`, `shift_right`, `complement`, `neg`,
`dec_eq`, `dec_lt` and `dec_le` at each of the five widths, and the 20
conversions of each width to the four others. `arith_fn` is the body ccomp
3.18 exports for each of them, as one Rocq function of the width, the
operation, ccomp's identifiers and the debug wrapper. 79 of the 95 have a
contract in `LeanRuntimeContracts.uint_functions`: the 75 operations and the
conversions `to_uint32` of `uint8`, `uint16`, `uint64` and `usize`.
`arith_meets` is one theorem for all 79. For every width and operation with a
contract, every choice of identifiers with the distinctness of
`arith_distinct`, every global environment and every debug wrapper with
`debug_ok`, it proves `body_meets function_entry2 (arith_out w o f) (arith_fn
w o a b t) ge`: from arguments of the parameter types, the call runs to the
return of the contract's value, with no event and the memory unchanged.
`arith_out` is the outcome that `LeanRuntimeContracts.contract_answer`
computes. The proof has three parts:

- one entry lemma, `arith_enter`, over the parameter list of one or two
  parameters;
- one tactic, `body_ok`, for the return;
- one tactic per machine-integer size, `divmod32` and `divmod64`, for the
  divisor test of `div` and `mod`.

`arith_allows` is the allows form.

Not covered:

- the 16 conversions of the family without a contract (they have a body in
  `arith_fn` and only `arith_enter`);
- the 40 helpers of those names outside the family (`to_nat`, `of_nat`,
  `log2`, the float conversions and the others the file's header lists).

The checks:

- `audit/bridge/compose/run.sh`'s helper compile block compiles the file and
  checks its 35 theorems in fail mode.
- `helper_exports.py`'s `BODIES` lists the 79 helpers as `arith_fn` at
  ccomp's identifiers. `EXPECTED` stays `(26, 168, 26, 168)`, because the
  eight exports call no helper of the family.
- At the certify rows, `helper_exports.sh --rows` (the last block that
  `audit/bridge/compose/run.sh` runs, through
  `audit/bridge/compose/certify-rows.sh`) writes `Arith<S>Wrap.v` for each
  row whose export calls a helper of the family (`helper_exports.py`'s
  `write_arith`). Its theorem `arith_export` is `arith_meets` at each such
  helper of the export after SimplLocals. The premises are discharged at the
  export: the contract by `reflexivity`, `arith_distinct` by computation, and
  `debug_ok` by `HelperExports.debug_ok_simpl`.
- The vacuity check is `Check<S>Wrap.v`'s export equality. At the row of
  `LeanCodegen.EndToEnd.Examples.addOne`, which calls `lean_uint32_add`,
  `export_lean_uint32_add` proves `SimplLocals.transf_function
  f_lean_uint32_add = OK (arith_fn SimplLocals.add_debug_params U32 Aadd _a1
  _a2 1%positive)` by `vm_compute`, so the body the theorem is about is
  ccomp's body. That row reports "19 lean.h helpers, 19 with a body in
  HelperBodies.v, HelperAlloc.v or HelperArith.v", and its theorems and
  `ArithCertify4_addOneWrap.arith_export` (7 assumptions) are checked in fail
  mode, with 0 assumptions outside the list.
- The block is in fail mode: a row that fails or is not reached fails the
  compose run.

`arith_meets` covers every program and every call of the 79 helpers, through
their contract. `arith_export` covers one program per row (at the addOne row,
addOne's export).

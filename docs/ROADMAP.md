# Roadmap

See the [toolchain specifications](TOOLCHAIN.md) and [issue log](ISSUES.md)
for the Lean and Lake checks.

The goal is a verified compiler for Lean. For every program in a specified source
language, successful compilation should preserve its observable behavior on every
valid input. For a total function, that includes termination and the value returned.
A compiler can reject unsupported programs. The language it covers must be explicit.

CertiLean currently checks individual compilations. A compiler IR → C proof starts at impure
LCNF, after erasure, optimization and reference counting. A Lean source → C proof connects
the Lean definition to Clight for the inputs and runtime in its statement. We still
need a general proof from Lean source to impure LCNF, coverage of the runtime operations used by
the program, and a checked back end for the same entry. The
[trust inventory](TRUST.md) records the remaining assumptions.

See the [project verification plan](PROOF_PLAN.md) for the proposed order of work,
the [checked contract experiment](../tests/CertiLeanTest/Source/SourceBridge.lean)
and how to test each rule on an unrelated package.

## Track 1. Down to assembly, for more programs

[`CertiLean.computes`](../packages/Asm/CertiLeanAsm/Computes.lean) uses a closed Clight return proof
(`Returns`) for every encoded argument and an integer result of at most 32 bits. For each entry,
the proof also needs the entry and initial-state checks, translation and a successful CompCert4Lean
compilation. [The assembly package](../packages/Asm/README.md) proves Clight agreement (H1) for closed runs
and carries the result to the x86-64 assembly model.

1. **External calls.** H1 is stated for programs without external calls. Extend it to a runtime interface that has
   them, starting with `malloc` and `free`: if `State.malloc` (or `State.mallocFree`) succeeds at agreeing memories,
   CompCert4Lean's `EF_malloc` (or `EF_free`) succeeds with the empty trace, at memories that still agree. Then the
   `builtin` and `externalFunction` cases of the step simulation. *Done when* a form of `computes` holds at a
   function whose code allocates a Lean object.
2. **Object arguments and results.** The assembly proofs cover scalar arguments and results that are scalars,
   tagged `Nat`s or values of a type with one value. The rest needs Lean source → C proofs beyond scalars
   (Track 2) and a statement of what the assembly's result represents. *Done when* `computes` holds at a
   function with an object argument, a product for example.
3. **64-bit results.** [`Wide.Reports.read`](../packages/Asm/CertiLeanAsm/Wide.lean) recovers all 64 bits of a
   `UInt64`, `USize` or tagged `Nat` word from two checked assembly entries. Both make the same call.
   The next step is to recover both halves from a single execution.
4. **The premises at every checked entry.** `computesEvery` proves all the premises but the compile equation at every
   argument of a function with a `computes` instance. That they hold at every checked entry isn't proved.
5. **A compile equation for every argument.** Per program it's done: `entry_witness` and `computes_witness` prove
   the compile equation by running CompCert4Lean's compiler in the kernel (`compiled`, at the configuration and
   oracles of the certificate), so `behaves` and `computes` hold there with no premise at all. `every`, the form at
   every argument, still takes the compile equation as a premise at each argument.
6. **More of Init and Std.** The corpus (declared in `packages/Asm/scripts/corpus.tsv`; `scripts/corpus.py` generates its
   modules and `corpus.md`) is a separate sample. Cover the cold call
   to `lean_obj_once_cold` on the `.night` path and restore its witness.
7. **A checked entry for Meta’s Lean CompCert.** Use the [optional Meta route](../packages/MetaAsm/README.md)
   on a closed scalar call. Prove agreement with the exact C entry and supply a checked compilation
   in [`Entry.closed`](../packages/MetaAsm/CertiLeanMeta/Decision.lean). Check that `certified_decide +complete`
   produces a proof using only Lean’s standard axioms.

Building the package needs CompCert4Lean from its authors; [packages/Asm/README.md](../packages/Asm/README.md) and
[packages/Asm/PORTING.md](../packages/Asm/PORTING.md) say how.

## Track 2. More of what Lean’s compiler emits

[Coverage](COVERAGE.md) counts each function once. A report can list several
claims for that function. Start with the principal claim and check its premises.

### Counted calls

The [counted route](../CertiLean/Tactic/Certify/Counted/Route.lean) checks mutually
recursive functions with reference counts, joins, case splits, calls and in-place updates.
[RouteWitness.check](../CertiLean/Contract/Route/Check.lean) checks each body.
The route handles fresh constructors with consecutive scalar and machine-word stores.
It also handles heap unboxing of 64-bit words and floats, byte array pushes and slice
copies, UTF-8 conversion, string writes and IP address conversions. Each runtime call
has a [domain](TRUST.md). For example, array mark propagation covers two unmarked arrays,
even when both pointers refer to the same array.

- **Closures.** A partial application can build a closure. A call can supply all its
  remaining arguments. Extend the call rule to fewer arguments. Check that the result
  is a closure with the right saved arguments, then apply it in a second call.
- **Shared inputs.** [Held heaps](TRUST.md#what-a-held-heap-guarantees) let a caller
  supply shared objects without rebuilding the heap. This secondary claim keeps its
  layout and call premises. Extend it to byte writers and check the capacity and release
  conditions of [the byte area](../CertiLean/Contract/Byte/Area.lean) on a shared buffer.
- **Array marks.** Cover a marked source in `lean_array_propagate_mark`. Include the
  runtime path that panics on a shared, marked array when the environment requests it.
- **Runtime calls.** A lookup may give a different answer each time. [A repeated lookup](../tests/CertiLeanTest/Certify/CountedAnswers.lean)
  keeps both results. Extend the proof to a caller that releases one result on each
  branch and returns the other.
- **Join points on the validator routes.** The counted route already handles joins.
  Extend the other validators until the [coverage inventory](../tests/CertiLeanTest/Coverage/Inventory.lean)
  can require validator proofs for both `jp` and `jmp`.

### Initializers and entry states

[Tree arguments](../CertiLean/EndToEnd/Closing/Counted/Trees.lean) build objects from
the program’s initial memory. [Typed layouts](../CertiLean/EndToEnd/Closing/TypedLayout.lean)
build outer constructors from the compiler’s layouts. Forwarding wrappers derive count
bounds from [the roots they pass on](../CertiLean/EndToEnd/Closing/Closure/ForwardRoots.lean).

- **Once cells.** `refines_initial_cells` covers direct constant assignments and cell
  initialization, including linked constants. Where the checker cannot establish
  termination, the report keeps `initializersRun`. Check a branching initializer with
  projections and decrements at the default limits. The report must discharge the
  initializer premise without adding a caller premise.
- **Publication.** The [persistence walk](../CertiLean/Simulation/Concrete/Body/Once/Mark.lean)
  follows references when publishing a value. Check construction from multiple earlier
  cells, including an array push, then read the published result in the same memory.
- **Entry counts.** Discharge `CountsReady` from an actual construction of the caller’s
  heap. Check the counts before the first decrement and after each possible release.

### Closed decisions

[Checked replay](COVERAGE.md#decision-procedures) follows one executed path of a
closed program. Extend closure replay to an application with arguments left over.
Check both calls and the intermediate closure release. Require a proof with
`certified_decide (share := 0)` so a direct reduction cannot hide a missing C step.

### From definitions to results

Reuse the Level 1 proof. For a call-free scalar function,
[`totalCorrect_of_refines_denote`](../CertiLean/EndToEnd/Certify/Total.lean) already turns
refinement and an equation for the optimized body into a Level 2 proof. Extend that pattern
to families of functions.

The [CertiRocq pipeline](https://github.com/CertiRocq/certirocq/wiki/The-CertiRocq-pipeline)
composes correctness proofs across transformations. In CertiLean we can share
a proof across compilations by checking the preconditions of a rule against
the recorded function. For instance, the [state rule](../CertiLean/Tactic/Certify/Total/State.lean)
checks the argument projection and the final token separately.

1. Group the remaining reports by `totalReason`. Start with mismatches between Lean parameters
   and compiled arguments. Prove how erasure, specialization and unboxing map the inputs.
   Require a proof for every omitted argument that can affect the result.
2. Prove once how a call uses an existing callee theorem. Check the representation of inputs,
   returned objects and the memory the caller keeps. Reuse the proof across callers.
3. For each group of mutually recursive functions, prove the loop invariant and termination
   together. For callbacks, state exactly what the caller must prove.
4. Recount only functions with a kernel-checked result for the original definition. Keep
   opaque calls without a source equation separate. A terminating execution on one input
   cannot supply that equation.

- **State.** Move from immediate results with a preserved token to two calls
  sharing a reference. Relate the intermediate heaps and show that the second
  call observes the first write. Keep success and failure paths separate.
- **Heap results.** The [tagged result rule](../CertiLean/Tactic/Certify/Total/NatParam.lean)
  recovers a value from its numeric payload. The [retained input rule](../CertiLean/Tactic/Certify/Retained.lean)
  handles identities and projections on supported heap images. Reuse the existing
  [pair proof](../tests/CertiLeanTest/Certify/TotalWrap.lean) for a product returned
  through a wrapper with erased parameters. Check both fields and their counts.
- **Large numbers.** Runtime contracts interpret big integers through `MpzGhost`.
  Prove the representation of a large input and a newly allocated result against
  the limb storage used by the runtime.
- **Compiler replacements.** Use an equality proof between an `@[implemented_by]`
  definition and its replacement. Reject an unrelated equation.
- **Mutual types.** Copy a whole mutual inductive block into the certification
  environment and prove a Lean source → C result for a function on the block.
- **Large bodies.** [The size check](../CertiLean/Tactic/Certify/Size.lean) limits
  a path to 700 lets. Reduce the cost of the checks enough to record
  [`sum700`](../tests/CertiLeanTest/Certify/Size.lean) within the existing resource limits.
- **Other packages.** Document a run of `certify --package` on another Lake package.
  Check that the package name in emitted C agrees with Lake’s own build.

## Track 3. A smaller trusted base

[docs/TRUST.md](TRUST.md) lists what no proof checks, with the reason for each item. Each of these would shrink it.

- **The transcription of CompCert 3.18.** H1 relates closed runs to the assembly
  package’s Clight model. Extend the agreement proof to programs with runtime calls
  as described in Track 1.
- **A second checker.** Re-check every declaration of the library and of the package with a checker other than Lean's
  own kernel (Lean4Lean, for example).
- **The semantics of impure LCNF.** Run an evaluator proved sound for our semantics on recorded
  bodies and compare with what the compiled Lean function returns, in tests with `#guard`.
- **The lowering to Clight.** The [emitted C forms](../packages/Asm/CertiLeanAsm/FrontEnd/Emitted.lean)
  check the printed function section and read 27 `lean.h` bodies from a verbatim excerpt. They use
  CompCert4Lean's `transf_c_program` with a trusted C reader and elaborator. Extend the excerpt to
  helpers such as `once` reads and cover the entry wrapper, external declarations, globals and types
  still supplied by `ToClight`. Reconcile local names when two blocks declare the same name. The
  elaborator renames the second declaration while `ToClight` gives both one variable.
- **The emitter.** Certify compares our emitter's text with Lean's at run time. A theorem that our emitter's
  text equals `emitCForDecls`'s for every declaration list it accepts would replace the comparison.
- **The runtime contracts.** A scripted check of each relation against Lean 4.37.0's runtime (running the real
  `libleanrt` function on generated inputs), or a proof against a tested model.
- **certify's own computations.** Write every certified claim as a Lean file that restates the theorem at its reported
  level and scope, and have a fresh process check it.
- **Untrusted modules.** Check the certificates in a process that never ran the module's code.

## Track 4. Housekeeping

[The layer check](LAYERS.md) verifies that `import CertiLean` reaches every library module.
Run `python3 -I scripts/layers.py` after moving or adding a file.

- **Axioms of the tests' own theorems.** Review the `#print axioms` lines under `tests/`.
  Guard any bare ones with `#guard_msgs` or replace them with `#assert_axioms`.

## Good first tasks

- **Guard the tests' bare `#print axioms` lines** (Track 4).
- **Reproduce the census totals** and check the report selection (Track 2).
- **certify on modules from other packages** (Track 2).
- **`malloc` and `free` as external calls** (Track 1, item 1): two forward theorems with clear statements.

To claim one, or to ask about anything here, open an issue on GitHub.

# Roadmap

The goal is a verified compiler for Lean. For every program in a specified source
language, successful compilation should preserve its observable behavior on every
valid input. For a total function, that includes termination and the value returned.
A compiler can reject unsupported programs. The language it covers must be explicit.

CertiLean currently checks individual compilations. A level 1 proof starts at impure
LCNF, after erasure, optimization and reference counting. A level 3 proof connects
the Lean definition to Clight for the inputs and runtime in its statement. We still
need a general proof from Lean source to impure LCNF, coverage of the runtime operations used by
the program, and a checked back end for the same entry. The
[trust inventory](TRUST.md) records the remaining assumptions.

## Track 1: down to assembly, for more programs

[`CertiLean.computes`](../Asm/CertiLeanAsm/Computes.lean) uses a closed Clight return proof
(`Returns`) for every encoded argument and an integer result of at most 32 bits. For each entry,
the proof also needs the entry and initial-state checks, translation and a successful CompCert4Lean
compilation. [The assembly package](../Asm/README.md) proves Clight agreement (H1) for closed runs
and carries the result to the x86-64 assembly model.

1. **External calls.** H1 is stated for programs without external calls. Extend it to a runtime interface that has
   them, starting with `malloc` and `free`: if `State.malloc` (or `State.mallocFree`) succeeds at agreeing memories,
   CompCert4Lean's `EF_malloc` (or `EF_free`) succeeds with the empty trace, at memories that still agree. Then the
   `builtin` and `externalFunction` cases of the step simulation. *Done when* a form of `computes` holds at a
   function whose code allocates a Lean object.
2. **Object arguments and results.** `computes` covers scalar arguments, and results that are scalars, small `Nat`s
   (the low 32 bits of the tagged word) or values of a type with one value. The rest needs level (3) beyond scalars
   (Track 2) and a statement of what the assembly's result represents. *Done when* `computes` holds at a
   function with an object argument, a product for example.
3. **64-bit results.** The entry `main` returns an `int`, so at a `UInt64` or `USize` result the assembly returns the
   low 32 bits (`computes_uint64`, `computes_usize`). *Done when* a statement gives all 64 bits, for example through
   an entry that returns both halves.
4. **The premises at every checked entry.** `computesEvery` proves all the premises but the compile equation at every
   argument of a function with a `computes` instance. That they hold at every checked entry isn't proved.
5. **A compile equation for every argument.** Per program it's done: `entry_witness` and `computes_witness` prove
   the compile equation by running CompCert4Lean's compiler in the kernel (`compiled`, at the configuration and
   oracles of the certificate), so `behaves` and `computes` hold there with no premise at all. `every`, the form at
   every argument, still takes the compile equation as a premise at each argument.
6. **More of Init and Std.** The corpus (declared in `Asm/scripts/corpus.tsv`; `scripts/corpus.py` generates its
   modules and `corpus.md`) is a separate sample. [Asm/README.md](../Asm/README.md) records 248 assembly
   examples at the baseline and 246 retained targets in 4.37 source. Cover the cold call
   to `lean_obj_once_cold` on the `.night` path and restore its witness.

Building the package needs CompCert4Lean from its authors; [Asm/README.md](../Asm/README.md) and
[Asm/PORTING.md](../Asm/PORTING.md) say how.

## Track 2: more of what Lean's compiler emits

The [December 19 check](COVERAGE.md) found 4,068 green entries (1,459 with additional memory premises), 1,689 amber, 5,564 red and 396 without a matching result.
Start with the functions that share one premise or one set of blocker classes. Check the resulting verdicts
with `lake exe certify --json --blockers <Module>`. A blocker is a diagnostic for the module route and a
single class can cover several calls.

- **Reference counting.** The [increment validator](../CertiLean/Passes/CoalesceRC/Increments.lean)
  checks that the pass output matches a proved transformation. It combines increments of a local
  within runs in case arms and recursive join bodies, even when other locals alias it.
  [The transfer rules](../CertiLean/EndToEnd/Closing/CoalesceRC.lean) carry a Clight refinement
  back through a module of mutually recursive callees. A [separate rule](../CertiLean/Passes/CoalesceRC/Release.lean)
  combines increments across a release when the retained object has room for the sum.
  Known-layout releases also require distinct parent and child addresses. Automating those
  checks, moving increments across calls and merging decrements remain open.
- **A census.** [The script](../audit/corpus/census.py) recounts the published pages and summarizes raw
  reports separately. Publish the per-module reports and the inclusion rules so the selection can also be audited.
- **Calls into other modules.** The tests in `tests/CertiLeanTest/Certify/LinkImportCall.lean` prove the
  imported call of `tagByte` and check its target. `certilean callTag with_imports` checks the caller with
  a recompiled `tagByte`. To check the original file with plain `certilean callTag`, integrate the
  external call into the body validator and search.
  [`moduleCallRefinesAt_of_members`](../CertiLean/EndToEnd/Closing/Module.lean) certifies a caller from the
  refinements of its callees. On `Init.Data.List.Basic`, `Init.Data.Array.Basic`, `Std.Data.DTreeMap.Basic`
  and `Std.Data.ExtDTreeMap.Basic` (Dec 20), 141 of the 418 red functions are a single call of a `_redArg`
  helper (56) or of another module's function (85). Every one of their 56 helpers and 51 of their 52 imported
  callees has a nonpersistent increment or decrement, and the last builds a closure, so none of them has the
  refinement at the dispatcher, whose claim fixes no count of a non-constructor object.
  [`moduleCountedRefinesWith_of_members`](../CertiLean/EndToEnd/Closing/Counted.lean) certifies a caller
  with the counts from callees that have counted bodies or come with their counted refinement under the
  closed calls of the caller's module. None of these callees has a counted certificate yet. 25 of the 85
  callers (the `!` operations) now link with the closed terms that their callee's module keeps private, and
  stop at their callee, whose body applies the comparison closure and panics.
- **Arithmetic and other externs.** `NatArith.lean` and `IntArith.lean` now certify `mulOf` on naturals and
  `negOf` on integers under runtime contracts. Extend the coverage of external calls and prove the
  remaining runtime contracts. Check the scope reported for callers that combine arithmetic with once reads.
  The contract route at the reads of the `Array` table takes every registry extern (comparisons and the
  `ofNat`, `ofInt` and `ofBitVec` conversions) and the header rows together with the table
  ([ContractArrayTable](../tests/CertiLeanTest/Certify/ContractArrayTable.lean)). The table also takes the
  comparisons of string slices (`memcmpStr`, `memcmpStrLt` and `memcmpStrCompare`, at the contracts of
  `lean_string_memcmp` and its siblings) and the opaque externs `String.Internal.length`, `.get`, `.next`,
  `.atEnd`, `.getUTF8Byte` and `.extract`, which share the C functions and the steps of `String.length`,
  `String.Pos.Raw.get`, `String.Pos.Raw.next`, `String.Pos.Raw.atEnd`, `String.getUTF8Byte` and
  `String.Pos.Raw.extract` ([StringCall](../tests/CertiLeanTest/Certify/StringCall.lean)). Still open, each a
  table step or a mixed route rather than a new trust item: rows with a contract but no table step
  (`String.append` and `ByteArray.push`, whose in-place branch needs the capacity of the C object, which the
  string and byte-array ties do not relate to the source state; `String.Pos.Raw.set`, whose in-place branch
  writes the bytes of the string, which the string tie of the route gives no permission to write), the
  byte-array reads with the registry comparisons (`ByteArray.isEmpty`), the calls of the number table, `mixHash`
  among them, with the header rows and the registry conversions (`String.instHashableRaw.hash` calls
  `UInt64.ofNat` and `mixHash`), and the `Int` arithmetic with the
  `Array` table (`Thunk.get` with `Int.add`). *Done when* the pinned rejection of `forcedPlus` in that test
  certifies.
- **Inline functions of `lean.h`.** 153 externs of the listed modules have a C function that is `static inline` in
  `lean.h`. 141 of them have a row, by which certify reports the claim of the body
  ([Claim](../CertiLean/Tactic/Header/Inline/Claim.lean) states it). Of the other 12, seven allocate
  (`Array.emptyWithCapacity`), four run a thread (`Task.map`), and `ptrAddrUnsafe` returns the address of an object,
  which is not a number in CompCert's memory. The rows that write cover an object with one owner; the copy of a shared
  object is open. *Done when* each of the 153 has a row or a stated reason why it can have none.
- **Owned reads and releases.** The [read checker](../CertiLean/Runtime/Contract/CountedReadDrops.lean)
  tracks the references needed by the remaining releases. Mutually exclusive branches
  can share a reference. Two releases on the same path each need one. Once a path has
  no more releases, the checker allows increments, constructor allocation and field
  stores under the usual counted simulation. For increments before a release,
  [the headroom proof](../CertiLean/Runtime/Contract/ReadRoom.lean) adds the counts
  along a path and takes the maximum across branches. The
  [call proof](../CertiLean/Tactic/Certify/ReadDrops.lean) works with either set of
  projection helpers. The next step is to derive the entry bound from the caller
  and narrow it to objects that the function can increment.
  [The held-reference rule](../CertiLean/Runtime/RefCount/Held.lean) needs no headroom.
  After an increment, a release of the old references never frees the object, because
  a count without room saturates and a saturated object is never released.
  [`ReleaseReady`](../CertiLean/Runtime/RefCount/ReleaseReady.lean), `SingleOrStuckHeap` and the
  reach relation accept saturated objects, so the increment lemmas take no room. A decrement
  of a saturated object takes the cold path of `lean_dec_ref` and leaves memory unchanged
  ([`exists_decRefColdExecution_of_certificate`](../CertiLean/Simulation/Concrete/Heap/CountedDecCascade.lean)).
  The [closure route](../CertiLean/EndToEnd/Closing/ClosureTailsHeader.lean) only needs the
  counts in their range. An increment keeps them in range (`CountsFit.incrementZero`), and
  every state related to C memory has them in range (`CountsFit.of_countsReady`), so the
  closure body certificates carry no room. Neither the closure claims nor the
  [accumulator proof](../CertiLean/EndToEnd/Closing/ClosureAccumulator.lean) assume that every
  self tail call starts from counts with room for `k` increments, or that closure applications
  raise no count (`ApplicationsKeepCounts`). Neither premise holds for all programs. The first
  ranges over every entry heap, including one that holds an unrelated object whose count has
  less than `k` of room, so it fails for every body whose self call is reachable. The second
  fails for closures that add a reference to an existing object, such as `fun x => (x, x)`.
- **Recursive calls and closures.** `LineModuleWord.lean` now certifies `pickSome` via `CoveredEntryRefines`.
  [The wrapper route](../CertiLean/Tactic/Certify/ClosureForward.lean) checks the emitted
  call and return using the recursive helper's proof. It handles scalar switches in tree
  searches, [borrowed projections](../CertiLean/Simulation/Concrete/Closure/Borrow.lean)
  in `List.isSublist` and constructor returns in `List.find?` and `List.lookup`.
  A loop may transfer owned fields into a new constructor before a tail call.
  A wrapper can initialize scalar arguments before calling that loop, as in
  `Std.DTreeMap.Internal.Impl.getEntryGE?`. The [accumulator proof](../CertiLean/EndToEnd/Closing/ClosureAccumulator.lean)
  keeps caller references across a recursive call and tracks the returned constructor.
  The [continuation](../CertiLean/Simulation/Concrete/Closure/Continuation.lean)
  can then branch on the tag and retain a projected field, as in
  `Std.DTreeMap.Internal.Impl.getKeyGED`. The closure, spine and restart conditions
  remain. A caller that recurses itself and calls a second loop before branching,
  as in `Std.DTreeMap.Internal.Impl.getKeyGE`, still needs a rule for both calls.
  For `Std.Time`, the [member checker](../CertiLean/Runtime/Contract/NumericReturn.lean)
  proves the shape of a fresh numeric constructor. The [release rule](../CertiLean/Simulation/Concrete/Heap/RetainedDec.lean)
  handles aliased fields. The [caller proof](../CertiLean/Simulation/Concrete/Heap/RetainedFields.lean)
  connects projections and increments to the release. The [suffix rule](../CertiLean/Simulation/Concrete/Heap/RetainedSuffix.lean)
  passes the retained numeric locals to the counted checker. The [integer builder](../CertiLean/Simulation/Concrete/Heap/IntBuilder.lean)
  proves ownership and count room across arithmetic and allocation, and the
  [call rule](../CertiLean/Simulation/Concrete/Heap/IntBuilderCall.lean) transfers them
  through the call and an optional temporary drop. The [entry rule](../CertiLean/Simulation/Concrete/Heap/IntBuilderEntry.lean)
  derives coverage and count bounds from a well-formed heap image without shared
  counted children. The [prefix proof](../CertiLean/Simulation/Concrete/Heap/IntBuilderTarget.lean)
  carries this invariant through borrowed projections, warm reads and an optional
  arithmetic operation. The [linked caller rule](../CertiLean/Tactic/Header/IntBuilderLinked.lean)
  connects the prefix, the checked member call and its continuation. It applies
  automatically to the eight linked `Std.Time` callers. It requires warm cells,
  ready counts and a well-formed heap image with unshared inputs.
- **Array initialization.** The [persistence walk](../CertiLean/Simulation/Concrete/Body/OnceMark.lean)
  marks constructors, closures, arrays, scalar arrays, strings and big numbers.
  [Clearing the count](../CertiLean/Tactic/Certify/ArrayPersistent.lean)
  preserves the array fields, slots and permissions. The same module proves that the
  array traversal reads exactly the occupied slots and pushes related elements in
  runtime order, and that a fresh empty array is marked in one step. The [chain proof](../CertiLean/EndToEnd/Closing/Pack/Chain.lean)
  starts in the program’s initial memory. It follows a constructor initializer,
  subsequent constructor builds and array pushes through their publication stores,
  then checks the getter in the resulting memory. Each stage can read one earlier
  cell and static inputs. The proof uses the array push runtime for pushes and
  the dispatcher elsewhere. Multiple earlier cells and lock acquisition remain open.
- **Counts, closed reads, joins and `cases` in one body.** The [counted route](../CertiLean/Tactic/Certify/CountedRoute.lean)
  certifies a module of mutually recursive functions in which they appear together, with calls of the module, of linked
  functions and of the `Nat` and `Int` arithmetic, with in-place stores, `del`, boxes and unboxes up to 32 bits. It takes
  the operations on arrays, strings and thunks of the `Array` table, where an array may have any number of references,
  the exported `Nat` functions, the exact quotients, the reads of byte arrays, the conversions of the number table, the
  exported functions on floats, the comparison of names and the hash of a string. One
  kernel evaluation checks each body ([`RouteWitness.check`](../CertiLean/Runtime/Contract/RouteCheck.lean)). A node
  without a proof is rejected and the verdict names it. A join point may stand anywhere in a body, and its body may
  hold self tail calls. Partial applications and applications
  that pass all the remaining arguments of a closure are covered. Open: applications with fewer or more arguments, the
  writes of byte arrays and the calls on float arrays, IP addresses and the hash of a string slice, and `unbox` at 64
  bits and at floats in this route (the contracts of their `lean.h` bodies exist).
  *Done when* a function that applies a closure to fewer arguments than it needs is certified.
- **Join points and jumps on the validator routes.** The framed steps exist. *Done when* the `jp` and `jmp` exemptions
  of the coverage inventory (`tests/CertiLeanTest/Coverage/Inventory.lean`) are gone.
- **Object fields.** The inline header certifies `fstOf` with zero increment headroom
  (`tests/CertiLeanTest/Residual/Open.lean`). Extend this to owned results in branches
  such as `getHd` and to the dispatcher profile.
- **Scalar fields, `isShared`, `setTag` and in-place `oset`.** *Done when* these constructors meet the validator and
  framed requirements of the coverage inventory.
- **Closures and partial applications.** `CountedPap.lean` now certifies `addBoxed` at the arity of
  `Nat.add._boxed`. Cover the application of a closure in the validator, including under- and
  over-application. Track the `LetValue.fvar` exemptions in `Coverage/Inventory.lean`.
- **Wider `cases`, string literals and big `Nat` literals.** *Done when* `wide`
  (`tests/CertiLeanTest/Certify/TotalNat.lean`) is certified.
- **Closed decision procedures.** [Checked replay](COVERAGE.md#decision-procedures) handles a
  finite path through a linked Clight program from initial memory. Extend the supported runtime
  operations with functional contracts and check proof cost as the path grows.
- **Recursion.** Structural recursion on the call route, non-tail recursion and self calls on the validator routes
  (`tests/CertiLeanTest/Certify/Recursion.lean`).
- **`partial_fixpoint` definitions.** A level (2) claim at Clight against the fixpoint equation, for `still` or `search`
  in `tests/CertiLeanTest/Certify/Recursion.lean`.
- **Ground and `[init]` declarations.** `Ground.lean` now proves `farewell.certified.groundRefines` for
  the reconstructed initial memory. Prove that the module initializer establishes the required global state.
- **`Float` and `Float32`.** The `lean.h` operations of both formats and their casts to integers of 8 to 64 bits are
  certified at level (3) through their rows. A function with float parameters, results or fields that calls them is
  certified at level (1), and so is one that calls `toBits`, `ofBits`, `isNaN`, `isFinite` or `isInf`, whose C code is
  in the runtime library (`tests/CertiLeanTest/Certify/Floats.lean`). Open: level (3) for such functions, since the
  readback doesn't take floats; calls of the casts to `USize` and `ISize`, whose bodies have a claim of their own
  ([Floats](../CertiLean/Tactic/Header/Inline/Floats.lean)); `minimum`, `maximum` and their two variants; the functions
  of the C math library, which can return any NaN; and boxed floats. *Done when* `sumPair` and `sinPlus` in that test
  are certified.
- **`@[implemented_by]`.** Certify such a function from a proved equation between the replacement and the definition.
  *Done when* `fast` (`tests/CertiLeanTest/Certify/Certify.lean`) is certified once that lemma is supplied.
- **Kernel cost.** A recording is refused past 300 `let`s on one path (`Size.maxChain`, with its measurements in
  `CertiLean/Tactic/Certify/Size.lean`). A cheaper kernel evaluation would raise the bound; *done when* `sum300`
  (`tests/CertiLeanTest/Certify/Size.lean`) is recorded.
- **Emitter, resolver and lowering refusals.** Once the census says which occur, cover them.
- **Level (3) beyond scalars.** The [tagged result rule](../CertiLean/Tactic/Certify/TotalNatParam.lean)
  uses `Fin.val` or `BitVec.toNat` to recover an entire value from its numeric payload.
  For example, `UInt32.toFin.certified.total` covers every input. A payload that needs a
  heap allocation still needs a separate proof. The [retained input route](../CertiLean/Tactic/Certify/Retained.lean)
  handles unary identity functions and single-field constructor projections on supported heap images. Extend coverage of products,
  lists, arrays, strings and structures as inputs and results. *Done when*
  `fstOf` gets `fstOf.certified.total`.
- **`Nat` and `Int` beyond the small range.** The big paths of `Nat.add` and `Nat.sub` are stated as contracts
  (`lean_nat_big_add`, `lean_nat_big_sub`) over a model of big numbers (`MpzGhost`), and they're satisfiable there.
  Left: the other big paths, proofs of the contracts against Lean's runtime, and big numbers as inputs and results at
  level (3).
- **The entry-state premises.** Discharge `CountsReady` (the `m_rc` premise; *done when* `natIdentity` in
  `tests/CertiLeanTest/Certify/Certify.lean` reports no premise), `OnceStatics.Warm` (filled once cells), and
  `ParametersShaped` with `GroundStatics.Placed`.
  For [counted calls](../CertiLean/EndToEnd/Closing/CountedTrees.lean) with object parameters,
  `refines_trees` builds the arguments and a caller memory from the program's initial memory.
  On the counted route `refines_initial_cells` runs the initializers of the once cells and fills the cells. Certify
  evaluates bodies that build objects, call externs on tagged words and call functions without a `cases`; for the others
  the claim is for the source runs of the initializers that terminate (the field `initializersRun` of the report). Left:
  evaluate a `cases`, projections and decrements in an initializer (*done when* the report of `insert` in
  `tests/CertiLeanTest/Certify/FilledCells.lean` has no such field), take initializers with `Nat` literals from
  `2^32`, string hashes, array pushes and constants of other modules, take functions and initializers that build or
  apply closures, and take a constructor with a `size_t` field or more than 7 scalar bytes beside reads of scalar
  fields (`paired` in `tests/CertiLeanTest/Certify/FilledScalars.lean`).
  For [typed calls](../CertiLean/EndToEnd/Closing/TypedLayout.lean), `typed_layout` builds the
  outer constructors from the recorded layouts. Neither construction covers arbitrary shared
  heaps. [Forwarding wrappers](../CertiLean/EndToEnd/Closing/ClosureForwardRoots.lean) derive
  ownership and count bounds from the forwarded roots in a reached heap. The recursive
  [spine](../CertiLean/EndToEnd/Closing/ClosureRootsReached.lean) follows only the selected fields.
  Loops with self tail calls, on the closure and the accumulator routes, take their count bounds at room 0 from
  the C relation, so they ask no premise on the heaps of their restarts.
- **Residual holes by tactic.** When the validator search leaves holes, `certilean f by tac` can close them. A
  first test with a nonempty hole list closed this way would be nice.
- **Mutual inductive types.** Copy whole mutual blocks into the certifying environment, so functions over mutual types
  get `f.certified.total`.
- **Compiler-made bodies.** Verdicts for the auxiliaries and the boxed entries, so every C function of a module has one.
- **Modules from other packages** (good first). A documented and tested way to run `certify` on a module of another
  Lake package, without copying it into `tests/`. If certify breaks on a module of yours, please send it over :)

## Track 3: a smaller trusted base

[docs/TRUST.md](TRUST.md) lists what no proof checks, with the reason for each item. Each of these would shrink it.

- **The transcription of CompCert 3.18.** With H1 proved, our Clight model no longer has to be trusted on the way
  down to assembly, for the programs the package covers. The library's own theorems still stop at it.
- **A second checker.** Re-check every declaration of the library and of the package with a checker other than Lean's
  own kernel (Lean4Lean, for example).
- **The semantics of impure LCNF.** A differential check: run an evaluator proved sound for our semantics on recorded
  bodies and compare with what the compiled Lean function returns, in tests with `#guard`.
- **The lowering to Clight.** The [emitted C forms](../Asm/CertiLeanAsm/FrontEnd/Emitted.lean)
  check the printed function section and read 27 `lean.h` bodies from a verbatim excerpt. They use
  CompCert4Lean's `transf_c_program` with a trusted C reader and elaborator. Extend the excerpt to
  helpers such as `once` reads and cover the entry wrapper, external declarations, globals and types
  still supplied by `ToClight`. Reconcile local names when two blocks declare the same name. The
  elaborator renames the second declaration while `ToClight` gives both one variable.
- **The emitter.** Today certify compares our emitter's text with Lean's at run time. A theorem that our emitter's
  text equals `emitCForDecls`'s for every declaration list it accepts would replace the comparison.
- **The runtime contracts.** A scripted check of each relation against Lean 4.37.0's runtime (running the real
  `libleanrt` function on generated inputs), or a proof against a tested model.
- **certify's own computations.** Write every certified claim as a Lean file that restates the theorem at its reported
  level and scope, and have a fresh process check it.
- **Untrusted modules.** Check the certificates in a process that never ran the module's code.

## Track 4: housekeeping

- **Root imports** (good first). A check that fails when a module under `CertiLean/` is imported neither by another
  library module nor by `CertiLean.lean`, since the axiom audit reaches the library only through `import CertiLean`.
- **Axioms of the tests' own theorems.** Review the `#print axioms` lines under `tests/`.
  Guard any bare ones with `#guard_msgs` or replace them with `#assert_axioms`.

## Good first tasks

Small, self-contained, and each with a check you can run locally:

- **Guard the tests' bare `#print axioms` lines** (Track 4).
- **The root imports check** (Track 4).
- **Reproduce the census totals** and check the report selection (Track 2).
- **certify on modules from other packages** (Track 2).
- **`malloc` and `free` as external calls** (Track 1, item 1): two forward theorems with clear statements.

To claim one, or to ask about anything here, open an issue on GitHub.

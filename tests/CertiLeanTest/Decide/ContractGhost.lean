/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Of.Nat
import CertiLean.Contract.Of.BitVec
import CertiLean.Simulation.Contract.BigSizeToInt
import CertiLean.Contract.IntOfNat
import CertiLean.Contract.Closing

/-!
# Tests for the contract route at a ghost that ties the entry heap

Every call theorem of the contract route runs under the memory-reading invariant
`MpzTied ghost entry` (`ClightCallRunAt`, `CallsRefineAt`): the comparisons
(`Contract.NatComparison.callsRefineAt_prim`) and the `ofNat` externs
(`Contract.OfNat.clightCallRunAt`, `callsRefineAt_prim`) take every ghost with the frame law
`MpzGhost.Framed`, with the contracts at that ghost; the `ofNat` theorems also cover the signed
externs `Int8.ofNat`, …, `ISize.ofNat` (`lean_intN_of_nat`), at `signed := true`.

After the two registry examples, three examples state the earlier call statements with the old
definitions below, under a changed invariant: they run under the tied invariant
`MpzTied ghost entry`, which reads the memory, at every framed ghost, where the earlier
statements ran under the invariant `ContractInvariant entry entryHeap` of b576ef1c1, which does
not, at the ghost of the entry heap (`MpzGhost.ofHeap`). So they check the old definitions, not
the old invariant. The old
contract statement, invariant included, is the regression example of the last section.
The old definitions:
* the contracts are those of the old registry, `lean_unbox` and the slow paths of the
  comparisons (`ContractLayer.IncludesOf` at that list). Today's `Contract.registry` is that list
  up to order (`List.Perm`, the first example below), so a runtime includes the contracts of one
  exactly when it includes those of the other (`IncludesOf.mono`). The contract layer
  `ContractLayer.extend` adds `lean_big_size_t_to_int` (`Contract.layerRegistry`, the old list up
  to order);
* the program facts of `lean_uintN_of_nat` are the five old fields of `OfNat.Slice` (today's
  `Slice` again: the three facts about the variable `res` of `lean_intN_of_nat` are in `IntSlice`);
* the Clight functions of the `ofNat` externs are the old unsigned map, which has
  `lean_uintN_of_nat` only. The `ofNat` names are the unsigned ones: `kind.ofNatName`, at its
  default `signed := false`, is the old `ScalarKind.ofNatName`.

Each holds by the current theorem: the comparisons at the frame law, the `ofNat` externs at
`signed := false` with the keep `MpzTied.of_preservesExistingBlocks`.
One old statement of the contract layer does not hold: `ContractLayer.extend_eq_of_includes` at
the old premise `ContractLayer.Includes` (the old registry). The current `ContractLayer.extend`
also has the rule of `lean_big_size_t_to_int`, so a runtime is its own contract layer when it
includes the contracts of `Contract.layerRegistry` (`ContractLayer.IncludesOf layerRegistry`).

The next examples test the memory-reading invariant `MpzTied` and the frame law
`MpzGhost.Framed`:
* `MpzTied` holds at the entry, at every entry state and memory (`MpzGhost.withWord_mpzTied`);
* `MpzGhost.withWord` is framed (`MpzGhost.withWord_framed`);
* a framed ghost stays tied across a store of the reference count at offset 0 of a block;
* a framed ghost stays tied across a source call that grows the MPZ objects (`MpzGrown`) and a
  memory change that keeps every block of the world, when it reads every fresh MPZ object
  (`MpzGhost.Ties.of_mpzGrown`).

The last two examples:
* the contract of `lean_big_size_t_to_int` at the concrete word `2^31` of its domain, at every
  memory (`Contract.bigSizeToInt_exists` at `MpzGhost.ofWord`);
* the source step of `Int.ofNat` at the tagged `2^31` allocates one MPZ object, so it grows the
  MPZ objects (`MpzGrown.allocate`).
The last section states the earlier contract claim word for word, with the definitions that
were since redefined or deleted written as their b576ef1c1 bodies: over the
runtime with the contracts at the ghost of the entry heap (`MpzGhost.ofHeap`), for every entry
heap below `entry.sourceNext`, under the old invariant `ContractInvariant entry entryHeap` written
out before and after the call (`ClightCallRunWhen`), by
`Closing.Input.CalleeEntryReady.contractCallRefinesAt_linked`; and once more at test copies of the
b576ef1c1 definitions (`ContractGhostFixtures`), word for word, by the same proof term.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.NatCompareClight

variable {program : CheckedProgram} {runtime : Runtime.Interface} {c : NatComparison}
  {ids : Identifiers}

-- The registry is the old one up to order: `lean_unbox` and the slow paths of the comparisons.
-- The contract layer adds `lean_big_size_t_to_int`.
example : registry.Perm (unboxEntry :: NatComparison.all.map NatComparison.entry) :=
  List.perm_append_singleton _ _

example : layerRegistry.Perm
    (unboxEntry :: bigSizeToIntEntry :: NatComparison.all.map NatComparison.entry) :=
  List.perm_append_comm.trans (.swap _ _ _)

-- `callsRefineAt_prim` at the old registry, at every ghost with the frame law: the typed calls of
-- the selected comparisons refine under the memory-reading invariant `MpzTied ghost entry`.
example {selected : NatComparison → Bool} {ids : NatComparison → Identifiers}
    (slices : ∀ c : NatComparison, selected c = true → c.Slice program (ids c))
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost} (framed : ghost.Framed)
    (contracts :
      ContractLayer.IncludesOf (unboxEntry :: NatComparison.all.map NatComparison.entry) runtime
        ghost)
    {entry : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ c : NatComparison, Source.canonical d.name ≠ c.source) :
    CallsRefineAt (MpzTied ghost entry) program runtime projectionIds P (functions selected ids)
      Source.Model.prim :=
  callsRefineAt_prim slices isScalar framed
    (contracts.mono fun _ => (List.perm_append_singleton _ _).mem_iff.mp) undeclared

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.NatComparison

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.OfNatClight (clight1OfNatFunction Identifiers)

variable {program : CheckedProgram} {runtime : Runtime.Interface} {ids : Identifiers}

-- `clightCallRunAt` at the old registry and the five old facts of `Slice` (`signed = false`),
-- under the memory-reading invariant `MpzTied ghost entry` of a ghost with the frame law (the keep
-- `MpzTied.of_preservesExistingBlocks`).
example
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (isScalarMember :
      (ids.isScalar, .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)) ∈
        program.input.definitions)
    (unboxMember :
      (ids.unbox,
          .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context unboxEntry.spec)) ∈
        program.input.definitions)
    (isScalar_not_mem : ids.isScalar ∉ [ids.argument])
    (unbox_not_mem : ids.unbox ∉ [ids.argument])
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost} (framed : ghost.Framed)
    (contracts :
      ContractLayer.IncludesOf (unboxEntry :: NatComparison.all.map NatComparison.entry) runtime
        ghost)
    {entry : BlockAllocation}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {kind : Source.ScalarKind} {name : Lean.Name}
    {arguments : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (named : kind.ofNatName = name)
    (step : Source.Model.Prim name arguments state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (MpzTied ghost entry) program runtime projectionIds
      (clight1OfNatFunction (clightKind kind) NatComparison.objectPointer ids) resultTyped arguments
      state finalState result :=
  clightCallRunAt (signed := false) (good := MpzTied ghost entry)
    (Slice.mk namesNodup isScalarMember (.external unboxMember) isScalar_not_mem unbox_not_mem)
    isScalar (contracts.mono fun _ => (List.perm_append_singleton _ _).mem_iff.mp)
    (fun _ _ _ _ _ relation tied extension preserved =>
      MpzTied.of_preservesExistingBlocks framed relation tied extension preserved)
    named step typed

-- `callsRefineAt_prim` at the old registry, the five old facts of `Slice`, the old unsigned map of
-- the Clight functions (`lean_uintN_of_nat` only) and the old `undeclared` (no unsigned `ofNat`
-- extern), at `signed = false`, under `MpzTied ghost entry` of a ghost with the frame law.
example {selected : Source.ScalarKind → Bool}
    {ids : Source.ScalarKind → Identifiers}
    (slices : ∀ kind : Source.ScalarKind, selected kind = true →
      (program.input.definitions.map Prod.fst).Nodup ∧
      ((ids kind).isScalar,
          .function (AdaptedHeader.isScalarFundef NatComparison.objectPointer)) ∈
        program.input.definitions ∧
      ((ids kind).unbox,
          .function
            (RuntimeHeaderClight.externalFundef LP64ClightContext.context unboxEntry.spec)) ∈
        program.input.definitions ∧
      (ids kind).isScalar ∉ [(ids kind).argument] ∧ (ids kind).unbox ∉ [(ids kind).argument])
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost} (framed : ghost.Framed)
    (contracts :
      ContractLayer.IncludesOf (unboxEntry :: NatComparison.all.map NatComparison.entry) runtime
        ghost)
    {entry : BlockAllocation}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, ∀ kind : Source.ScalarKind, Source.canonical d.name ≠ kind.ofNatName) :
    CallsRefineAt (MpzTied ghost entry) program runtime projectionIds P
      (fun name => ((ofSource? name).filter selected).map fun kind =>
        clight1OfNatFunction (clightKind kind) NatComparison.objectPointer (ids kind))
      Source.Model.prim :=
  callsRefineAt_prim (signed := false) (good := MpzTied ghost entry)
    (fun kind chosen =>
      have ⟨namesNodup, isScalarMember, unboxMember, isScalar_not_mem, unbox_not_mem⟩ :=
        slices kind chosen
      Slice.mk namesNodup isScalarMember (.external unboxMember) isScalar_not_mem unbox_not_mem)
    isScalar (contracts.mono fun _ => (List.perm_append_singleton _ _).mem_iff.mp)
    (fun _ _ _ _ _ _ relation tied extension preserved =>
      MpzTied.of_preservesExistingBlocks framed relation tied extension preserved)
    undeclared


end CertiLean.CompCert.V318.Concrete.Runtime.Contract.OfNat

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

-- `MpzTied` holds at the entry, at every entry world, entry state and memory, at the ghost
-- `withWord entry state.heap`.
example (entry : BlockAllocation) (state : CertiLean.Runtime.State) (memory : Memory.State) :
    MpzTied (MpzGhost.withWord entry state.heap) entry entry state memory :=
  MpzGhost.withWord_mpzTied entry state memory

-- `withWord` is framed.
example (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    (MpzGhost.withWord entry heap).Framed :=
  MpzGhost.withWord_framed entry heap

-- A framed ghost stays tied across a store of the reference count at offset 0 of a block (the
-- store of `lean_inc` and `lean_dec`): `Framed.count` at that block, `Framed.agrees` at every
-- other block.
example {ghost : MpzGhost} (framed : ghost.Framed) {entry allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory later : Memory.State} {block word}
    (tied : MpzTied ghost entry allocation state memory)
    (stored : memory.store .int32 block 0 word = some later) :
    MpzTied ghost entry allocation state later := by
  refine ⟨tied.1, fun address object value below found payload => ?_⟩
  rw [← tied.2 below found payload]
  by_cases same : allocation.embedding address = block
  · subst same
    exact framed.count stored
  · exact framed.agrees (Memory.State.store_agreesAt_of_ne same stored)

-- A framed ghost stays tied across a source call that grows the MPZ objects (`MpzGrown`; an
-- allocation grows them, `MpzGrown.allocate`) and a memory change that keeps every block of the
-- world (`Framed.agrees`), when it reads every fresh MPZ object at its block of the later world
-- (`MpzGhost.Ties.of_mpzGrown`).
example {ghost : MpzGhost} (framed : ghost.Framed) {entry allocation later : BlockAllocation}
    {state finalState : CertiLean.Runtime.State} {memory laterMemory : Memory.State}
    (tied : MpzTied ghost entry allocation state memory)
    (below : ∀ ⦃address object⦄, state.heap address = some object →
      address < allocation.sourceNext)
    (next : state.next = allocation.sourceNext) (extension : allocation.Extends later)
    (grown : MpzGrown state finalState)
    (agrees : ∀ ⦃address⦄, address < allocation.sourceNext →
      memory.AgreesAt laterMemory (allocation.embedding address))
    (fresh : ∀ ⦃address object value⦄, allocation.sourceNext ≤ address →
      address < later.sourceNext → finalState.heap address = some object →
        object.payload = .mpz value →
          ghost.mpzOf laterMemory (later.embedding address) = some value) :
    MpzTied ghost entry later finalState laterMemory :=
  ⟨tied.1.trans extension, tied.2.of_mpzGrown below next extension grown
    (fun _ below => framed.agrees (agrees below)) fresh⟩

-- The contract of `lean_big_size_t_to_int` at the word `2^31` (`LEAN_MAX_SMALL_INT + 1`), at
-- every memory.
example (memory : Memory.State) :
    ∃ result finalMemory,
      BigSizeToInt MpzGhost.ofWord [.long 2147483648] memory result finalMemory :=
  bigSizeToInt_exists memory (by decide) (by decide)

-- The source step of `Int.ofNat` at the tagged `2^31` from the empty state allocates one MPZ
-- object at address 0, so it grows the MPZ objects (`MpzGrown.allocate`).
example :
    ∃ finalState result,
      Source.Model.Prim ``Int.ofNat [.tagged (2 ^ 31)] CertiLean.Runtime.State.empty finalState
        result ∧
      MpzGrown CertiLean.Runtime.State.empty finalState := by
  have step : Source.Model.Prim ``Int.ofNat [.tagged (2 ^ 31)] CertiLean.Runtime.State.empty
      (CertiLean.Runtime.State.empty.allocate
        (CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 31))).1
      (CertiLean.Runtime.State.empty.allocate
        (CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 31))).2 :=
    .intOfNat (.inl ⟨by decide, rfl⟩) (.inr ⟨by decide, by decide, rfl, rfl⟩)
  exact ⟨_, _, step, MpzGrown.allocate _ _⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-! ## The call `let` under the memory-reading invariant -/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

-- The premise `setupKeeps` of `LocatedRecursiveWith.callLetAt_of_lowering` at
-- `MpzTied ghost entry` for every ghost with the frame law: an argument setup that keeps every
-- existing block keeps the tie (`Framed.agrees` at the valid block of a source address) and the
-- invariant at every later world (`BlockAllocation.Extends.toBlock_eq`).
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation entry : BlockAllocation} {invariant : Option (CertiLean.Runtime.State → Prop)}
    {ghost : MpzGhost} (framed : ghost.Framed) :
    ∀ ⦃allocation laterAllocation : BlockAllocation⦄ ⦃sourceState : CertiLean.Runtime.State⦄
      ⦃memory laterMemory : Memory.State⦄,
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
          sourceState memory →
        rootAllocation.Extends allocation → InvariantHolds invariant sourceState →
        allocation.Extends laterAllocation →
        laterAllocation.sourceNext = allocation.sourceNext →
        memory.PreservesExistingBlocks laterMemory →
        MpzTied ghost entry allocation sourceState memory →
          MpzTied ghost entry laterAllocation sourceState laterMemory :=
  fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
    ⟨tied.1.trans extension, fun _ _ _ _ found payload => by
      have below := relation.runtime.heapAddressBelow found
      rw [extension.toBlock_eq below,
        framed.agrees (preserved.agrees _ (relation.runtime.heapBlockValid found))]
      exact tied.2 below found payload⟩

-- The premise `storeKeeps` of `LocatedRecursiveWith.callLetAt_of_lowering` at
-- `MpzTied ghost entry` for every ghost with the frame law: the store of the result into the
-- local block of the `let` changes no block of a source address (`heapBlock_not_reserved`), so
-- the ghost reads every such block as after the call (`Memory.assignLocation_agreesAt_of_ne`).
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {directContext : Direct.Context} {declaration : Lean.Compiler.LCNF.LetDecl .impure}
    {rootAllocation entry : BlockAllocation} {invariant : Option (CertiLean.Runtime.State → Prop)}
    {ghost : MpzGhost} (framed : ghost.Framed) :
    ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState evaluatedState : CertiLean.Runtime.State⦄
      ⦃memory : Memory.State⦄ ⦃loweringState : ToClight.State⦄
      ⦃destination : Simulation.LetLocal directContext LP64ClightContext.context loweringState
        declaration⦄
      ⦃result : CertiLean.Runtime.Value⦄
      (outcome : LetCallOutcome program runtime projectionIds targetLocals allocation sourceState
          evaluatedState memory destination result),
      rootAllocation.Extends outcome.laterAllocation →
        InvariantHolds invariant (evaluatedState.write declaration.fvarId result) →
        MpzTied ghost entry outcome.laterAllocation evaluatedState outcome.callMemory →
        MpzTied ghost entry outcome.laterAllocation (evaluatedState.write declaration.fvarId result)
          outcome.finalMemory :=
  fun _ _ _ _ _ _ _ outcome _ _ tied =>
    ⟨tied.1, fun address _ _ below found payload => by
      have different : outcome.laterAllocation.embedding address ≠ outcome.block := fun equal =>
        outcome.finalRelation.runtime.heapBlock_not_reserved found
          (by rw [equal]; exact outcome.finalRelation.localBlock outcome.destinationLookup)
      rw [framed.agrees (Memory.assignLocation_agreesAt_of_ne different outcome.assignment)]
      exact tied.2 below found payload⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-! ## The calls under the memory-reading invariant -/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC

-- `NatComparison.clightCallRunAt` at the memory-reading invariant `MpzTied ghost entry` of a
-- ghost with the frame law: the call of the `dec` wrapper keeps every existing block, so the tie
-- carries to every memory that preserves the blocks (`Framed.agrees` at the valid block of a source
-- address) and the invariant to every later world (`BlockAllocation.Extends.toBlock_eq`).
example {program : CheckedProgram} {runtime : Runtime.Interface} {c : NatComparison}
    {ids : NatCompareClight.Identifiers} (slice : c.Slice program ids)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost} (framed : ghost.Framed)
    (contracts : ContractLayer.Includes runtime ghost) {entry : BlockAllocation}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim c.source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (MpzTied ghost entry) program runtime projectionIds
      (NatCompareClight.clight1DecFunction NatComparison.objectPointer ids) resultTyped [va, vb]
      state finalState result :=
  NatComparison.clightCallRunAt slice isScalar contracts
    (fun _ _ _ _ relation tied preserved _ _ _ below found payload => by
      rw [framed.agrees (preserved.agrees _ (relation.heapBlockValid found))]
      exact tied.2 below found payload)
    (fun _ _ _ _ _ relation tied extension preserved =>
      ⟨tied.1.trans extension, fun _ _ _ _ found payload => by
        have below := relation.heapAddressBelow found
        rw [extension.toBlock_eq below,
          framed.agrees (preserved.agrees _ (relation.heapBlockValid found))]
        exact tied.2 below found payload⟩)
    step typed

-- `OfNat.callRunAt_of_tagged` at `MpzTied ghost entry` of a ghost with the frame law, for the
-- calls of `lean_uintN_of_nat`, `lean_intN_of_nat` and `lean_intN_of_int`, which keep every
-- existing block.
example {program : CheckedProgram} {runtime : Runtime.Interface} {function : Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {n : Nat} {value : Value}
    {result : CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (related : ∀ allocation : BlockAllocation, allocation.ValueRelation result value)
    (callReturn : ∀ memory : Memory.State,
      ∃ finalMemory : Memory.State, memory.PreservesExistingBlocks finalMemory ∧
        ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
          (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
          (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
          (continuation : ClightSemantics.Continuation (clightModel program runtime)),
          ClightSemantics.Steps (clightModel program runtime)
            (Clight1FunctionEntry program runtime)
            (.calling (.internal function) [.long (taggedWord n)]
              (.call (some target) caller callerLocals callerTemps continuation) memory)
            traces
            (.executing caller .skip continuation callerLocals
              (callerTemps.set target value) finalMemory))
    (typed : resultTyped result) :
    ClightCallRunAt (MpzTied ghost entry) program runtime projectionIds function resultTyped
      [.tagged n] state state result :=
  OfNat.callRunAt_of_tagged related callReturn
    (fun _ _ _ _ _ relation tied extension preserved =>
      ⟨tied.1.trans extension, fun _ _ _ _ found payload => by
        have below := relation.heapAddressBelow found
        rw [extension.toBlock_eq below,
          framed.agrees (preserved.agrees _ (relation.heapBlockValid found))]
        exact tied.2 below found payload⟩)
    typed

end CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-! ## `Int.ofNat` under the memory-reading invariant -/

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

-- The premises of `IntOfNat.clightCallRunAt_mpzTied` hold together: at the program of the slices
-- (`IntOfNat.slicesProgram`), over every base runtime extended by the adapted `lean_is_scalar`
-- and the contract layer at the ghost `MpzGhost.withWord entry entryHeap`, every source step of
-- `Int.ofNat` has a `ClightCallRunAt` under `MpzTied`.
example (base : Runtime.Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim ``Int.ofNat [va] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) IntOfNat.slicesProgram
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) (MpzGhost.withWord entry entryHeap))
      projectionIds
      (NatToIntClight.clight1NatToIntFunction NatComparison.objectPointer
        NatToIntClight.sliceIdentifiers)
      resultTyped [va] state finalState result :=
  IntOfNat.clightCallRunAt_mpzTied IntOfNat.slice_slicesProgram
    ((IsScalarRuntimeLayer.includes_extend base).lift _) (ContractLayer.includesOf_extend _ _)
    step typed

-- The allocating step is a source step: on the tagged `2 ^ 31`, `Int.ofNat` allocates one MPZ
-- object (`lean_big_size_t_to_int`), from every state.
example (state : CertiLean.Runtime.State) :
    Source.Model.Prim ``Int.ofNat [.tagged (2 ^ 31)] state
      (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 31))).1
      (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 31))).2 :=
  .intOfNat (Source.Model.NatRep.small (by decide)) (.inr ⟨by decide, by decide, rfl, rfl⟩)

-- The call premise of `CalleeBodyReady.framedLocatedRecursive_mpzTied` holds: at the
-- program of the slices, over every base runtime extended by the adapted `lean_is_scalar` and the
-- contract layer at `MpzGhost.withWord entry entryHeap`, the typed calls of the modeled externs of
-- the module with no declaration refine over `IntOfNat.functions` under
-- `MpzTied (MpzGhost.withWord entry entryHeap) entry` (`IntOfNat.callsRefineAt_prim`).
example (base : Runtime.Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) {projectionIds : ProjectionHeaderClight.Identifiers} :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) IntOfNat.slicesProgram
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) (MpzGhost.withWord entry entryHeap))
      projectionIds [] (IntOfNat.functions NatToIntClight.sliceIdentifiers) Source.Model.prim :=
  IntOfNat.callsRefineAt_prim IntOfNat.slice_slicesProgram
    ((IsScalarRuntimeLayer.includes_extend base).lift _) (ContractLayer.includesOf_extend _ _)
    (fun _ member => nomatch member)

-- The instance is not vacuous: the allocating step of `Int.ofNat` on the tagged `2 ^ 31` is a typed
-- call of that module, `IntOfNat.functions` maps `Int.ofNat` to the Clight1 `lean_nat_to_int`, and
-- the instance runs it on Clight under `MpzTied`, from every state.
example (base : Runtime.Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) {projectionIds : ProjectionHeaderClight.Identifiers}
    (state : CertiLean.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) IntOfNat.slicesProgram
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) (MpzGhost.withWord entry entryHeap))
      projectionIds
      (NatToIntClight.clight1NatToIntFunction NatComparison.objectPointer
        NatToIntClight.sliceIdentifiers)
      (ModuleResultTyped [] ``Int.ofNat) [.tagged (2 ^ 31)] state
      (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 31))).1
      (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ (2 ^ 31))).2 :=
  (IntOfNat.callsRefineAt_prim (projectionIds := projectionIds) (P := [])
    IntOfNat.slice_slicesProgram ((IsScalarRuntimeLayer.includes_extend base).lift _)
    (ContractLayer.includesOf_extend _ _) (fun _ member => nomatch member) ``Int.ofNat _ _ _ _
    ⟨(fun _ member => nomatch member),
      .intOfNat (Source.Model.NatRep.small (by decide)) (.inr ⟨by decide, by decide, rfl, rfl⟩)⟩
    _ (ite_eq_left (by decide +kernel))).2

/-! ## The comparisons under the memory-reading invariant -/

-- `NatComparison.callsRefineAt_prim` at the program of the six slices
-- (`NatComparison.slicesProgram`), over every base runtime extended by the adapted
-- `lean_is_scalar` and the contract layer at `MpzGhost.withWord entry entryHeap`: the call premise
-- of `CalleeBodyReady.framedLocatedRecursive_mpzTied` for the six comparisons.
example (base : Runtime.Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) {projectionIds : ProjectionHeaderClight.Identifiers} :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) NatComparison.slicesProgram
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) (MpzGhost.withWord entry entryHeap))
      projectionIds [] (NatComparison.functions (fun _ => true) NatComparison.slicesIdentifiers)
      Source.Model.prim :=
  NatComparison.callsRefineAt_prim (fun c _ => NatComparison.slice_slicesProgram c)
    ((IsScalarRuntimeLayer.includes_extend base).lift _) (MpzGhost.withWord_framed _ _)
    (ContractLayer.includes_extend _ _) (fun _ member => nomatch member)

-- The instance is not vacuous: the step of `Nat.decLt` on the tagged `2` and `3` is a typed call of
-- that module, `NatComparison.functions` maps `Nat.decLt` to the Clight1 `dec` wrapper of `lt`,
-- and the instance runs it on Clight under `MpzTied`, from every state.
example (base : Runtime.Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) {projectionIds : ProjectionHeaderClight.Identifiers}
    (state : CertiLean.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) NatComparison.slicesProgram
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) (MpzGhost.withWord entry entryHeap))
      projectionIds
      (NatCompareClight.clight1DecFunction NatComparison.objectPointer
        (NatComparison.slicesIdentifiers .lt))
      (ModuleResultTyped [] ``Nat.decLt) [.tagged 2, .tagged 3] state state
      (Source.Model.boolVal (decide (2 < 3))) :=
  (NatComparison.callsRefineAt_prim (projectionIds := projectionIds) (P := [])
    (selected := fun _ => true) (fun c _ => NatComparison.slice_slicesProgram c)
    ((IsScalarRuntimeLayer.includes_extend base).lift _) (MpzGhost.withWord_framed _ _)
    (ContractLayer.includes_extend _ _) (fun _ member => nomatch member) ``Nat.decLt _ _ _ _
    ⟨(fun _ member => nomatch member),
      .natDecLt (Source.Model.NatRep.small (by decide)) (Source.Model.NatRep.small (by decide))⟩
    _ rfl).2

/-! ## The `ofNat` externs under the memory-reading invariant -/

-- `OfNat.callsRefineAt_prim` at the program of the slices of both signednesses
-- (`OfNat.slicesProgram`), over every base runtime extended by the adapted `lean_is_scalar` and the
-- contract layer at `MpzGhost.withWord entry entryHeap`, at `good := MpzTied` (the keep premise is
-- `MpzTied.of_preservesExistingBlocks` at the frame law `MpzGhost.withWord_framed`): the call
-- premise of `CalleeBodyReady.framedLocatedRecursive_mpzTied` for `Int8.ofNat`, …, `ISize.ofNat`.
example (base : Runtime.Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) {projectionIds : ProjectionHeaderClight.Identifiers} :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) OfNat.slicesProgram
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) (MpzGhost.withWord entry entryHeap))
      projectionIds []
      (OfNat.functions (fun _ => true) (fun _ => OfNatClight.sliceIdentifiers) true)
      Source.Model.prim :=
  OfNat.callsRefineAt_prim (signed := true) (P := [])
    (good := MpzTied (MpzGhost.withWord entry entryHeap) entry)
    (fun _ _ => OfNat.slice_slicesProgram)
    ((IsScalarRuntimeLayer.includes_extend base).lift _) (ContractLayer.includes_extend _ _)
    (fun _ _ _ _ _ _ relation => MpzTied.of_preservesExistingBlocks (MpzGhost.withWord_framed _ _)
      relation)
    (fun _ member => nomatch member)

-- The instance is not vacuous: at `signed := false` (the `Slice` of the unsigned functions, the
-- `toSlice` of `OfNat.slice_slicesProgram`), the step of `UInt8.ofNat` on the tagged `5` is a typed
-- call of that module, `OfNat.functions` maps `UInt8.ofNat` to the Clight1 `lean_uint8_of_nat`,
-- and the instance runs it on Clight under `MpzTied`, from every state.
example (base : Runtime.Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) {projectionIds : ProjectionHeaderClight.Identifiers}
    (state : CertiLean.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) OfNat.slicesProgram
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) (MpzGhost.withWord entry entryHeap))
      projectionIds
      (OfNatClight.clight1OfNatFunction (OfNat.clightKind .uint8) NatComparison.objectPointer
        OfNatClight.sliceIdentifiers)
      (ModuleResultTyped [] ``UInt8.ofNat) [.tagged 5] state state
      (.scalar (Source.ScalarKind.uint8.scalar (Source.ScalarKind.uint8.ofNatWord 5))) :=
  (OfNat.callsRefineAt_prim (signed := false) (projectionIds := projectionIds) (P := [])
    (selected := fun _ => true) (ids := fun _ => OfNatClight.sliceIdentifiers)
    (good := MpzTied (MpzGhost.withWord entry entryHeap) entry)
    (fun _ _ => OfNat.slice_slicesProgram.toSlice)
    ((IsScalarRuntimeLayer.includes_extend base).lift _) (ContractLayer.includes_extend _ _)
    (fun _ _ _ _ _ _ relation => MpzTied.of_preservesExistingBlocks (MpzGhost.withWord_framed _ _)
      relation)
    (fun _ member => nomatch member) ``UInt8.ofNat _ _ _ _
    ⟨(fun _ member => nomatch member),
      .uintOfNat (kind := .uint8) (signed := false) rfl (by decide)⟩
    _ rfl).2


/-! ## The `ofInt` externs under the memory-reading invariant -/

-- `OfNat.callsRefineAt_ofInt` at the program of the slice of `lean_intN_of_int`
-- (`OfNat.ofIntSlicesProgram`), over every base runtime extended by the adapted `lean_is_scalar`
-- and the contract layer at `MpzGhost.withWord entry entryHeap`, at `good := MpzTied` (the keep
-- premise is `MpzTied.of_preservesExistingBlocks` at the frame law `MpzGhost.withWord_framed`):
-- the call premise of `CalleeBodyReady.framedLocatedRecursive_mpzTied` for `Int8.ofInt`, …,
-- `ISize.ofInt`. The instance is not vacuous: the step of `Int8.ofInt` on the tagged payload of
-- `-3` is a typed call of that module, `OfNat.ofIntFunctions` maps `Int8.ofInt` to the Clight1
-- `lean_int8_of_int`, and the instance runs it on Clight under `MpzTied`, from every state.
example (base : Runtime.Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) {projectionIds : ProjectionHeaderClight.Identifiers}
    (state : CertiLean.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) OfNat.ofIntSlicesProgram
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) (MpzGhost.withWord entry entryHeap))
      projectionIds
      (OfNatClight.clight1IntOfNatFunction (OfNat.clightKind .uint8) NatComparison.objectPointer
        OfNatClight.sliceIdentifiers
        (OfNatClight.ofIntInner (OfNat.clightKind .uint8) OfNat.scalarToInt64Identifier))
      (ModuleResultTyped [] ``Int8.ofInt) [.tagged (Source.Model.intPayload (-3))] state state
      (.scalar (Source.ScalarKind.uint8.scalar (Source.ScalarKind.uint8.ofIntWord (-3)))) :=
  (OfNat.callsRefineAt_ofInt (projectionIds := projectionIds) (P := [])
    (selected := fun _ => true) (ids := fun _ => OfNatClight.sliceIdentifiers)
    (good := MpzTied (MpzGhost.withWord entry entryHeap) entry)
    (fun _ _ => OfNat.ofIntSlice_ofIntSlicesProgram)
    ((IsScalarRuntimeLayer.includes_extend base).lift _) (ContractLayer.includes_extend _ _)
    (fun _ _ _ _ _ _ relation => MpzTied.of_preservesExistingBlocks (MpzGhost.withWord_framed _ _)
      relation)
    (fun _ member => nomatch member) ``Int8.ofInt _ _ _ _
    ⟨(fun _ member => nomatch member), .intOfInt (kind := .uint8) rfl (by decide)⟩
    _ rfl).2


/-! ## The `ofBitVec` externs under the memory-reading invariant -/

-- `OfBitVec.callsRefineAt_ofBitVec` at the program of the slices of `lean_uintN_of_nat_mk`
-- (`OfBitVec.ofBitVecSlicesProgram`), over every base runtime extended by the adapted
-- `lean_is_scalar` and the contract layer at `MpzGhost.withWord entry entryHeap`, at
-- `good := MpzTied` (the keep premise is `MpzTied.of_preservesExistingBlocks` at the frame law
-- `MpzGhost.withWord_framed`): the call premise of `CalleeBodyReady.framedLocatedRecursive_mpzTied`
-- for `UInt8.ofBitVec`, …, `USize.ofBitVec`. The instance is not vacuous: the step of
-- `UInt8.ofBitVec` on the tagged `5` is a typed call of that module, `OfBitVec.ofBitVecFunctions`
-- maps `UInt8.ofBitVec` to the Clight1 `lean_uint8_of_nat_mk`, and the instance runs it on Clight
-- under `MpzTied`, from every state.
example (base : Runtime.Interface) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) {projectionIds : ProjectionHeaderClight.Identifiers}
    (state : CertiLean.Runtime.State) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)
      OfBitVec.ofBitVecSlicesProgram
      (ContractLayer.extend (IsScalarRuntimeLayer.extend base) (MpzGhost.withWord entry entryHeap))
      projectionIds
      (OfNatClight.clight1OfNatMkFunction (OfNat.clightKind .uint8) NatComparison.objectPointer
        OfNatClight.sliceIdentifiers.argument (OfBitVec.mkIdentifiers .uint8))
      (ModuleResultTyped [] ``UInt8.ofBitVec) [.tagged 5] state state
      (.scalar (Source.ScalarKind.uint8.scalar (Source.ScalarKind.uint8.ofNatWord 5))) :=
  (OfBitVec.callsRefineAt_ofBitVec (projectionIds := projectionIds) (P := [])
    (selected := fun _ => true) (ids := fun _ => OfNatClight.sliceIdentifiers)
    (mk := OfBitVec.mkIdentifiers)
    (good := MpzTied (MpzGhost.withWord entry entryHeap) entry)
    (fun kind _ => OfBitVec.ofBitVecSlice_ofBitVecSlicesProgram kind)
    ((IsScalarRuntimeLayer.includes_extend base).lift _) (ContractLayer.includes_extend _ _)
    (fun _ _ _ _ _ _ relation => MpzTied.of_preservesExistingBlocks (MpzGhost.withWord_framed _ _)
      relation)
    (fun _ member => nomatch member) ``UInt8.ofBitVec _ _ _ _
    ⟨(fun _ member => nomatch member), .uintOfBitVec (kind := .uint8) rfl (by decide)⟩
    _ rfl).2

end CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-! ## The header externs under the tied invariant -/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

-- `Header.callsRefineAt_externLinks` at `good := MpzTied` of the ghost of the `Int.ofNat` route
-- (`MpzGhost.withWord`): its keep premise is `MpzTied.of_preservesExistingBlocks` at the frame law
-- `MpzGhost.withWord_framed`, so the header-row and conversion externs refine under the tied
-- invariant over every list of links, for every program of a certificate.
example {moduleName : Lean.Name} {declarationNames : Array Lean.Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (checkedProgramInput : program.input = certified.program)
    (header :
      Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
    (runtime : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {P : List (Lean.Compiler.LCNF.Decl .impure)} {links : List (Lean.Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (undeclared : ∀ d ∈ P, d.name ∉ Source.primNames)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds P (fun name => links.lookup name) Source.Model.prim :=
  Header.callsRefineAt_externLinks certified program checkedProgramInput header runtime
    projectionIds linked undeclared fun _ _ _ _ _ _ relation tied extension preserved =>
      MpzTied.of_preservesExistingBlocks (MpzGhost.withWord_framed entry entryHeap) relation tied
        extension preserved

end CertiLean.CompCert.V318.Concrete.Runtime

/-! ## The tied closing route with `Int.ofNat` -/

namespace CertiLean.EndToEnd

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

-- The premise `intSliced` of `Closing.Input.CalleeEntryReady.contractCallRefinesTied_linked` holds
-- at the selected `Int.ofNat` of `Contract.IntOfNat.slicesProgram` and at every unselected one.
example : true = true →
    Contract.IntOfNat.Slice Contract.IntOfNat.slicesProgram NatToIntClight.sliceIdentifiers :=
  fun _ => Contract.IntOfNat.slice_slicesProgram

example (program : CheckedProgram) (ids : NatToIntClight.Identifiers) :
    false = true → Contract.IntOfNat.Slice program ids :=
  fun unselected => absurd unselected Bool.false_ne_true

-- The entry premise of `ContractCallRefinesTied` holds at the caller's own world and source heap
-- (`MpzGhost.withWord_mpzTied`), so the tied run applies to every call of the input.
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (refines : ContractCallRefinesTied program runtime projectionIds function declaration code)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration])) .empty
        entryState code (.returned result bodyState))
    (allocation : BlockAllocation) (memory : Memory.State) :
    MpzTied (MpzGhost.withWord allocation state.heap) allocation allocation state memory ∧
      ClightCallRunAt (MpzTied (MpzGhost.withWord allocation state.heap) allocation) program
        (ContractLayer.extend runtime (MpzGhost.withWord allocation state.heap)) projectionIds
        function (GeneratedValueType · declaration.type) arguments state
        (Source.Model.leave state bodyState) result :=
  ⟨MpzGhost.withWord_mpzTied allocation state memory,
    refines allocation state.heap arguments state entryState result bodyState typed bound
      execution⟩

end CertiLean.EndToEnd

/-! ## The contract statement of b576ef1c1 -/

namespace CertiLean.EndToEnd

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

-- The old `Closing.Input.CalleeEntryReady.contractCallRefines_linked` (b576ef1c1
-- LeanCodegen/Runtime/Contract/Closing.lean:727), word for word with the definitions that were
-- since redefined or deleted written as their b576ef1c1 bodies:
-- * `contractRuntime program entry entryHeap` (b576ef1c1 LeanCodegen/Runtime/Contract/Closing.lean:76) was
--   `ContractLayer.extend (dispatcher program) (MpzGhost.ofHeap entry entryHeap)`;
-- * `Source.Model.allocatingNames` (b576ef1c1 LeanCodegen/Source/Model.lean:819) was the list of `Nat.add`,
--   `Nat.sub`, `Nat.mul` and `Int.ofNat`;
-- * `ContractCallRefines program function declaration code` (b576ef1c1 LeanCodegen/Runtime/Contract/Closing.lean:129) was
--   `ContractCallRefinesAt program (dispatcher program) dispatcherIds function declaration code`,
--   `ContractCallRefinesAt` (LeanCodegen/Runtime/Contract/Closing.lean:118) was `ContractCallRefinesWith MpzGhost.ofHeap`, and
--   `ContractCallRefinesWith` (LeanCodegen/Runtime/Contract/Closing.lean:87) the conclusion below: for every entry world and
--   entry heap whose objects lie below `entry.sourceNext`, every terminating run of the body is a
--   `ClightCallRunWhen (ContractInvariant entry entryHeap)` of the function;
-- * `ContractInvariant entry entryHeap allocation state` (b576ef1c1 LeanCodegen/Runtime/Contract/Call.lean:58)
--   was `entry.Extends allocation ∧ MpzGhost.MpzWithin entry entryHeap allocation state.heap`, and
--   `MpzGhost.MpzWithin` (b576ef1c1 LeanCodegen/Runtime/Contract.lean:262) the bound on the MPZ objects of the
--   heap written out in the invariant below.
-- It holds by `contractCallRefinesAt_linked`, the instance of `contractCallRunAt_linked` at the
-- ghost of the entry heap, at `dispatcher input.program` (`dataRuntimeIncludes_dispatcher`).
example {input : Closing.Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Lean.Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : Closing.ContractSelection} (sliced : selection.Slices input.program)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReady input.programCertificate input.program
        (ContractLayer.extend (dispatcher input.program) (MpzGhost.ofHeap entry entryHeap))
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctions links selection)
        (ready.callee body input.program
          (ContractLayer.extend (dispatcher input.program) (MpzGhost.ofHeap entry entryHeap)))
        input.code)
    (line : ContractLine.check [``Nat.add, ``Nat.sub, ``Nat.mul, ``Int.ofNat] [input.declaration]
      input.code = true) :
    ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      (∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        entryHeap address = some object → address < entry.sourceNext) →
      ∀ arguments state entryState result bodyState,
        ParametersTyped input.declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration]))
            input.declaration.params.toList arguments (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [input.declaration])) .empty
            entryState input.code (.returned result bodyState) →
        ClightCallRunWhen
          (fun allocation state => entry.Extends allocation ∧
            ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄ ⦃value : Int⦄,
              address < allocation.sourceNext → state.heap address = some object →
                object.payload = .mpz value →
                  address < entry.sourceNext ∧
                    ∃ entryObject : CertiLean.Runtime.HeapObject,
                      entryHeap address = some entryObject ∧ entryObject.payload = .mpz value)
          input.program
          (ContractLayer.extend (dispatcher input.program) (MpzGhost.ofHeap entry entryHeap))
          dispatcherIds input.function (GeneratedValueType · input.declaration.type) arguments state
          (Source.Model.leave state bodyState) result :=
  ready.contractCallRefinesAt_linked body links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced bodyReady line

/-! The definitions of b576ef1c1 that the statement above writes out, copied word for word (test
fixtures only, not library definitions): the old theorem at them, word for word, is the same proof
term, so the statement above is the old one after delta. -/

namespace ContractGhostFixtures

/-- b576ef1c1 LeanCodegen/Source/Model.lean:819, word for word. -/
def allocatingNames : List Lean.Name := [``Nat.add, ``Nat.sub, ``Nat.mul, ``Int.ofNat]

/-- b576ef1c1 LeanCodegen/Runtime/Contract.lean:262 (`MpzGhost.MpzWithin`), word for word. -/
def MpzWithin (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (allocation : BlockAllocation) (heap : CertiLean.Runtime.Heap) : Prop :=
  ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄ ⦃value : Int⦄,
    address < allocation.sourceNext → heap address = some object →
      object.payload = .mpz value →
        address < entry.sourceNext ∧
          ∃ entryObject : CertiLean.Runtime.HeapObject,
            entryHeap address = some entryObject ∧ entryObject.payload = .mpz value

/-- b576ef1c1 LeanCodegen/Runtime/Contract/Call.lean:58, word for word. -/
def ContractInvariant (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (allocation : BlockAllocation) (state : CertiLean.Runtime.State) : Prop :=
  entry.Extends allocation ∧ MpzWithin entry entryHeap allocation state.heap

/-- b576ef1c1 LeanCodegen/Runtime/Contract/Closing.lean:76, word for word. -/
noncomputable def contractRuntime (program : CheckedProgram) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Runtime.Interface :=
  ContractLayer.extend (dispatcher program) (MpzGhost.ofHeap entry entryHeap)

/-- b576ef1c1 LeanCodegen/Runtime/Contract/Closing.lean:87, word for word. -/
def ContractCallRefinesWith (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
    (∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
      entryHeap address = some object → address < entry.sourceNext) →
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration]))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [declaration])) .empty
          entryState code (.returned result bodyState) →
      ClightCallRunWhen (ContractInvariant entry entryHeap) program
        (ContractLayer.extend runtime (ghostOf entry entryHeap)) projectionIds function
        (GeneratedValueType · declaration.type) arguments state
        (Source.Model.leave state bodyState) result

/-- b576ef1c1 LeanCodegen/Runtime/Contract/Closing.lean:118, word for word. -/
def ContractCallRefinesAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractCallRefinesWith MpzGhost.ofHeap program runtime projectionIds function declaration code

/-- b576ef1c1 LeanCodegen/Runtime/Contract/Closing.lean:129, word for word. -/
def ContractCallRefines (program : CheckedProgram) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ContractCallRefinesAt program (dispatcher program) dispatcherIds function declaration code

end ContractGhostFixtures

-- The old `contractCallRefines_linked` (b576ef1c1 LeanCodegen/Runtime/Contract/Closing.lean:727) word for word at the copies
-- of its definitions, by the same proof term.
example {input : Closing.Input} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Lean.Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : Closing.ContractSelection} (sliced : selection.Slices input.program)
    (bodyReady : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      CalleeBodyReady input.programCertificate input.program
        (ContractGhostFixtures.contractRuntime input.program entry entryHeap) dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.contractFunctions links selection)
        (ready.callee body input.program (ContractGhostFixtures.contractRuntime input.program entry entryHeap))
        input.code)
    (line : ContractLine.check ContractGhostFixtures.allocatingNames [input.declaration] input.code = true) :
    ContractGhostFixtures.ContractCallRefines input.program input.function input.declaration input.code :=
  ready.contractCallRefinesAt_linked body links linked
    (dataRuntimeIncludes_dispatcher input.program).isScalar sliced bodyReady line

-- The ghost of the entry heap is framed (`MpzGhost.ofHeap_framed`): the premise `framed` of
-- `contractCallRunAt_linked` at that ghost, beside `MpzGhost.withWord_framed`.
example (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    (MpzGhost.ofHeap entry heap).Framed ∧ (MpzGhost.withWord entry heap).Framed :=
  ⟨MpzGhost.ofHeap_framed entry heap, MpzGhost.withWord_framed entry heap⟩

-- The old invariant holds at the entry world and a state with the entry heap, so the restored
-- statement's invariant is satisfiable at the entry.
example (entry : BlockAllocation) (state : CertiLean.Runtime.State) :
    ContractGhostFixtures.ContractInvariant entry state.heap entry state :=
  ⟨BlockAllocation.Extends.refl entry, fun _ object _ below found payload =>
    ⟨below, object, found, payload⟩⟩

end CertiLean.EndToEnd

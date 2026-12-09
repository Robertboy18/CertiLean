/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Contract.IntOfNat
import LeanCodegen.Runtime.Header.Inline.NatArithDefinitions
import LeanCodegen.Tactic.Header.NatArithBig

/-!
# The call runs of the Nat arithmetic of `lean.h` for the source steps, under the contracts

`NatArithBig.natAdd_callReturn` and `NatArithBig.natSub_callReturn` run the Clight1
`lean_nat_add` and `lean_nat_sub` on every pair of numbers that a ghost reads
(`NatArithBig.CallReturnsNat`). This module relates such a run of an operation of
`Contract.NatArith` with a source step (`NatArith.Stepped`: `Nat.add`, `Nat.sub`, `Nat.mul`) to
that source step, for every Clight function with such a run:

* `mpzOf_of_natOf`: a pointer that a ghost reads as a number points to a block whose MPZ object
  it reads as that number, which is at least `2 ^ 63`.
* `clightCallRunAt`: under every invariant `good` at which the ghost admits the contracts and ties
  the source heap in every later memory (`reads`), which the call keeps (`keeps`) and which grows
  with a fresh MPZ object that the ghost reads (`grows`), a source step of the operation has a
  `ClightCallRunAt good` of every function that returns the number of the operation
  (`returns`). A result below `2 ^ 63` is the tagged word; a larger one is the fresh block of the
  contract call, which the final world maps the fresh source address to
  (`AllocationStateRelation.allocateFresh`).
* `mpzTied_reads` and `mpzTied_grows`: the premises `reads` and `grows` at the memory-reading
  invariant `MpzTied (MpzGhost.withWord entry entryHeap) entry` of the route, for every family of
  contracts and every MPZ object of a result; the slow paths of the `Int` arithmetic share them.
* `clightCallRunAt_mpzTied`: the instance at that invariant, where the three premises hold.
* `arguments_of_prim`, `functions` and `callsRefineAt_prim`: the typed calls of the modeled
  externs refine over the map of the source name to the function under that invariant
  (`CallsRefineAt`), for every module that declares no name with that canonical name.

`natAdd_callReturn` and `natSub_callReturn` give `returns` for `Nat.add` and `Nat.sub`.

* `kindDefinitions_lp64`: at `LP64ClightContext.context`, the definitions of a kind of
  `NatArithClight.Kind` (`NatArithClight.kindDefinitions`) are the external of the contract of its
  slow path (`Contract.NatArith.family`) and its Clight1 body at the LP64 identifiers
  (`lp64Function`).
-/

namespace LeanCodegen.Tactic.Header.NatArithRun

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegen.Tactic.Header.NatArithBig

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- A pointer that the ghost reads as `n` points to a block whose MPZ object the ghost reads as
`n`, and `n` is at least `2 ^ 63`. -/
theorem mpzOf_of_natOf {ghost : MpzGhost} {memory : Memory.State} {block : Block} {n : Nat}
    (read : ghost.natOf memory (.pointer block Offset.zero) = some n) :
    Source.Model.bound ≤ n ∧ ghost.mpzOf memory block = some (n : Int) := by
  simp only [MpzGhost.natOf, ite_true] at read
  split at read
  · next m found =>
      split at read
      · next large =>
          cases read
          exact ⟨large, found⟩
      · cases read
  · cases read

/-- The premise `returns` of `clightCallRunAt`: the call of `function` on every `x` and `y` that
the ghost reads as `a` and `b` in every memory that preserves the blocks of `memory`, where the
ghost also admits the contracts of the family, returns `op.apply a b` (`CallReturnsNat`). -/
def ReturnsApply (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ghost : MpzGhost) (op : Contract.NatArith) (function : Clight.Function) : Prop :=
  ∀ ⦃x y : Value⦄ ⦃a b : Nat⦄ (memory : Memory.State),
    (∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
        ghost.natOf later y = some b) →
      CallReturnsNat program runtime ghost function [x, y] memory (op.apply a b)

/--
**A Clight function of an operation refines its source step under every invariant that the call
keeps.** Let `op` have a source step (`Stepped`) and the call of `function` return `op.apply a b`
on every pair of numbers that the ghost reads (`returns`). Then a source step of `op` from
`state` to `finalState` with the result `result` has a `ClightCallRunAt good` of `function`, for
every invariant `good` of the world, the source state and the memory such that:
* `reads`: at a world that `AllocationStateRelation` relates to a memory where `good` holds, the
  ghost admits the contracts of the family and ties the source heap in every memory that
  preserves the blocks of that memory;
* `keeps`: `good` at such a world gives `good` at every world that extends it, at every memory
  that preserves the blocks of that memory, with the same source state;
* `grows`: when the step allocates the MPZ object of a result `n ≥ 2 ^ 63`, `good` holds at
  the final state at every world that extends the world by one source address mapped to a block
  that the ghost reads as `n`, in every memory that preserves the blocks.
`clightCallRunAt_mpzTied` is the instance at the memory-reading invariant `MpzTied`.
-/
theorem clightCallRunAt
    {good : BlockAllocation → LeanCodegen.Runtime.State → Memory.State → Prop}
    {op : Contract.NatArith} (stepped : op.Stepped) {function : Clight.Function}
    {ghost : MpzGhost} (returns : ReturnsApply program runtime ghost op function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : LeanCodegen.Runtime.Value → Prop} {va vb result : LeanCodegen.Runtime.Value}
    {state finalState : LeanCodegen.Runtime.State}
    (reads : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → memory.PreservesExistingBlocks laterMemory →
          Contract.NatArith.family.Admits ghost laterMemory ∧
            ghost.Ties allocation state.heap laterMemory)
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (grows : ∀ ⦃n : Nat⦄, Source.Model.bound ≤ n →
      finalState = (state.allocate (LeanCodegen.Runtime.HeapObject.initialMPZ n)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → allocation.Extends laterAllocation →
            laterAllocation.sourceNext = allocation.sourceNext + 1 →
              memory.PreservesExistingBlocks laterMemory →
                ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
                  some (n : Int) →
                  good laterAllocation finalState laterMemory)
    (step : Source.Model.Prim op.source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped [va, vb] state
      finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid relatedArguments _
  obtain ⟨a, b, ha, hb, evaluation⟩ := Contract.NatArith.prim_inv stepped step
  obtain ⟨x, y, rfl, relatedX, relatedY⟩ : ∃ x y, argumentValues = [x, y] ∧
      allocation.ValueRelation va x ∧ allocation.ValueRelation vb y := by
    cases relatedArguments with
    | cons relatedX rest =>
        cases rest with
        | cons relatedY rest =>
            cases rest
            exact ⟨_, _, rfl, relatedX, relatedY⟩
  obtain ⟨resultValue, finalMemory, preservation, reading, fresh, run⟩ :=
    returns memory fun _ preserved => by
      obtain ⟨admits, ties⟩ := reads relation holds preserved
      exact ⟨admits, MpzGhost.natOf_of_natRep ties ha relatedX,
        MpzGhost.natOf_of_natRep ties hb relatedY⟩
  obtain ⟨traces, steps⟩ := run caller temporary callerLocals callerTemps continuation
  cases evaluation with
  | natImmediate small =>
      rw [LeanCodegen.Runtime.smallNatBound_lean64] at small
      have fits : op.apply a b < Source.Model.bound := small
      rcases Contract.NatComparison.natOf_shape reading with ⟨w, rfl, odd, -⟩ | ⟨block, rfl⟩
      · obtain ⟨-, rfl⟩ := Contract.NatArith.tagged_of_natOf odd reading
        obtain ⟨laterAllocation, extension, -, laterRelation⟩ :=
          relation.preserveTarget preservation
        exact ⟨_, finalMemory, laterAllocation, traces, steps, extension,
          preservation.preservesReservedBlocks valid, laterRelation,
          keeps relation holds extension preservation,
          ⟨.tagged _ (by rw [LeanCodegen.Runtime.smallNatBound_lean64]; exact small), trivial⟩,
          typed⟩
      · exact absurd (mpzOf_of_natOf reading).1 (Nat.not_le.mpr fits)
  | natMPZ large =>
      rw [LeanCodegen.Runtime.smallNatBound_lean64] at large
      obtain ⟨block, rfl, above, below⟩ := fresh large
      obtain ⟨-, mpz⟩ := mpzOf_of_natOf reading
      have notReserved : ¬ reserved block := fun reservedBlock => by
        have stale := valid block reservedBlock
        unfold Memory.State.validBlock at stale
        omega
      obtain ⟨laterAllocation, extension, laterNext, mapped, laterRelation, allocated⟩ :=
        relation.allocateFresh preservation above below notReserved
          (LeanCodegen.Runtime.HeapObject.initialMPZ (op.apply a b))
          (LeanCodegen.Runtime.HeapObject.initialMPZ_valid _)
          (fun _ _ _ => by simp [LeanCodegen.Runtime.HeapObject.initialMPZ])
      exact ⟨_, finalMemory, laterAllocation, traces, steps, extension,
        preservation.preservesReservedBlocks valid, laterRelation,
        grows large rfl relation holds extension laterNext preservation
          (by rw [mapped]; exact mpz),
        allocated, typed⟩

/-- **The premise `reads` of `clightCallRunAt` at the ghost of the route.** At a world that
`AllocationStateRelation` relates to `memory` where `MpzTied (MpzGhost.withWord entry entryHeap)
entry` holds, the ghost `MpzGhost.withWord entry entryHeap` admits the contracts of every family
(`Contract.Family.withWord_admits`: the blocks of the entry world stay valid) and ties the source
heap (`MpzTied.of_preservesExistingBlocks`) in every memory that preserves the blocks of
`memory`. -/
theorem mpzTied_reads {S K : Type} (family : Contract.Family S K) {entry : BlockAllocation}
    {entryHeap : LeanCodegen.Runtime.Heap} {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {state : LeanCodegen.Runtime.State} {memory laterMemory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (tied : MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    family.Admits (MpzGhost.withWord entry entryHeap) laterMemory ∧
      (MpzGhost.withWord entry entryHeap).Ties allocation state.heap laterMemory := by
  have framed := MpzGhost.withWord_framed entry entryHeap
  refine ⟨family.withWord_admits fun address below => ?_,
    (MpzTied.of_preservesExistingBlocks framed relation tied
      (BlockAllocation.Extends.refl allocation) preserved).2⟩
  rw [← tied.1.toBlock_eq below]
  apply preserved.validBlock
  unfold Memory.State.validBlock
  rw [relation.targetNext_eq]
  exact allocation.embedding.maps_below (Nat.lt_of_lt_of_le below tied.1.sourceBound)

/-- **The premise `grows` of `clightCallRunAt` at the ghost of the route.** When
`MpzTied (MpzGhost.withWord entry entryHeap) entry` holds at a world that
`AllocationStateRelation` relates to `memory`, it holds after the allocation of an MPZ object
holding `value` at every world that extends the world by one source address mapped to a block that
the ghost reads as `value`, in every memory that preserves the blocks: the tie carries across the
fresh object (`MpzGhost.Ties.of_mpzGrown` at `MpzGrown.allocate`). -/
theorem mpzTied_grows {object : LeanCodegen.Runtime.HeapObject} {value : Int}
    (holding : object.payload = .mpz value) {entry : BlockAllocation}
    {entryHeap : LeanCodegen.Runtime.Heap} {projectionIds : ProjectionHeaderClight.Identifiers}
    {reserved : Block → Prop} {allocation laterAllocation : BlockAllocation}
    {state : LeanCodegen.Runtime.State} {memory laterMemory : Memory.State}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (tied : MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (laterNext : laterAllocation.sourceNext = allocation.sourceNext + 1)
    (preserved : memory.PreservesExistingBlocks laterMemory)
    (reading : (MpzGhost.withWord entry entryHeap).mpzOf laterMemory
      (laterAllocation.embedding allocation.sourceNext) = some value) :
    MpzTied (MpzGhost.withWord entry entryHeap) entry laterAllocation (state.allocate object).1
      laterMemory := by
  have framed := MpzGhost.withWord_framed entry entryHeap
  refine ⟨tied.1.trans extension,
    MpzGhost.Ties.of_mpzGrown tied.2 (fun _ _ found => relation.heapAddressBelow found)
      relation.sourceNext_eq extension (MpzGrown.allocate _ _) (fun address below => ?_)
      (fun address stored storedValue above laterBelow found payload => ?_)⟩
  · have valid : memory.validBlock (allocation.embedding address) := by
      unfold Memory.State.validBlock
      rw [relation.targetNext_eq]
      exact allocation.embedding.maps_below below
    exact framed.agrees (preserved.agrees _ valid)
  · have fresh : address = state.next := by
      rw [relation.sourceNext_eq]
      rw [laterNext] at laterBelow
      exact Nat.le_antisymm (Nat.le_of_lt_succ laterBelow) above
    subst fresh
    rw [LeanCodegen.Runtime.State.allocate_lookup] at found
    cases found
    rw [holding] at payload
    cases payload
    rw [← relation.sourceNext_eq] at reading
    exact reading

/--
**The non-vacuity of `clightCallRunAt`: its premises hold at the ghost of the route.** At the
memory-reading invariant `MpzTied (MpzGhost.withWord entry entryHeap) entry` and the ghost
`MpzGhost.withWord entry entryHeap` (which has the frame law, `MpzGhost.withWord_framed`), every
source step of the operation has a `ClightCallRunAt` of the function: `mpzTied_reads` gives
`reads`, `MpzTied.of_preservesExistingBlocks` gives `keeps` and `mpzTied_grows` gives `grows`.
-/
theorem clightCallRunAt_mpzTied {op : Contract.NatArith} (stepped : op.Stepped)
    {function : Clight.Function} {entry : BlockAllocation} {entryHeap : LeanCodegen.Runtime.Heap}
    (returns : ReturnsApply program runtime (MpzGhost.withWord entry entryHeap) op function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : LeanCodegen.Runtime.Value → Prop} {va vb result : LeanCodegen.Runtime.Value}
    {state finalState : LeanCodegen.Runtime.State}
    (step : Source.Model.Prim op.source [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds function resultTyped [va, vb] state finalState result :=
  clightCallRunAt stepped returns
    (fun _ _ _ _ relation tied preserved =>
      mpzTied_reads Contract.NatArith.family relation tied preserved)
    (MpzTied.of_preservesExistingBlocks (MpzGhost.withWord_framed entry entryHeap))
    (fun _ _ allocates _ _ _ _ _ relation tied extension laterNext preserved reading => by
      subst allocates
      exact mpzTied_grows rfl relation tied extension laterNext preserved reading)
    step typed

/-- A source step of an operation with one has two arguments. -/
theorem arguments_of_prim {op : Contract.NatArith} (stepped : op.Stepped)
    {arguments : List LeanCodegen.Runtime.Value} {state finalState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (step : Source.Model.Prim op.source arguments state finalState result) :
    ∃ va vb, arguments = [va, vb] := by
  generalize named : op.source = name at step
  cases step with
  | row call =>
    subst named
    rcases stepped with rfl | rfl | rfl <;>
      exact absurd (Source.Model.rowCall?_mem call) (by decide +kernel)
  | cAlias aliased ne _ =>
    subst named aliased
    rcases stepped with rfl | rfl | rfl <;> exact absurd (by decide +kernel) ne
  | uintToNat kind =>
    subst named
    rcases stepped with rfl | rfl | rfl <;>
      exact absurd (Source.ScalarKind.mem_narrowToNatNames kind) (by decide +kernel)
  | uintOfNat kind =>
    subst named
    rcases stepped with rfl | rfl | rfl <;>
      exact absurd (Source.ScalarKind.ofNatName_mem kind) (by decide +kernel)
  | intOfInt kind =>
    subst named
    rcases stepped with rfl | rfl | rfl <;>
      exact absurd (Source.ScalarKind.ofIntName_mem kind) (by decide +kernel)
  | intArith =>
    rcases stepped with rfl | rfl | rfl <;>
      exact absurd named (Source.Model.IntOp.name_ne (by decide +kernel))
  | _ =>
    first
      | exact ⟨_, _, rfl⟩
      | (rcases stepped with rfl | rfl | rfl <;> exact absurd named (by decide))
      | (subst named
         rcases stepped with rfl | rfl | rfl <;>
           cases ‹Source.ScalarKind› <;> exact absurd ‹_ = _› (by decide +kernel))

/-- The Clight function `function` of an operation `op`: every name whose canonical name
(`Source.canonical`) is the source name of `op` maps to `function`, and no other name maps to a
function. -/
def functions (op : Contract.NatArith) (function : Clight.Function) :
    Lean.Name → Option Clight.Function :=
  fun name => if Source.canonical name = op.source then some function else none

/--
**An operation refines on the call route under the memory-reading invariant.** Under the
premises of `clightCallRunAt_mpzTied`, for every module `P` that declares no name whose canonical
name is the source name of `op` (`undeclared`), the typed calls of the modeled externs
(`Source.Model.prim`) refine over `functions op function` under
`MpzTied (MpzGhost.withWord entry entryHeap) entry` (`CallsRefineAt`): a call of the source name,
or of another constant with its C function (`Source.Model.Prim.toCanonical`), keeps the locals of
the caller, and `clightCallRunAt_mpzTied` runs it on Clight, including the call that allocates an
MPZ object.
-/
theorem callsRefineAt_prim {op : Contract.NatArith} (stepped : op.Stepped)
    {function : Clight.Function} {entry : BlockAllocation} {entryHeap : LeanCodegen.Runtime.Heap}
    (returns : ReturnsApply program runtime (MpzGhost.withWord entry entryHeap) op function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ op.source) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds P (functions op function) Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  unfold functions at mapped
  split at mapped
  case isFalse => cases mapped
  case isTrue named =>
    cases mapped
    have step : Source.Model.Prim op.source arguments state finalState result := by
      rw [← named]
      exact Source.Model.Prim.toCanonical call
    obtain ⟨va, vb, rfl⟩ := arguments_of_prim stepped step
    obtain ⟨_, _, -, -, evaluation⟩ := Contract.NatArith.prim_inv stepped step
    refine ⟨?_, clightCallRunAt_mpzTied stepped returns step ?_⟩
    · cases evaluation <;> exact fun _ => rfl
    · rintro ⟨d, member, declared⟩
      exact (undeclared d member (by rw [declared]; exact named)).elim

/-- The operation of `Contract.NatArith` of a kind of `NatArithClight.Kind`. -/
def kindOp : NatArithClight.Kind → Contract.NatArith
  | .add => .add
  | .sub => .sub

/-- The identifiers of `lean_nat_add` in `LP64ClightContext.context`
(`NatArithClight.addIdentifiersIn`). -/
def lp64AddIdentifiers : NatAddClight.Identifiers where
  isScalar := LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName
  unbox := LP64ClightContext.sourceIdentifier NatCompareClight.unboxName
  usizeToNat := LP64ClightContext.sourceIdentifier "lean_usize_to_nat"
  big := LP64ClightContext.sourceIdentifier NatArithClight.Kind.add.bigName
  first := LP64ClightContext.sourceIdentifier "a1"
  second := LP64ClightContext.sourceIdentifier "a2"
  firstUnboxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_unbox"
  secondUnboxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_second_unbox"
  sumTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_sum"
  callTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_call"
  firstScalarTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_scalar"
  scalarsTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_scalars"
  secondScalarTemporary :=
    LP64ClightContext.sourceIdentifier "lean_header_temporary_second_scalar"

/-- The identifiers of `lean_nat_sub` in `LP64ClightContext.context`
(`NatArithClight.subIdentifiersIn`). -/
def lp64SubIdentifiers : NatSubClight.Identifiers where
  isScalar := LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName
  unbox := LP64ClightContext.sourceIdentifier NatCompareClight.unboxName
  box := LP64ClightContext.sourceIdentifier "lean_box"
  big := LP64ClightContext.sourceIdentifier NatArithClight.Kind.sub.bigName
  first := LP64ClightContext.sourceIdentifier "a1"
  second := LP64ClightContext.sourceIdentifier "a2"
  firstValue := LP64ClightContext.sourceIdentifier "n1"
  secondValue := LP64ClightContext.sourceIdentifier "n2"
  firstUnboxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_unbox"
  secondUnboxTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_second_unbox"
  zeroTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_zero"
  differenceTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_difference"
  callTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_call"
  firstScalarTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_first_scalar"
  scalarsTemporary := LP64ClightContext.sourceIdentifier "lean_header_temporary_scalars"
  secondScalarTemporary :=
    LP64ClightContext.sourceIdentifier "lean_header_temporary_second_scalar"

/-- The Clight1 function of a kind at the LP64 identifiers. -/
def lp64Function : NatArithClight.Kind → Clight.Function
  | .add =>
    NatAddClight.clight1NatAddFunction Contract.NatComparison.objectPointer lp64AddIdentifiers
  | .sub =>
    NatSubClight.clight1NatSubFunction Contract.NatComparison.objectPointer lp64SubIdentifiers

/-- At `LP64ClightContext.context`, the definitions of `kind` are the external of the contract
of its slow path, `RuntimeHeaderClight.externalFundef` of the spec of
`Contract.NatArith.family.entry (.big (kindOp kind))`, at the identifier of `kind.bigName`, and
the Clight1 function `lp64Function kind` at the identifier of `kind.symbol`. -/
theorem kindDefinitions_lp64 (kind : NatArithClight.Kind) :
    NatArithClight.kindDefinitions LP64ClightContext.context kind =
      .ok [(LP64ClightContext.sourceIdentifier kind.bigName, .function
          (RuntimeHeaderClight.externalFundef LP64ClightContext.context
            (Contract.NatArith.family.entry (.big (kindOp kind))).spec)),
        (LP64ClightContext.sourceIdentifier kind.symbol,
          .function (.internal (lp64Function kind)))] := by
  cases kind <;> rfl

/-- The identifiers of the initialization slice (`lean_box` and its parameter) that
`RuntimeHeaderClight.identifiers` builds for `LP64ClightContext.context`. -/
def lp64InitializationIds : InitializationHeaderClight.Identifiers :=
  LeanCodegen.EndToEnd.okValue (RuntimeHeaderClight.identifiers LP64ClightContext.context)
    (by decide +kernel)

/-- The identifiers of the literal slice (`lean_usize_to_nat`, its parameter, its temporaries
and `lean_big_usize_to_nat`) that `LiteralInlineClight.identifiers` builds for
`LP64ClightContext.context`. -/
def lp64LiteralIds : LiteralInlineClight.Identifiers :=
  LeanCodegen.EndToEnd.okValue (LiteralInlineClight.identifiers LP64ClightContext.context)
    (by decide +kernel)

/-- The definition of `lean_unbox` that `Slice` takes, at the identifier of
`NatCompareClight.unboxName`: in the LP64 header (`false`) the external of the contract
`Contract.unboxEntry`, in the generated-main inline header (`true`) the Clight1 body
`Clight1Header.unboxFunction` at its identifiers. -/
def unboxDefinition : Bool → Clight.GlobDef
  | false => .function
      (RuntimeHeaderClight.externalFundef LP64ClightContext.context Contract.unboxEntry.spec)
  | true => .function
      (.internal (Clight1Header.unboxFunction Program.GeneratedMainInlineHeader.identifiers))

/-- The program facts of the Clight1 body of `kind` at the LP64 identifiers (`lp64Function`):
distinct definition names; the adapted external `lean_is_scalar`; the header's `lean_unbox`, the
external of `Contract.unboxEntry` or the Clight1 body of the inline header (`unboxDefinition`);
the external `lean_nat_big_add` or `lean_nat_big_sub` of the contract of the slow path of
`kind`; and the header's `lean_usize_to_nat` (the Clight1 body over `lp64InitializationIds` and
`lp64LiteralIds`), `lean_box` (the Clight1 body over `lp64InitializationIds`) and external
`lean_big_usize_to_nat` (the contract's `Contract.NatArith.family.entry .usizeToNat`).
`lean_nat_sub` calls neither `lean_usize_to_nat` nor `lean_big_usize_to_nat`; the LP64 and the
inline header define both in every program. -/
structure Slice (program : CheckedProgram) (kind : NatArithClight.Kind) : Prop where
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  isScalarMember :
    (LP64ClightContext.sourceIdentifier NatCompareClight.isScalarName,
        .function (AdaptedHeader.isScalarFundef Contract.NatComparison.objectPointer)) ∈
      program.input.definitions
  unboxMember : ∃ inline,
    (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName, unboxDefinition inline) ∈
      program.input.definitions
  bigMember :
    (LP64ClightContext.sourceIdentifier kind.bigName, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.NatArith.family.entry (.big (kindOp kind))).spec)) ∈
      program.input.definitions
  usizeToNatMember :
    (lp64LiteralIds.usizeToNat, .function (.internal
        (Clight1.LiteralHeader.usizeToNatFunction LP64ClightContext.context
          lp64InitializationIds lp64LiteralIds))) ∈
      program.input.definitions
  boxMember :
    (lp64InitializationIds.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context
          lp64InitializationIds))) ∈
      program.input.definitions
  bigUSizeToNatMember :
    (lp64LiteralIds.bigUSizeToNat, .function
        (RuntimeHeaderClight.externalFundef LP64ClightContext.context
          (Contract.NatArith.family.entry .usizeToNat).spec)) ∈
      program.input.definitions

/-- The call of `lean_unbox` in the Clight1 body of `kind` at the LP64 identifiers, in every
program with the slice of `kind`, at every runtime that includes the contracts of the layer: the
external of `Contract.unboxEntry` (`Unbox.UnboxCall.external`) or the Clight1 body of the inline
header (`Unbox.UnboxCall.internal`), as the slice defines it. -/
theorem Slice.unboxCall {kind : NatArithClight.Kind} (slice : Slice program kind)
    {ghost : MpzGhost} (layer : ContractLayer.Includes runtime ghost) :
    Unbox.UnboxCall program runtime (lp64Function kind)
      (LP64ClightContext.sourceIdentifier NatCompareClight.unboxName)
      (objectPointer Program.GeneratedMainInlineHeader.identifiers) := by
  obtain ⟨inline, member⟩ := slice.unboxMember
  cases inline
  · exact .external ⟨slice.namesNodup, member, by cases kind <;> decide +kernel⟩ layer
  · exact .internal (headerIds := Program.GeneratedMainInlineHeader.identifiers) rfl
      ⟨slice.namesNodup, member, by cases kind <;> decide +kernel⟩

/-- **The premise `returns` from the program facts.** In every program with the slice of `kind`
(`Slice`), at every runtime that includes the adapted `lean_is_scalar`, the contracts of the
layer (the header's `lean_unbox`) and the contracts of `Contract.NatArith.family` at a ghost
with the frame law, the Clight1 body of `kind` at the LP64 identifiers returns the number of
its operation on every pair of numbers that the ghost reads (`ReturnsApply`): `natAdd_callReturn`
and `natSub_callReturn` with the call of `lean_unbox` of `Slice.unboxCall`. -/
theorem Slice.returnsApply {kind : NatArithClight.Kind} (slice : Slice program kind)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (layer : ContractLayer.Includes runtime ghost)
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    (framed : ghost.Framed) :
    ReturnsApply program runtime ghost (kindOp kind) (lp64Function kind) := by
  cases kind
  · exact fun _ _ _ _ memory reads =>
      natAdd_callReturn (ids := lp64AddIdentifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) lp64InitializationIds
        (literalIds := lp64LiteralIds) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel)
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        (slice.unboxCall layer)
        ⟨slice.namesNodup, slice.usizeToNatMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.bigUSizeToNatMember, by decide +kernel⟩
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩ rfl
        isScalar contracts framed memory reads
  · exact fun _ _ _ _ memory reads =>
      natSub_callReturn (ids := lp64SubIdentifiers)
        (headerIds := Program.GeneratedMainInlineHeader.identifiers) lp64InitializationIds
        (by decide +kernel)
        ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
        (slice.unboxCall layer)
        ⟨slice.namesNodup, slice.boxMember, by decide +kernel⟩ rfl
        ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩
        isScalar contracts framed memory reads

end LeanCodegen.Tactic.Header.NatArithRun

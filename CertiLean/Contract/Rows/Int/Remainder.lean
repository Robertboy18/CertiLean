/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Int.ArithRun
public import CertiLean.Contract.Rows.Nat.Remainder

/-!
# `lean_int_mod` and `lean_int_emod` on a big integer by the tagged zero: the retained call

On a big first argument and the tagged zero, the Clight1 remainders `lean_int_mod` and
`lean_int_emod` (`IntArithClight.Division.function` at `.tmod` and `.emod`, lean.h:2076-2098 and
:2143-2173) call their slow paths `lean_int_big_mod` and `lean_int_big_emod`, which return that
argument itself after one more reference
(`Contract.Effect.remainder`, `lean_inc(a1); return a1;`). The store of the count changes a block
of the memory, so `IntArithBig.CallReturnsInt` does not state this call;
`NatRemainder.CallRetainsNat`, which names no contract, does. Here:

* `intRemainder_callRetains`: the Clight1 function of either remainder on a heap object by the
  tagged zero, under the contract of its slow path, in every program with these call targets
  (`NatArithBig.heap_callRun`).
* `IntRetainsApply` and `intRemainder_retainsApply`: the retained call at every block whose object
  the ghost reads as an `Int`, and either remainder as one.
* `effect_built`: on every pair of concrete values related to source values that the source step
  does not retain (`Source.Model.IntOp.retained?`), the runtime call builds its result.
* `intRemainder_clightCallRunAt`: a source step of `Int.tmod` or `Int.emod` (or of any other
  operation of `Contract.IntArith`) has a `ClightCallRunAt` of every function that returns the
  result of the operation on the built pairs (`IntArithRun.clightCallRunAt_ofResult`) and retains
  its first argument on the others (`NatRemainder.retained_callRunAt_of`).
* `MpzCounted.intRetainedReads`: the premise `retainedReads` of `intRemainder_clightCallRunAt` at
  the counted invariant `NatRemainder.MpzCounted`, for every program.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.IntRemainder

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.IntArithClight (Identifiers DivisionIdentifiers Division)
open CertiLean.Source.Model (IntSmall intObject)
open CertiLean.Tactic.Header.NatArithBig (HeapPair heap_callRun)
open CertiLean.Tactic.Header.IntArithBig (CallReturnsInt)
open CertiLean.Tactic.Header.NatRemainder (CallRetainsNat MpzCounted)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- **`lean_int_mod` and `lean_int_emod` on a heap object by the tagged zero, under the contract
of the slow path.** For each remainder `op` (`op.quotient = false`), in every program whose
`lean_is_scalar` at `ids.isScalar` is the adapted external and whose `big` names the external of
the contract of `big op.contract` of `Contract.IntArith.family` (`ExternalTarget`), at every
runtime that includes the adapted `lean_is_scalar` and the contracts of the family at `ghost`, the
Clight1 function of `op` with duplicate-free parameter and local variable names, called on the
object at `block`, valid in `memory`, and the tagged zero, returns that object itself, its count
incremented once (`CallRetainsNat`), when every memory that preserves the blocks of `memory`
admits the contracts, reads the object as an `Int` and has its count writable
(`Contract.CountReady`). -/
theorem intRemainder_callRetains (op : Division) (remainder : op.quotient = false)
    {ids : Identifiers} {d : DivisionIdentifiers} {headerIds : InlineHeaderClight.Identifiers}
    {big : Clight.Ident}
    (names_nodup : (ids.first :: ids.second :: (op.variables d).map Prod.fst).Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big) big
      (Contract.IntArith.family.entry (.big op.contract)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    {block : Block} {a : Int} (memory : Memory.State) (valid : memory.validBlock block)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧
        ghost.intOf later (.pointer block Offset.zero) = some a ∧
        Contract.CountReady later (.pointer block Offset.zero)) :
    CallRetainsNat program runtime ghost (op.function (objectPointer headerIds) ids d big)
      [.pointer block Offset.zero, .long (taggedWord 0)] memory (.pointer block Offset.zero) := by
  have heap : HeapPair (.pointer block Offset.zero) (.long (taggedWord 0)) :=
    .inl ⟨block, Offset.zero, rfl, rfl⟩
  have effect : Contract.IntArith.family.effect (.big op.contract)
      [.pointer block Offset.zero, .long (taggedWord 0)] = .retained (.pointer block Offset.zero) := by
    cases op
    all_goals first
      | exact absurd remainder (by decide)
      | simp [Contract.IntArith.family, Contract.IntArith.Slow.effect,
          Contract.IntArith.effect, Division.contract, Contract.Effect.remainder]
  have readZero : ghost.intOf memory (.long (taggedWord 0)) = some 0 := by
    have read := Contract.IntArith.intOf_tagged ghost memory (i := 0) (by decide)
    rwa [show Source.Model.intPayload 0 = 0 by decide] at read
  obtain ⟨bodyMemory, result, callMemory, finalMemory, bodyPreservation, ⟨rfl, retains⟩,
      finalAgrees, frontier, -, steps⟩ :=
    heap_callRun (program := program) (function := op.function (objectPointer headerIds) ids d big)
      rfl rfl rfl names_nodup isScalarTarget bigTarget isScalar
      heap (fun _ => rfl) (fun _ => rfl) memory
      (fun later result callMemory => result = .pointer block Offset.zero ∧
        Contract.Retains ghost later (.pointer block Offset.zero) result callMemory)
      fun later preservation => by
        obtain ⟨admits, readX, ready⟩ := reads later preservation
        have laterZero : ghost.intOf later (.long (taggedWord 0)) = some 0 := by
          have read := Contract.IntArith.intOf_tagged ghost later (i := 0) (by decide)
          rwa [show Source.Model.intPayload 0 = 0 by decide] at read
        obtain ⟨result, callMemory, external, returns⟩ :=
          Contract.IntArith.family.call_returns contracts admits
            (s := .big op.contract)
            (arguments := [.pointer block Offset.zero, .long (taggedWord 0)])
            ⟨_, _, a, 0, rfl, heap.not_tagged, readX, laterZero, rfl⟩
            (by rw [effect]; exact ready)
        rw [effect] at returns
        have retains : Contract.Retains ghost later (.pointer block Offset.zero) result
            callMemory := returns.2
        obtain ⟨equal, ⟨counted, same, increment⟩, -⟩ := retains
        cases same
        subst equal
        refine ⟨_, callMemory, external, Nat.le_of_eq (by rw [increment.nextBlock_eq]),
          fun other fresh _ => ?_, rfl, rfl, returns.2⟩
        obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := increment
        · exact Memory.State.store_agreesAt_of_ne
            (fun same => fresh (by rw [same]; exact valid)) stored
        · exact Memory.State.AgreesAt.refl _ _
  exact ⟨bodyMemory, callMemory, finalMemory, bodyPreservation, retains, finalAgrees, frontier,
    steps⟩

/-- The call of `function` on the object at every block valid in `memory` that the ghost reads as
the `Int` `a` with a writable count in every memory that preserves the blocks of `memory`, where
the ghost also admits the contracts of `Contract.IntArith.family`, and on the tagged zero,
returns the object itself (`CallRetainsNat`). -/
def IntRetainsApply (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ghost : MpzGhost) (function : Clight.Function) : Prop :=
  ∀ ⦃block : Block⦄ ⦃a : Int⦄ (memory : Memory.State), memory.validBlock block →
    (∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.IntArith.family.Admits ghost later ∧
        ghost.intOf later (.pointer block Offset.zero) = some a ∧
        Contract.CountReady later (.pointer block Offset.zero)) →
      CallRetainsNat program runtime ghost function
        [.pointer block Offset.zero, .long (taggedWord 0)] memory (.pointer block Offset.zero)

/-- `intRemainder_callRetains` at every block: the Clight1 function of each remainder in every
program with these call targets is an `IntRetainsApply`. -/
theorem intRemainder_retainsApply (op : Division) (remainder : op.quotient = false)
    {ids : Identifiers} {d : DivisionIdentifiers} {headerIds : InlineHeaderClight.Identifiers}
    {big : Clight.Ident}
    (names_nodup : (ids.first :: ids.second :: (op.variables d).map Prod.fst).Nodup)
    (isScalarTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program (op.function (objectPointer headerIds) ids d big) big
      (Contract.IntArith.family.entry (.big op.contract)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost) :
    IntRetainsApply program runtime ghost (op.function (objectPointer headerIds) ids d big) :=
  fun _ _ memory valid reads =>
    intRemainder_callRetains op remainder names_nodup isScalarTarget bigTarget isScalar contracts
      memory valid reads

/-- **The runtime call builds its result on every pair that the source step does not retain.**
On concrete values `x` and `y` related to `vx` and `vy`, where `vy` represents an `Int` and
`op.intOp.retained? [vx, vy] = none`, the effect of `op` is `built`: a retained `x` is a pointer,
so `vx` is a heap object, and `Contract.IntArith.retained?_iff_effect` makes the source step
retain it. -/
theorem effect_built (op : Contract.IntArith) {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {j : Int} {vx vy : SourceValue} {x y : Value}
    (rx : allocation.ValueRelation vx x) (ry : allocation.ValueRelation vy y)
    (int : Source.Model.IntRep state j vy) (none : op.intOp.retained? [vx, vy] = none) :
    op.effect x y = .built := by
  cases effect : op.effect x y with
  | built => rfl
  | retained v =>
      obtain rfl : v = x := by
        cases op <;> first
          | exact (Contract.Effect.remainder_retained effect).1
          | cases effect
      have representation := rx.representation
      cases representation with
      | heap address =>
          have retained := (op.retained?_iff_effect rx ry int).2 ⟨rfl, effect⟩
          rw [none] at retained
          cases retained
      | _ =>
          cases op <;> simp only [Contract.IntArith.effect] at effect <;>
            first
              | cases effect
              | (unfold Contract.Effect.remainder at effect
                 split at effect <;> simp_all)
  | consumed v =>
      cases op <;> simp only [Contract.IntArith.effect] at effect <;>
        first
          | cases effect
          | (unfold Contract.Effect.remainder at effect
             split at effect <;> (try split at effect) <;> cases effect)

/--
**A Clight function of an `Int` operation refines its source step, retained arguments included,
under every invariant that the call keeps.** Let the call of `function` return `op.apply a b` on
every pair where the runtime call builds its result (`returns`) and return its first argument
itself by the tagged zero (`retains`). Then a source step of the extern of `op` from `state` to
`finalState` with the result `result` has a `ClightCallRunAt good` of `function`, for every
invariant `good` with:
* the premises `reads`, `keeps` and `grows` of `IntArithRun.clightCallRunAt`, for a built result;
* the premises `reads` and `keeps` of `NatRemainder.retained_callRunAt` at the address of a heap
  first argument (`retainedReads` reads it as an `Int`; `retainedKeeps` holds after the source
  increment of the object), for the retained result of `Int.tmod` and `Int.emod`.
-/
theorem intRemainder_clightCallRunAt (op : Contract.IntArith)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {ghost : MpzGhost}
    (returns : ∀ ⦃x y : Value⦄ ⦃a b : Int⦄ (memory : Memory.State), op.effect x y = .built →
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.IntArith.family.Admits ghost later ∧ ghost.intOf later x = some a ∧
          ghost.intOf later y = some b) →
        CallReturnsInt program runtime ghost function [x, y] memory (op.apply a b))
    (retains : IntRetainsApply program runtime ghost function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (reads : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → memory.PreservesExistingBlocks laterMemory →
          Contract.IntArith.family.Admits ghost laterMemory ∧
            ghost.Ties allocation state.heap laterMemory)
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
          memory.PreservesExistingBlocks laterMemory → good laterAllocation state laterMemory)
    (grows : ∀ ⦃i : Int⦄, ¬ IntSmall i →
      finalState = (state.allocate (intObject i)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → allocation.Extends laterAllocation →
            laterAllocation.sourceNext = allocation.sourceNext + 1 →
              memory.PreservesExistingBlocks laterMemory →
                ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
                  some i →
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation finalState laterMemory)
    (retainedReads : ∀ ⦃address : SourceAddress⦄ ⦃a : Int⦄, va = .heap address →
      Source.Model.IntRep state a va →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → memory.PreservesExistingBlocks laterMemory →
            Contract.IntArith.family.Admits ghost laterMemory ∧
              ghost.intOf laterMemory (.pointer (allocation.embedding address) Offset.zero) =
                some a ∧
              Contract.CountReady laterMemory
                (.pointer (allocation.embedding address) Offset.zero))
    (retainedKeeps : ∀ ⦃address : SourceAddress⦄, va = .heap address →
      CertiLean.Runtime.Increment (.heap address) 1 true false state finalState →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory bodyMemory callMemory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → allocation.Extends laterAllocation →
            (∀ a', a' < allocation.sourceNext →
              laterAllocation.embedding a' = allocation.embedding a') →
            memory.PreservesExistingBlocks bodyMemory →
            Contract.Retains ghost bodyMemory (.pointer (allocation.embedding address) Offset.zero)
              (.pointer (allocation.embedding address) Offset.zero) callMemory →
            (∀ block, memory.validBlock block → callMemory.AgreesAt laterMemory block) →
            laterMemory.nextBlock = callMemory.nextBlock →
            AllocationStateRelation projectionIds reserved laterAllocation finalState
              laterMemory →
              good laterAllocation finalState laterMemory)
    (step : Source.Model.Prim op.intOp.name [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped [va, vb] state
      finalState result := by
  obtain ⟨is, i, reps, evaluation, hr⟩ := Source.Model.Prim.intArith_inv step
  obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, Source.Model.IntRep state a va ∧
      Source.Model.IntRep state b vb ∧ is = [a, b] := by
    cases reps with
    | cons ha rest =>
        cases rest with
        | cons hb rest =>
            cases rest
            exact ⟨_, _, ha, hb, rfl⟩
  obtain rfl : i = op.apply a b :=
    Option.some.inj (evaluation.symm.trans (op.intOp_agrees a b).2)
  unfold Source.Model.IntOp.Result at hr
  split at hr
  · next address retained =>
      obtain ⟨rfl, increment⟩ := hr
      obtain ⟨-, same⟩ := Source.Model.IntOp.retained?_some retained
      obtain ⟨rfl, rfl⟩ : va = .heap address ∧ vb = .tagged 0 := by simpa using same
      exact NatRemainder.retained_callRunAt_of
        (fun _ _ memory relation holds valid =>
          retains memory valid fun _ preserved => retainedReads rfl ha relation holds preserved)
        (retainedKeeps rfl increment) increment typed
  · next none =>
      refine IntArithRun.clightCallRunAt_ofResult
        (fun _ allocation memory _ relation holds related => ?_) keeps grows hr typed
      cases related with
      | cons rx rest =>
          cases rest with
          | cons ry rest =>
              cases rest
              exact returns memory (effect_built op rx ry hb none) fun _ preserved => by
                obtain ⟨admits, ties⟩ := reads relation holds preserved
                exact ⟨admits, MpzGhost.intOf_of_intRep ties ha rx,
                  MpzGhost.intOf_of_intRep ties hb ry⟩

/-- At `MpzCounted ghost entry`, a heap argument that represents the `Int` `a` is read as `a`
and has a writable count at every memory that preserves the existing blocks, where the ghost
admits the contracts of `Contract.IntArith.family` (`admits`): the tie at that memory
(`MpzTied.of_preservesExistingBlocks`, for a ghost with the frame law) reads it
(`MpzGhost.intOf_of_intRep`), and `NatRemainder.countReady_of_preserved` carries its count. It is
the `retainedReads` premise of `intRemainder_clightCallRunAt` at this invariant. -/
theorem _root_.CertiLean.Tactic.Header.NatRemainder.MpzCounted.intRetainedReads
    {ghost : MpzGhost} (framed : ghost.Framed)
    {entry : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}
    {state : CertiLean.Runtime.State} {address : SourceAddress} {a : Int}
    (rep : Source.Model.IntRep state a (.heap address)) ⦃reserved : Block → Prop⦄
    ⦃allocation : BlockAllocation⦄ ⦃memory laterMemory : Memory.State⦄
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (counted : MpzCounted ghost entry allocation state memory)
    (preserved : memory.PreservesExistingBlocks laterMemory)
    (admits : Contract.IntArith.family.Admits ghost laterMemory) :
    Contract.IntArith.family.Admits ghost laterMemory ∧
      ghost.intOf laterMemory (.pointer (allocation.embedding address) Offset.zero) = some a ∧
      Contract.CountReady laterMemory (.pointer (allocation.embedding address) Offset.zero) := by
  have tied := MpzTied.of_preservesExistingBlocks framed relation counted.1
    (BlockAllocation.Extends.refl allocation) preserved
  rcases id rep with ⟨-, same⟩ | ⟨-, _, _, same, found, -⟩
  · cases same
  · cases same
    exact ⟨admits, MpzGhost.intOf_of_intRep tied.2 rep ⟨.heap address,
        relation.heapAddressBelow found⟩,
      NatRemainder.countReady_of_preserved (relation.heapBlockValid found) preserved
        (counted.2 found)⟩

end CertiLean.Tactic.Header.IntRemainder

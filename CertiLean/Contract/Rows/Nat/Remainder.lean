/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Nat.ArithRun

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# `lean_nat_mod` on a big number by the tagged zero: the retained call

On a big first argument and the tagged zero, the Clight1 `lean_nat_mod`
(`NatArithClight.Division.function` at `.mod`, lean.h:1794-1805) calls its slow path
`lean_nat_big_mod`, which returns that argument itself after one more reference
(`Contract.Effect.remainder`, `lean_inc(a1); return a1;`). The store of the count changes a block of
the memory, so the existing blocks are not preserved and `NatArithBig.CallReturnsNat` does not
state this call. Here:

* `CallRetainsNat`: the call of a function returns `v` itself, and its memory after the slow path
  is the memory at the call with the count of `v` incremented (`Contract.Retains`).
* `natRemainder_callRetains`: the Clight1 `lean_nat_mod` on a heap object by the tagged zero,
  under the contract of `lean_nat_big_mod`, in every program with these call targets: it is the
  case that `NatDivision.natDivision_callReturn` excludes (`built`). Its run is
  `NatArithBig.heap_callRun`, whose slow path may write the blocks of the call.
* `relation_ofAgreesAt`: `AllocationStateRelation` at a memory with the same frontier that agrees
  on the block of every source address.
* `retained_relation`: the world relation after such a call, from the source increment of the
  returned object and the memories of `CallRetainsNat`.
* `RetainsApply` and `natRemainder_retainsApply`: the retained call at every block, and
  `lean_nat_mod` as one.
* `retained_callRunAt_of`: a `ClightCallRunAt` of every function whose call on the object and the
  tagged zero is a `CallRetainsNat`, for the source increment of `.heap address` by one, under
  every invariant that it keeps.
* `retained_callRunAt`: a `ClightCallRunAt` of a `RetainsApply` function for the source increment
  of `.heap address` by one on `[.heap address, .tagged 0]`, under every invariant that it keeps.
* `remainder_built`: on every pair of concrete values related to source values that the source
  step of `Nat.mod` does not retain (`Source.Model.natModRetained?`), the C remainder builds its
  result.
* `prim_natMod_inv`: a source step of `Nat.mod` is the remainder of two numbers (`NatModResult`).
* `natMod_clightCallRunAt`: a source step of `Nat.mod` has a `ClightCallRunAt` of every function
  that returns the remainder on the built pairs and retains its first argument on the others.
* `MpzCounted`: the memory-reading invariant `MpzTied` with a ready count (a count word that is 0 or
  writable, `Contract.CountReady`) at the block of every source object; `countReady_of_agreesAt`,
  `countReady_of_preserved` and `countReady_of_incrementMemory` carry a count, `increment_heap` the
  objects of an increment.
* `MpzCounted.of_preservesExistingBlocks`, `MpzCounted.retainedReads`, `MpzCounted.retainedKeeps`
  and `MpzCounted.grows`: the premises `keeps`, `retainedReads`, `retainedKeeps` and `grows` of
  `natMod_clightCallRunAt` at this invariant, for every program.
* `MpzCounted.of_countsReady`: `MpzCounted` from the tie and `CountsReady` of the counted steps.
* `natMod_countedCallRunAt`: at the ghost of the route and `MpzCounted`, a source step of
  `Nat.mod` has a `ClightCallRunAt` of every such function (the count of a fresh result comes
  from the call).
* `prim_natMod_arguments` and `natModResult_read`: a source step of `Nat.mod` has two arguments,
  and its result keeps the locals.
* `callsRefineAt_natMod`: every function with a `ClightCallRunAt` of each source step of `Nat.mod`
  refines the declaration of `Nat.mod` in `NatArithRun.functions`.
* `NatArithRun.Slice.retainsApply`: the `lean_nat_mod` of every slice is `RetainsApply`.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.NatRemainder

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.NatSubClight (Identifiers)
open CertiLean.EmitC.NatArithClight (Division)
open CertiLean.Tactic.Header.NatArithBig (HeapPair heap_callRun)

/-- `objectPointer headerIds` is the `lean_object *` of the inline header (`headerIds`). -/
local notation "objectPointer" => InlineHeaderClight.objectPointerType

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The call of the internal function `function` on `arguments` from `memory` returns `v` itself
with one more reference: the entry reaches `bodyMemory`, which preserves the blocks of `memory`;
the memory `callMemory` after the slow path is `bodyMemory` with the count of `v` incremented and
read by the ghost as before (`Contract.Retains`); the final memory agrees with `callMemory` on
every block valid in `memory` and has its frontier; and from every caller frame the call runs back
to the caller with `v` in the final memory. -/
def CallRetainsNat (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ghost : MpzGhost) (function : Clight.Function) (arguments : List Value)
    (memory : Memory.State) (v : Value) : Prop :=
  ∃ bodyMemory callMemory finalMemory : Memory.State,
    memory.PreservesExistingBlocks bodyMemory ∧
    Contract.Retains ghost bodyMemory v v callMemory ∧
    (∀ block, memory.validBlock block → callMemory.AgreesAt finalMemory block) ∧
    finalMemory.nextBlock = callMemory.nextBlock ∧
    ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment (clightModel program runtime))
      (callerTemps : TempEnvironment (clightModel program runtime))
      (continuation : Continuation (clightModel program runtime)),
      ∃ traces, Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) arguments
          (.call (some target) caller callerLocals callerTemps continuation) memory)
        traces
        (.executing caller .skip continuation callerLocals
          (callerTemps.set target v) finalMemory)

/-- **`lean_nat_mod` on a heap object by the tagged zero, under the contract of
`lean_nat_big_mod`.** In every program whose `lean_is_scalar` at `ids.isScalar` is the adapted
external and whose `ids.big` names the external of the contract of `big .mod` of
`Contract.NatArith.family` (`ExternalTarget`), at every runtime that includes the adapted
`lean_is_scalar` and the contracts of the family at `ghost`, the Clight1 `lean_nat_mod` with
distinct names of `a1`, `a2`, `n1` and `n2`, called on the object at `block`, valid in `memory`,
and the tagged zero, returns that object itself, its count incremented once
(`CallRetainsNat`), when every memory that preserves the blocks of `memory` admits the contracts,
reads the object as a number and has its count writable (`Contract.CountReady`). -/
theorem natRemainder_callRetains {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue].Nodup)
    (isScalarTarget : ExternalTarget program (Division.mod.function (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program (Division.mod.function (objectPointer headerIds) ids)
      ids.big (Contract.NatArith.family.entry (.big Division.mod.contract)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost)
    {block : Block} {a : Nat} (memory : Memory.State) (valid : memory.validBlock block)
    (reads : ∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧
        ghost.natOf later (.pointer block Offset.zero) = some a ∧
        Contract.CountReady later (.pointer block Offset.zero)) :
    CallRetainsNat program runtime ghost (Division.mod.function (objectPointer headerIds) ids)
      [.pointer block Offset.zero, .long (taggedWord 0)] memory (.pointer block Offset.zero) := by
  have heap : HeapPair (.pointer block Offset.zero) (.long (taggedWord 0)) :=
    .inl ⟨block, Offset.zero, rfl, rfl⟩
  obtain ⟨bodyMemory, result, callMemory, finalMemory, bodyPreservation, ⟨rfl, retains⟩,
      finalAgrees, frontier, -, steps⟩ :=
    heap_callRun (program := program) rfl rfl rfl
      (by simpa [Division.function] using distinct) isScalarTarget bigTarget isScalar heap
      (fun _ => rfl) (fun _ => rfl) memory
      (fun later result callMemory => result = .pointer block Offset.zero ∧
        Contract.Retains ghost later (.pointer block Offset.zero) result callMemory)
      fun later preservation => by
        obtain ⟨admits, readX, ready⟩ := reads later preservation
        have effect : Contract.NatArith.family.effect (.big Division.mod.contract)
            [.pointer block Offset.zero, .long (taggedWord 0)] =
              .retained (.pointer block Offset.zero) := by
          first
            | rfl
            | simp [Contract.NatArith.family, Contract.NatArith.Slow.effect,
                Contract.NatArith.effect, Division.contract, Contract.Effect.remainder]
        obtain ⟨result, callMemory, external, returns⟩ :=
          Contract.NatArith.family.call_returns contracts admits
            (s := .big Division.mod.contract)
            (arguments := [.pointer block Offset.zero, .long (taggedWord 0)])
            ⟨_, _, a, 0, rfl, heap.not_tagged, readX,
              MpzGhost.natOf_taggedWord ghost later (by decide), trivial, rfl⟩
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

/-- **The world relation at a memory that agrees on the image of every source address.** A memory
with the same frontier that agrees with `memory` on the block of every address of the world keeps
`AllocationStateRelation`: the constructor blocks are read there
(`EmbeddedConstructorBlockRelation.ofAgreesAt`). -/
theorem relation_ofAgreesAt {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
    {memory later : Memory.State}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (frontier : later.nextBlock = memory.nextBlock)
    (agrees : ∀ address, address < allocation.sourceNext →
      memory.AgreesAt later (allocation.embedding address)) :
    AllocationStateRelation ids reserved allocation source later where
  sourceNext_eq := relation.sourceNext_eq
  targetNext_eq := frontier.trans relation.targetNext_eq
  sourceWellFormed := relation.sourceWellFormed
  avoidsReserved := relation.avoidsReserved
  constructors := fun address object objectFields usizeFields scalarBytes lookup payload =>
    (relation.constructors address object objectFields usizeFields scalarBytes lookup
      payload).ofAgreesAt frontier (agrees address (relation.heapAddressBelow lookup))

/-- **The world relation after the retained call.** From a world related to `memory`, the source
increment of `.heap address` by one and the memories of `CallRetainsNat`: a memory that preserves
the blocks of `memory`, the count store at the block of `address` there, and a final memory that
agrees with it on every block valid in `memory` with the same frontier, give a later world with the
same source frontier and the same image of every address, related to the incremented source state
and the final memory (`AllocationStateRelation.increment`, `relation_ofAgreesAt`). -/
theorem retained_relation {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation : BlockAllocation} {source later : CertiLean.Runtime.State}
    {memory bodyMemory callMemory finalMemory : Memory.State} {address : SourceAddress}
    (relation : AllocationStateRelation ids reserved allocation source memory)
    (body : memory.PreservesExistingBlocks bodyMemory)
    (step : CertiLean.Runtime.Increment (.heap address) 1 true false source later)
    (increment : RefCountRuntimeLayer.IncrementMemory bodyMemory (allocation.embedding address) 1
      callMemory)
    (agrees : ∀ block, memory.validBlock block → callMemory.AgreesAt finalMemory block)
    (frontier : finalMemory.nextBlock = callMemory.nextBlock) :
    ∃ laterAllocation : BlockAllocation, allocation.Extends laterAllocation ∧
      laterAllocation.sourceNext = allocation.sourceNext ∧
      (∀ a, a < allocation.sourceNext → laterAllocation.embedding a = allocation.embedding a) ∧
      AllocationStateRelation ids reserved laterAllocation later finalMemory := by
  have below : address < allocation.sourceNext := by
    cases step with
    | heap lookup => exact relation.heapAddressBelow lookup
  obtain ⟨bodyAllocation, extension, sourceNext, bodyRelation⟩ := relation.preserveTarget body
  have same : ∀ a, a < allocation.sourceNext →
      bodyAllocation.embedding a = allocation.embedding a :=
    fun _ lower => extension.toBlock_eq lower
  have callRelation :=
    AllocationStateRelation.increment (sourceValue := .heap address) (n := 1)
      (check := true) (later := later) (laterMemory := callMemory) bodyRelation
      (by
        rw [USize.le_iff_toNat_le, CertiLean.Runtime.RcModel.toNat_LEAN_RC_INC_MAX]
        simp) (by rw [USize.toNat_one]; exact step) (by
      simp only [IncrementTarget]
      rw [same address below]
      exact increment)
  refine ⟨bodyAllocation, extension, sourceNext, same,
    relation_ofAgreesAt callRelation frontier fun a lower => ?_⟩
  rw [sourceNext] at lower
  rw [same a lower]
  apply agrees
  unfold Memory.State.validBlock
  rw [relation.targetNext_eq]
  exact allocation.embedding.maps_below lower

/-- The call of `function` on the object at every block valid in `memory` that the ghost reads as
`a` with a ready count in every memory that preserves the blocks of `memory`, where the ghost
also admits the contracts of the family, and on the tagged zero, returns the object itself
(`CallRetainsNat`). -/
def RetainsApply (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ghost : MpzGhost) (function : Clight.Function) : Prop :=
  ∀ ⦃block : Block⦄ ⦃a : Nat⦄ (memory : Memory.State), memory.validBlock block →
    (∀ later : Memory.State, memory.PreservesExistingBlocks later →
      Contract.NatArith.family.Admits ghost later ∧
        ghost.natOf later (.pointer block Offset.zero) = some a ∧
        Contract.CountReady later (.pointer block Offset.zero)) →
      CallRetainsNat program runtime ghost function
        [.pointer block Offset.zero, .long (taggedWord 0)] memory (.pointer block Offset.zero)

/-- `natRemainder_callRetains` at every block: the Clight1 `lean_nat_mod` in every program with
these call targets is a `RetainsApply`. -/
theorem natRemainder_retainsApply {ids : Identifiers}
    {headerIds : InlineHeaderClight.Identifiers}
    (distinct : [ids.first, ids.second, ids.firstValue, ids.secondValue].Nodup)
    (isScalarTarget : ExternalTarget program (Division.mod.function (objectPointer headerIds) ids)
      ids.isScalar AdaptedHeader.isScalar [objectPointer headerIds] AdaptedHeader.uint8Type
      Clight.defaultCallingConvention)
    (bigTarget : ExternalTarget program (Division.mod.function (objectPointer headerIds) ids)
      ids.big (Contract.NatArith.family.entry (.big Division.mod.contract)).external
      [objectPointer headerIds, objectPointer headerIds] (objectPointer headerIds)
      Clight.defaultCallingConvention)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost) :
    RetainsApply program runtime ghost (Division.mod.function (objectPointer headerIds) ids) :=
  fun _ _ memory valid reads =>
    natRemainder_callRetains distinct isScalarTarget bigTarget isScalar contracts memory valid reads

/--
**A retained call refines the source increment under every invariant that it keeps.** Let the
call of `function` from every memory related to `state` where `good` holds, on the object at the
block of `address`, valid there, and on the tagged zero, return that object itself with one more
reference (`call`, `CallRetainsNat`). Then the source increment by one of `.heap address`, from
`state` to `finalState`, with the result `.heap address`, has a `ClightCallRunAt good` of
`function` on `[.heap address, .tagged 0]`, under the premise `keeps` of `retained_callRunAt`. It
holds whatever contracts give the call: those of `lean_nat_big_mod` (`retained_callRunAt`) or of
the `Int` remainders.
-/
theorem retained_callRunAt_of
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {ghost : MpzGhost}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {address : SourceAddress}
    {state finalState : CertiLean.Runtime.State}
    (call : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → memory.validBlock (allocation.embedding address) →
          CallRetainsNat program runtime ghost function
            [.pointer (allocation.embedding address) Offset.zero, .long (taggedWord 0)] memory
            (.pointer (allocation.embedding address) Offset.zero))
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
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
          AllocationStateRelation projectionIds reserved laterAllocation finalState laterMemory →
            good laterAllocation finalState laterMemory)
    (step : CertiLean.Runtime.Increment (.heap address) 1 true false state finalState)
    (typed : resultTyped (.heap address)) :
    ClightCallRunAt good program runtime projectionIds function resultTyped
      [.heap address, .tagged 0] state finalState (.heap address) := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid relatedArguments _
  obtain ⟨rfl⟩ : argumentValues =
      [.pointer (allocation.embedding address) Offset.zero, .long (taggedWord 0)] := by
    cases relatedArguments with
    | cons relatedX rest =>
        cases rest with
        | cons relatedY rest =>
            cases rest
            obtain ⟨representationX, -⟩ := relatedX
            obtain ⟨representationY, -⟩ := relatedY
            cases representationX
            cases representationY
            rfl
  have below : address < allocation.sourceNext := by
    cases step with
    | heap lookup => exact relation.heapAddressBelow lookup
  have blockValid : memory.validBlock (allocation.embedding address) := by
    unfold Memory.State.validBlock
    rw [relation.targetNext_eq]
    exact allocation.embedding.maps_below below
  obtain ⟨bodyMemory, callMemory, finalMemory, body, retained, agrees, frontier, run⟩ :=
    call relation holds blockValid
  obtain ⟨traces, steps⟩ := run caller temporary callerLocals callerTemps continuation
  obtain ⟨-, ⟨block, same, increment⟩, -⟩ := id retained
  cases same
  obtain ⟨laterAllocation, extension, laterSourceNext, images, laterRelation⟩ :=
    retained_relation relation body step increment agrees frontier
  have unreserved : ¬ reserved (allocation.embedding address) :=
    relation.avoidsReserved address below
  refine ⟨_, finalMemory, laterAllocation, traces, steps, extension,
    { frontierMonotone := ?_, agrees := fun other member => ?_ }, laterRelation,
    keeps relation holds extension images body retained agrees frontier laterRelation, ?_, typed⟩
  · rw [frontier, increment.nextBlock_eq]
    exact body.frontierMonotone
  · have otherValid := valid other member
    refine (body.agrees other otherValid).trans
      (Memory.State.AgreesAt.trans ?_ (agrees other otherValid))
    obtain ⟨_, _, stored | ⟨_, rfl⟩⟩ := increment
    · exact Memory.State.store_agreesAt_of_ne
        (fun (equal : other = allocation.embedding address) => unreserved (equal ▸ member)) stored
    · exact Memory.State.AgreesAt.refl _ _
  · refine ⟨?_, ?_⟩
    · rw [← images address below]
      exact .heap address
    · show address < laterAllocation.sourceNext
      rw [laterSourceNext]
      exact below

/--
**The retained call refines the source increment under every invariant that it keeps.** Let the
call of `function` return its object argument by the tagged zero (`retains`). Then the source
increment by one of `.heap address`, from `state` to `finalState`, with the result `.heap address`,
has a `ClightCallRunAt good` of `function` on `[.heap address, .tagged 0]`, for every invariant
`good` such that:
* `reads`: at a world that `AllocationStateRelation` relates to a memory where `good` holds, the
  ghost admits the contracts of the family, reads the block of `address` as `a` and finds its count
  writable, in every memory that preserves the blocks of that memory;
* `keeps`: `good` holds at the final state, at every world that extends such a world with the same
  image of every address and is related to the final state and the final memory of the call, from
  the memories of `CallRetainsNat`.
-/
theorem retained_callRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {ghost : MpzGhost}
    (retains : RetainsApply program runtime ghost function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {address : SourceAddress} {a : Nat}
    {state finalState : CertiLean.Runtime.State}
    (reads : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → memory.PreservesExistingBlocks laterMemory →
          Contract.NatArith.family.Admits ghost laterMemory ∧
            ghost.natOf laterMemory (.pointer (allocation.embedding address) Offset.zero) =
              some a ∧
            Contract.CountReady laterMemory (.pointer (allocation.embedding address) Offset.zero))
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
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
          AllocationStateRelation projectionIds reserved laterAllocation finalState laterMemory →
            good laterAllocation finalState laterMemory)
    (step : CertiLean.Runtime.Increment (.heap address) 1 true false state finalState)
    (typed : resultTyped (.heap address)) :
    ClightCallRunAt good program runtime projectionIds function resultTyped
      [.heap address, .tagged 0] state finalState (.heap address) :=
  retained_callRunAt_of
    (fun _ _ memory relation holds blockValid =>
      retains memory blockValid fun _ preserved => reads relation holds preserved)
    keeps step typed

/-- **The remainder builds its result on every pair that the source step does not retain.** On
concrete values related to `va` and `vb`, where `Source.Model.natModRetained? va vb = none`, the
effect of `Contract.NatArith.mod` is `built`, when `vb` represents a number: a pointer by a tagged
word is retained only on the tagged zero, and `.heap a` by `.tagged 0` is the retained source
pair. -/
theorem remainder_built {blocks : SourceAddress → Block} {va vb : CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {b : Nat} {x y : Value}
    (relatedX : ValueRelation blocks va x) (relatedY : ValueRelation blocks vb y)
    (hb : Source.Model.NatRep state b vb) (none : Source.Model.natModRetained? va vb = none) :
    Contract.NatArith.mod.effect x y = .built := by
  show Contract.Effect.remainder x y = .built
  cases relatedX with
  | heap address =>
      cases relatedY with
      | tagged payload fits =>
          show (if taggedWord payload = taggedWord 0 then Contract.Effect.retained _ else .built) =
            .built
          split
          next same =>
            have fits' : payload < Source.Model.bound := by
              rw [CertiLean.Runtime.smallNatBound_lean64] at fits
              exact fits
            have words := congrArg UInt64.toNat same
            rw [MpzGhost.taggedWord_toNat fits',
              MpzGhost.taggedWord_toNat (n := 0) (by decide)] at words
            obtain rfl : payload = 0 := by omega
            simp [Source.Model.natModRetained?] at none
          · rfl
      | heap => rfl
      | _ => rcases hb with ⟨-, h⟩ | ⟨-, _, _, h, -, -⟩ <;> cases h
  | _ => rfl

/-- **A source step of `Nat.mod` is the remainder of two numbers.** Its arguments represent `a`
and `b`, and its result is the `NatModResult` of `a % b`. -/
theorem prim_natMod_inv {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim ``Nat.mod [va, vb] state finalState result) :
    ∃ a b, Source.Model.NatRep state a va ∧ Source.Model.NatRep state b vb ∧
      Source.Model.NatModResult va vb state (a % b) finalState result := by
  generalize named : ``Nat.mod = name at step
  cases step with
  | natMod ha hb hr => exact ⟨_, _, ha, hb, hr⟩
  | row call =>
      subst named
      exact absurd (Source.Model.rowCall?_mem call) (by decide +kernel)
  | cAlias canonical ne _ =>
      subst named canonical
      exact absurd (by decide +kernel) ne
  | intArith =>
      exact absurd named (Source.Model.IntOp.name_ne (by decide +kernel))
  | _ => exact absurd named (by decide)

/--
**A Clight function of `Nat.mod` refines its source step under every invariant that the call
keeps.** Let the call of `function` return `a % b` on every pair that the remainder builds
(`returns`) and return its first argument itself by the tagged zero (`retains`). Then a source
step of `Nat.mod` from `state` to `finalState` with the result `result` has a `ClightCallRunAt
good` of `function`, for every invariant `good` with:
* the premises `reads`, `keeps` and `grows` of `NatArithRun.clightCallRunAt`, for a built result;
* the premises `reads` and `keeps` of `retained_callRunAt` at the address of a heap first
  argument (`retainedReads`, `retainedKeeps`, the latter after the source increment of the
  object), for the retained result.
-/
theorem natMod_clightCallRunAt
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {ghost : MpzGhost}
    (returns : ∀ ⦃x y : Value⦄ ⦃a b : Nat⦄ (memory : Memory.State),
      Contract.NatArith.mod.effect x y = .built →
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.NatArith.family.Admits ghost later ∧ ghost.natOf later x = some a ∧
          ghost.natOf later y = some b) →
        NatArithBig.CallReturnsNat program runtime ghost function [x, y] memory
          (Contract.NatArith.mod.apply a b))
    (retains : RetainsApply program runtime ghost function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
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
      finalState = (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → allocation.Extends laterAllocation →
            laterAllocation.sourceNext = allocation.sourceNext + 1 →
              memory.PreservesExistingBlocks laterMemory →
                ghost.mpzOf laterMemory (laterAllocation.embedding allocation.sourceNext) =
                  some (n : Int) →
                DecRef.CountAt laterMemory (laterAllocation.embedding allocation.sourceNext)
                  Offset.zero 1 →
                laterMemory.validAccess .int32 (laterAllocation.embedding allocation.sourceNext) 0
                  .writable = true →
                  good laterAllocation finalState laterMemory)
    (retainedReads : ∀ ⦃address : SourceAddress⦄ ⦃a : Nat⦄, va = .heap address →
      Source.Model.NatRep state a va →
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
          good allocation state memory → memory.PreservesExistingBlocks laterMemory →
            Contract.NatArith.family.Admits ghost laterMemory ∧
              ghost.natOf laterMemory (.pointer (allocation.embedding address) Offset.zero) =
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
    (step : Source.Model.Prim ``Nat.mod [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped [va, vb] state
      finalState result := by
  obtain ⟨a, b, ha, hb, hr⟩ := prim_natMod_inv step
  unfold Source.Model.NatModResult at hr
  split at hr
  · next address retained =>
      obtain ⟨rfl, increment⟩ := hr
      obtain ⟨rfl, rfl⟩ : va = .heap address ∧ vb = .tagged 0 := by
        unfold Source.Model.natModRetained? at retained
        split at retained
        · cases retained
          exact ⟨rfl, rfl⟩
        · cases retained
      exact retained_callRunAt retains (retainedReads rfl ha) (retainedKeeps rfl increment)
        increment typed
  · next none =>
      exact NatArithRun.clightCallRunAt_ofEvaluation ha hb
        (fun _ _ _ memory relatedX relatedY reads =>
          returns memory
            (remainder_built relatedX.representation relatedY.representation hb none)
            reads)
        reads keeps grows hr typed

/-- A source call of `Nat.mod` has two arguments. -/
theorem prim_natMod_arguments {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : Source.Model.Prim ``Nat.mod arguments state finalState result) :
    ∃ va vb, arguments = [va, vb] := by
  generalize named : ``Nat.mod = name at step
  cases step with
  | row call =>
    subst named
    exact absurd (Source.Model.rowCall?_mem call) (by decide +kernel)
  | cAlias aliased ne _ =>
    subst named aliased
    exact absurd (by decide +kernel) ne
  | uintToNat kind =>
    subst named
    exact absurd (Source.ScalarKind.mem_narrowToNatNames kind) (by decide +kernel)
  | uintOfNat kind =>
    subst named
    exact absurd (Source.ScalarKind.ofNatName_mem kind) (by decide +kernel)
  | intOfInt kind =>
    subst named
    exact absurd (Source.ScalarKind.ofIntName_mem kind) (by decide +kernel)
  | intArith =>
    exact absurd named (Source.Model.IntOp.name_ne (by decide +kernel))
  | _ =>
    first
      | exact ⟨_, _, rfl⟩
      | exact absurd named (by decide)
      | (subst named
         cases ‹Source.ScalarKind› <;> exact absurd ‹_ = _› (by decide +kernel))

/-- The result of a `Nat.mod` step keeps the locals: the increment of a retained argument and the
literal evaluation of a built result change only the heap. -/
theorem natModResult_read {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {n : Nat}
    (hr : Source.Model.NatModResult va vb state n finalState result) :
    ∀ fvarId, finalState.read fvarId = state.read fvarId := by
  unfold Source.Model.NatModResult at hr
  split at hr
  · obtain ⟨-, step⟩ := hr
    cases step <;> exact fun _ => rfl
  · cases hr <;> exact fun _ => rfl

/--
**`Nat.mod` refines on the call route under every invariant at which its steps run.** For every
invariant `good`, if every source step of `Nat.mod` on two arguments has a `ClightCallRunAt good`
of `function` (`run`), then for every module `P` that declares no name whose canonical name is
`Nat.mod` (`undeclared`), the typed calls of the modeled externs refine over
`NatArithRun.functions .mod function` under `good` (`CallsRefineAt`): a call keeps the locals of
the caller (`natModResult_read`), and `run` runs it on Clight.
-/
theorem callsRefineAt_natMod
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {function : Clight.Function} {projectionIds : ProjectionHeaderClight.Identifiers}
    (run : ∀ {resultTyped : CertiLean.Runtime.Value → Prop}
      {va vb result : CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State},
      Source.Model.Prim ``Nat.mod [va, vb] state finalState result → resultTyped result →
        ClightCallRunAt good program runtime projectionIds function resultTyped [va, vb] state
          finalState result)
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ ``Nat.mod) :
    CallsRefineAt good program runtime projectionIds P (NatArithRun.functions .mod function)
      Source.Model.prim := by
  intro name arguments state finalState result ⟨_, call⟩ function mapped
  unfold NatArithRun.functions at mapped
  split at mapped
  case isFalse => cases mapped
  case isTrue named =>
    cases mapped
    have step : Source.Model.Prim ``Nat.mod arguments state finalState result := by
      change Source.canonical name = ``Nat.mod at named
      rw [← named]
      exact Source.Model.Prim.toCanonical call
    obtain ⟨va, vb, rfl⟩ := prim_natMod_arguments step
    obtain ⟨_, _, -, -, hr⟩ := prim_natMod_inv step
    refine ⟨natModResult_read hr, run step ?_⟩
    rintro ⟨d, member, declared⟩
    exact (undeclared d member (by rw [declared]; exact named)).elim

/-- **The premise `retains` from the program facts.** In every program with the slice of `.mod`
(`NatArithRun.Slice`), at every runtime that includes the adapted `lean_is_scalar` and the
contracts of `Contract.NatArith.family`, the Clight1 body of `lean_nat_mod` at the LP64
identifiers returns its first argument itself by the tagged zero (`RetainsApply`):
`natRemainder_retainsApply` at the call targets of the slice. -/
theorem _root_.CertiLean.Tactic.Header.NatArithRun.Slice.retainsApply
    (slice : NatArithRun.Slice program .mod)
    (isScalar : IsScalarRuntimeLayer.Includes runtime) {ghost : MpzGhost}
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries runtime ghost) :
    RetainsApply program runtime ghost (NatArithRun.lp64Function .mod) :=
  natRemainder_retainsApply (ids := NatArithRun.lp64ModIdentifiers)
    (headerIds := Program.GeneratedMainInlineHeader.identifiers) (by decide +kernel)
    ⟨slice.namesNodup, slice.isScalarMember, by decide +kernel⟩
    ⟨slice.namesNodup, slice.bigMember, by decide +kernel⟩ isScalar contracts

/-- A ready count survives every memory that agrees at its block: the count word and its write
permission are read there. -/
theorem countReady_of_agreesAt {memory laterMemory : Memory.State} {block : Block}
    (agrees : memory.AgreesAt laterMemory block)
    (ready : Contract.CountReady memory (.pointer block Offset.zero)) :
    Contract.CountReady laterMemory (.pointer block Offset.zero) := by
  obtain ⟨_, rc, same, count, writable⟩ := ready
  cases same
  exact ⟨_, rc, rfl, (agrees.load _ _).symm.trans count,
    fun nonzero => (agrees.validAccess .int32 0 .writable).symm.trans (writable nonzero)⟩

/-- A ready count survives every memory that preserves the existing blocks: the count word
and its write permission are read at a valid block, where the later memory agrees
(`Memory.State.PreservesExistingBlocks.agrees`). It carries `Contract.CountReady` across the calls
before a retained remainder. -/
theorem countReady_of_preserved {memory laterMemory : Memory.State} {block : Block}
    (valid : memory.validBlock block) (preserved : memory.PreservesExistingBlocks laterMemory)
    (ready : Contract.CountReady memory (.pointer block Offset.zero)) :
    Contract.CountReady laterMemory (.pointer block Offset.zero) :=
  countReady_of_agreesAt (preserved.agrees _ valid) ready

/-- The memory-reading invariant with counts: `MpzTied ghost entry` (the world extends `entry`
and the ghost ties the source heap) and every source object has a ready count at offset 0 of
its block (`Contract.CountReady`). It is the invariant of a caller of `Nat.mod` whose first
argument may be returned itself: the retained result needs the count of the argument object. -/
def MpzCounted (ghost : MpzGhost) (entry allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (memory : Memory.State) : Prop :=
  MpzTied ghost entry allocation state memory ∧
    ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
      state.heap address = some object →
        Contract.CountReady memory (.pointer (allocation.embedding address) Offset.zero)

/-- The counts of the counted steps give those of `MpzCounted`: `CountsReady headroom` holds a
count word at the block of every source object, whatever the headroom, writable when the object
is counted, and the word of an uncounted object is 0 (`RefCount.Encodes`). -/
theorem MpzCounted.of_countsReady {ghost : MpzGhost} {entry allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State} {headroom : Nat}
    (tied : MpzTied ghost entry allocation state memory)
    (counts : CountsReady headroom allocation state memory) :
    MpzCounted ghost entry allocation state memory :=
  ⟨tied, fun address object found =>
    let ⟨⟨rc, count, encodes⟩, _, writable⟩ := counts address object found
    ⟨_, rc, rfl, count, fun nonzero => writable fun uncounted => nonzero (by
      rw [uncounted] at encodes
      exact encodes)⟩⟩

/-- `MpzCounted ghost entry` of a ghost with the frame law is kept by every step that keeps the
source state and every existing block, in every later world: the tie by
`MpzTied.of_preservesExistingBlocks`, each count by `countReady_of_preserved` at the valid block
of its object (`BlockAllocation.Extends.toBlock_eq` keeps the block). It is the `keeps` premise
of `natMod_clightCallRunAt` at this invariant. -/
theorem MpzCounted.of_preservesExistingBlocks {ghost : MpzGhost} (framed : ghost.Framed)
    {entry : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}
    {state : CertiLean.Runtime.State} ⦃reserved : Block → Prop⦄
    ⦃allocation laterAllocation : BlockAllocation⦄ ⦃memory laterMemory : Memory.State⦄
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (counted : MpzCounted ghost entry allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (preserved : memory.PreservesExistingBlocks laterMemory) :
    MpzCounted ghost entry laterAllocation state laterMemory :=
  ⟨MpzTied.of_preservesExistingBlocks framed relation counted.1 extension preserved,
    fun _ _ found => by
      rw [extension.toBlock_eq (relation.heapAddressBelow found)]
      exact countReady_of_preserved (relation.heapBlockValid found) preserved (counted.2 found)⟩

/-- At `MpzCounted ghost entry`, for a ghost with the frame law, a heap argument that represents
`a` reads `a` and has a ready count at every memory that preserves the existing blocks; with
the admission of the Nat arithmetic contracts at that memory (`NatArithRun.mpzTied_reads` at the
ghost of the route, `Contract.NatArith.family.ofExtent_admits` at `MpzGhost.ofExtent`) it is the
`retainedReads` premise of `natMod_clightCallRunAt` at this invariant. -/
theorem MpzCounted.retainedReads {ghost : MpzGhost} (framed : ghost.Framed)
    {entry : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}
    {state : CertiLean.Runtime.State} {address : SourceAddress} {a : Nat}
    (rep : Source.Model.NatRep state a (.heap address)) ⦃reserved : Block → Prop⦄
    ⦃allocation : BlockAllocation⦄ ⦃memory laterMemory : Memory.State⦄
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (counted : MpzCounted ghost entry allocation state memory)
    (preserved : memory.PreservesExistingBlocks laterMemory)
    (admits : Contract.NatArith.family.Admits ghost laterMemory) :
    Contract.NatArith.family.Admits ghost laterMemory ∧
      ghost.natOf laterMemory (.pointer (allocation.embedding address) Offset.zero) = some a ∧
      Contract.CountReady laterMemory (.pointer (allocation.embedding address) Offset.zero) := by
  rcases rep with ⟨-, same⟩ | ⟨large, _, _, same, found, payload⟩
  · cases same
  · cases same
    refine ⟨admits, ?_,
      countReady_of_preserved (relation.heapBlockValid found) preserved (counted.2 found)⟩
    simp only [MpzGhost.natOf, ite_true,
      framed.agrees (preserved.agrees _ (relation.heapBlockValid found)),
      counted.1.2 (relation.heapAddressBelow found) found payload, large]

/-- A ready count survives the increment of a count (`RefCountRuntimeLayer.IncrementMemory`,
the memory effect of `lean_inc`) at every block: at the incremented block the stored word is the
new count, at every other block the store keeps the count word, and a store keeps every
permission. -/
theorem countReady_of_incrementMemory {memory laterMemory : Memory.State} {block target : Block}
    {n : USize} (increment : RefCountRuntimeLayer.IncrementMemory memory block n laterMemory)
    (ready : Contract.CountReady memory (.pointer target Offset.zero)) :
    Contract.CountReady laterMemory (.pointer target Offset.zero) := by
  obtain ⟨_, rc, same, count, writable⟩ := ready
  cases same
  obtain ⟨word, wordCount, stored | ⟨-, rfl⟩⟩ := increment
  · by_cases same : target = block
    · subst same
      have equal := count.unique wordCount
      subst equal
      exact ⟨_, _, rfl, DecRef.CountAt.of_store (offset := Offset.zero) stored,
        fun nonzero => (Memory.State.validAccess_store stored _ _ _ _).trans
          (writable fun zero => nonzero (by
            rw [zero, CertiLean.Runtime.RcModel.incRefN_zero]))⟩
    · exact countReady_of_agreesAt (Memory.State.store_agreesAt_of_ne same stored)
        ⟨_, rc, rfl, count, writable⟩
  · exact ⟨_, rc, rfl, count, writable⟩

/-- An increment of a heap object keeps every source object but the count: each object of the
later heap is an object of the earlier heap with the same payload. -/
theorem increment_heap {state finalState : CertiLean.Runtime.State} {address : SourceAddress}
    {n : Nat} {check : Bool}
    (increment : CertiLean.Runtime.Increment (.heap address) n check false state finalState)
    ⦃other : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄
    (found : finalState.heap other = some object) :
    ∃ earlier, state.heap other = some earlier ∧ object.payload = earlier.payload := by
  cases increment with
  | heap lookup =>
    change state.heap.insert address _ other = some object at found
    by_cases same : other = address
    · subst same
      rw [CertiLean.Runtime.Heap.insert_self] at found
      cases found
      exact ⟨_, lookup, rfl⟩
    · rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ same] at found
      exact ⟨_, found, rfl⟩

/-- `MpzCounted ghost entry` of a ghost with the frame law is kept by the retained result of
`Nat.mod`: after the source increment of the first argument object and the target `lean_inc` of
its block (`Contract.Retains`, which keeps the reading of every block), in every later world
and every memory that agrees with the call memory at the existing blocks, every object keeps its
reading (the payload is unchanged) and its ready count (`countReady_of_incrementMemory`). It
is the `retainedKeeps` premise of `natMod_clightCallRunAt` at this invariant. -/
theorem MpzCounted.retainedKeeps {ghost : MpzGhost} (framed : ghost.Framed)
    {entry : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}
    {state finalState : CertiLean.Runtime.State} {address : SourceAddress} {n : Nat}
    {check : Bool}
    (increment : CertiLean.Runtime.Increment (.heap address) n check false state finalState)
    ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
    ⦃memory bodyMemory callMemory laterMemory : Memory.State⦄
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (counted : MpzCounted ghost entry allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (body : memory.PreservesExistingBlocks bodyMemory)
    (retained : Contract.Retains ghost bodyMemory
      (.pointer (allocation.embedding address) Offset.zero)
      (.pointer (allocation.embedding address) Offset.zero) callMemory)
    (agrees : ∀ block, memory.validBlock block → callMemory.AgreesAt laterMemory block) :
    MpzCounted ghost entry laterAllocation finalState laterMemory := by
  obtain ⟨-, ⟨_, same, incremented⟩, mpzSame⟩ := retained
  cases same
  refine ⟨⟨counted.1.1.trans extension, ?_⟩, ?_⟩
  · intro other object value _ found payload
    obtain ⟨earlier, old, samePayload⟩ := increment_heap increment found
    have valid := relation.heapBlockValid old
    rw [extension.toBlock_eq (relation.heapAddressBelow old), framed.agrees (agrees _ valid),
      mpzSame, framed.agrees (body.agrees _ valid)]
    exact counted.1.2 (relation.heapAddressBelow old) old (samePayload.symm.trans payload)
  · intro other object found
    obtain ⟨earlier, old, -⟩ := increment_heap increment found
    have valid := relation.heapBlockValid old
    rw [extension.toBlock_eq (relation.heapAddressBelow old)]
    exact countReady_of_agreesAt (agrees _ valid)
      (countReady_of_incrementMemory incremented
        (countReady_of_preserved valid body (counted.2 old)))

/-- `MpzCounted (MpzGhost.withWord entry entryHeap) entry` holds after the allocation of an MPZ
object holding `n`, in every world that extends the world by one source address mapped to a block
that the ghost reads as `n` and that has a ready count (`fresh`), in every memory that
preserves the blocks: the tie by `NatArithRun.mpzTied_grows`, the count of every earlier object by
`countReady_of_preserved`. -/
theorem MpzCounted.grows {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    {projectionIds : ProjectionHeaderClight.Identifiers} {state : CertiLean.Runtime.State}
    {n : Nat} ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
    ⦃memory laterMemory : Memory.State⦄
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (counted : MpzCounted (MpzGhost.withWord entry entryHeap) entry allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (laterNext : laterAllocation.sourceNext = allocation.sourceNext + 1)
    (preserved : memory.PreservesExistingBlocks laterMemory)
    (reading : (MpzGhost.withWord entry entryHeap).mpzOf laterMemory
      (laterAllocation.embedding allocation.sourceNext) = some (n : Int))
    (fresh : Contract.CountReady laterMemory
      (.pointer (laterAllocation.embedding allocation.sourceNext) Offset.zero)) :
    MpzCounted (MpzGhost.withWord entry entryHeap) entry laterAllocation
      (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 laterMemory := by
  refine ⟨NatArithRun.mpzTied_grows rfl relation counted.1 extension laterNext preserved reading,
    fun address object found => ?_⟩
  by_cases isNext : address = state.next
  · subst isNext
    rw [relation.sourceNext_eq]
    exact fresh
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup _ _ _ isNext] at found
    rw [extension.toBlock_eq (relation.heapAddressBelow found)]
    exact countReady_of_preserved (relation.heapBlockValid found) preserved (counted.2 found)

/-- **`Nat.mod` at the counted invariant of the route.** Let `function` return the remainder of
a built result (`returns`) and its first argument itself by the tagged zero (`retains`) at the
ghost `MpzGhost.withWord entry entryHeap`. Then a source step of `Nat.mod` has a
`ClightCallRunAt (MpzCounted (MpzGhost.withWord entry entryHeap) entry)` of `function`:
`NatArithRun.mpzTied_reads` gives `reads`, `MpzCounted.of_preservesExistingBlocks` gives `keeps`,
`MpzCounted.grows` gives `grows` (at the count `1` of the fresh block that the call returns), and
`MpzCounted.retainedReads` and `MpzCounted.retainedKeeps` give the premises of the retained
result. -/
theorem natMod_countedCallRunAt {function : Clight.Function} {entry : BlockAllocation}
    {entryHeap : CertiLean.Runtime.Heap}
    (returns : ∀ ⦃x y : Value⦄ ⦃a b : Nat⦄ (memory : Memory.State),
      Contract.NatArith.mod.effect x y = .built →
      (∀ later : Memory.State, memory.PreservesExistingBlocks later →
        Contract.NatArith.family.Admits (MpzGhost.withWord entry entryHeap) later ∧
          (MpzGhost.withWord entry entryHeap).natOf later x = some a ∧
          (MpzGhost.withWord entry entryHeap).natOf later y = some b) →
        NatArithBig.CallReturnsNat program runtime (MpzGhost.withWord entry entryHeap) function
          [x, y] memory (Contract.NatArith.mod.apply a b))
    (retains : RetainsApply program runtime (MpzGhost.withWord entry entryHeap) function)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {va vb result : CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State}
    (step : Source.Model.Prim ``Nat.mod [va, vb] state finalState result)
    (typed : resultTyped result) :
    ClightCallRunAt (MpzCounted (MpzGhost.withWord entry entryHeap) entry) program runtime
      projectionIds function resultTyped [va, vb] state finalState result :=
  have framed := MpzGhost.withWord_framed entry entryHeap
  natMod_clightCallRunAt returns retains
    (fun _ _ _ _ relation counted preserved =>
      NatArithRun.mpzTied_reads Contract.NatArith.family relation counted.1 preserved)
    (MpzCounted.of_preservesExistingBlocks framed)
    (fun _ _ allocates _ _ _ _ _ relation counted extension laterNext preserved reading count
        writable => by
      subst allocates
      exact MpzCounted.grows relation counted extension laterNext preserved reading
        ⟨_, _, rfl, count, fun _ => writable⟩)
    (fun _ _ isHeap rep _ _ _ _ relation counted preserved => by
      cases isHeap
      exact MpzCounted.retainedReads framed rep relation counted preserved
        (NatArithRun.mpzTied_reads Contract.NatArith.family relation counted.1 preserved).1)
    (fun _ isHeap increment _ _ _ _ _ _ _ relation counted extension _ body kept agrees _ _ => by
      cases isHeap
      exact MpzCounted.retainedKeeps framed increment relation counted extension body kept agrees)
    step typed

end CertiLean.Tactic.Header.NatRemainder

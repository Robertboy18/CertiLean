/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.Knot
import CertiLean.Runtime.Contract.TaggedBox
import CertiLean.Simulation.Concrete.Call.OrdinaryWarm

/-!
# The lines of the contract route

The bodies that the contract route certifies pass `ContractLine.check excluded P`: `let`s whose
values pass `ContractLine.checkValue`, persistent increments, `cases` on bytes lowered to a C `if`
or `switch`, `return`s and `unreachable`s. The steps of such a body keep the entry premise `good` of the memory
when `good` has the laws of `TieKeeps` (`MpzGhost.Framed.keeps` gives them for the tie
`MpzTied ghost entry` of every ghost with the frame law, `TieKeeps.and` for two predicates at
once): the `return` (`LocatedRecursiveWith.returnLocal_at`), `unreachable`, the persistent
increment, the constructor `let`s (`LocatedRecursiveWith.referenceConstructorLet_at`), the boxes of
the tagged scalar types (`LocatedRecursiveWith.boxedScalarLet_at`) and a change of the state at the
same heap (`LocatedRecursiveWith.change_entryPremise`). The bodies themselves and their calls are
in `Runtime/Contract/Route.lean`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

/-- The `let` values of the contract route in the module `P` outside the names `excluded`: the
erased value, object projections, the literals other than strings and `Nat` literals at or above
`2 ^ 63`, full applications of a name that no declaration of `P` has and that is not in
`excluded` (the once reads of closed terms among them), constructors: with at least one field
(`lean_alloc_ctor`) or with none (`lean_box` of the constructor index), and the boxes of the
scalar types whose box is the tagged word of the value (`taggedBoxType?`: `UInt8`, `UInt16`,
`UInt32`; `LocatedRecursiveWith.taggedBoxLet_at`). The route under the memory-reading invariant
holds at every list (`framedLocatedRecursive_mpzTied`), `[]` included, so that a body may call
`Int.ofNat`. -/
def ContractLine.checkValue (excluded : List Name) (P : List (Decl .impure)) :
    LetValue .impure → Bool
  | .erased | .oproj .. => true
  | .lit (.nat value) => decide (value < 2 ^ 63)
  | .lit (.str _) => false
  | .lit _ => true
  | .fap name _ => !(P.any fun d => d.name == name) && !(excluded.contains name)
  | .ctor .. => true
  | .box type _ => taggedBoxType? type
  | _ => false

mutual

/-- Whether a body is made of `let`s whose values pass `ContractLine.checkValue excluded P`,
persistent increments (no C statement), `cases` whose arms pass the test, `return`s and
`unreachable`s. Body readiness checks the discriminator independently. -/
def ContractLine.check (excluded : List Name) (P : List (Decl .impure)) : Code .impure → Bool
  | .return _ | .unreach _ => true
  | .let declaration next =>
      ContractLine.checkValue excluded P declaration.value && ContractLine.check excluded P next
  | .inc _ _ _ persistent next _ => persistent && ContractLine.check excluded P next
  | .cases (.mk _ _ _ ⟨alternatives⟩) =>
      ContractLine.checkAlternativeList excluded P alternatives
  | _ => false

/-- Whether the arm of every alternative of a list passes `ContractLine.check`. -/
def ContractLine.checkAlternativeList (excluded : List Name) (P : List (Decl .impure)) :
    List (Alt .impure) → Bool
  | [] => true
  | alternative :: alternatives =>
      ContractLine.checkAlternative excluded P alternative &&
        ContractLine.checkAlternativeList excluded P alternatives

/-- Whether the arm of an alternative passes `ContractLine.check`. -/
def ContractLine.checkAlternative (excluded : List Name) (P : List (Decl .impure)) :
    Alt .impure → Bool
  | .alt _ _ code _ => ContractLine.check excluded P code
  | .ctorAlt _ code _ => ContractLine.check excluded P code
  | .default code => ContractLine.check excluded P code

end

/-- The arm of every alternative of a list that passes `ContractLine.checkAlternativeList` passes
`ContractLine.check`. -/
theorem ContractLine.check_of_checkAlternativeList {excluded : List Name}
    {P : List (Decl .impure)} :
    ∀ {alternatives : List (Alt .impure)},
      ContractLine.checkAlternativeList excluded P alternatives = true →
        ∀ alternative ∈ alternatives, ContractLine.check excluded P alternative.getCode = true
  | [], _ => fun _ member => nomatch member
  | head :: tail, checked => by
      simp only [ContractLine.checkAlternativeList, Bool.and_eq_true] at checked
      intro alternative member
      rcases List.mem_cons.1 member with rfl | member
      · cases alternative <;> exact checked.1
      · exact ContractLine.check_of_checkAlternativeList checked.2 alternative member

/-- A body that passes `ContractLine.check` starts with no scalar setter, so
`ScalarSetChain.strip` keeps it. -/
theorem ContractLine.strip_of_check {excluded : List Name} {P : List (Decl .impure)}
    {target : FVarId} {code : Code .impure} (line : ContractLine.check excluded P code = true) :
    ScalarSetChain.strip target code = code := by
  cases code <;> first | rfl | simp [ContractLine.check] at line

/-- A framed ghost stays tied across the write of a source local and the assignment of a local
block of the generated function: the block of an allocated source address is not a local block
(`AllocationStateRelation.heapBlock_not_reserved` after the assignment), so the assignment keeps
it (`Memory.assignLocation_agreesAt_of_ne`). -/
theorem MpzTied.write_of_assignLocation {ghost : MpzGhost} (framed : ghost.Framed)
    {ids : ProjectionHeaderClight.Identifiers}
    {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {fvarId : FVarId} {value : CertiLean.Runtime.Value}
    {identifier : Clight.Ident} {block : Block} {localType assignedType : Clight.CType}
    {offset : Offset} {bitfield : Bitfield} {assigned : Value}
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation (state.write fvarId value)
        laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory)
    (tied : MpzTied ghost entry allocation state memory) :
    MpzTied ghost entry allocation (state.write fvarId value) laterMemory :=
  ⟨tied.1, fun address _ _ below found payload => by
    have different : allocation.embedding address ≠ block := fun equal =>
      laterRelation.runtime.heapBlock_not_reserved found
        (by rw [equal]; exact laterRelation.localBlock lookup)
    rw [framed.agrees (Memory.assignLocation_agreesAt_of_ne different assignment)]
    exact tied.2 below found payload⟩

/-- A framed ghost stays tied across the release of blocks of `reserved` (`Memory.State.freeList`)
when the world maps no source address to a `reserved` block
(`Memory.State.freeList_agreesAt_of_blocks_ne`): the release of the local blocks of a generated
function at its return. -/
theorem MpzTied.freeList {ghost : MpzGhost} (framed : ghost.Framed)
    {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory freed : Memory.State} {reserved : Block → Prop} {ranges : List (Block × Int × Int)}
    (avoids : allocation.embedding.Avoids reserved)
    (freedReserved : ∀ range ∈ ranges, reserved range.1)
    (tied : MpzTied ghost entry allocation state memory)
    (freedEquation : memory.freeList ranges = some freed) :
    MpzTied ghost entry allocation state freed :=
  ⟨tied.1, fun address _ _ below found payload => by
    rw [framed.agrees (memory.freeList_agreesAt_of_blocks_ne
      (fun range member equal => avoids address below
        (by rw [equal]; exact freedReserved range member)) freedEquation)]
    exact tied.2 below found payload⟩

/-- A framed ghost stays tied across the allocation of a constructor object and the write of a
source local, at every later world and every memory that keeps the block of each allocated source
address (`agrees`): the new object at `state.next` holds a constructor payload, which is no MPZ
object, and every older MPZ object keeps its block (`BlockAllocation.Extends.toBlock_eq`) and its
reading (`MpzGhost.Framed.agrees`). -/
theorem MpzTied.allocateConstructor {ghost : MpzGhost} (framed : ghost.Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {entry allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {info : CtorInfo}
    {fields : List CertiLean.Runtime.Value} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value}
    (relation : AllocationStateRelation projectionIds reserved allocation state memory)
    (extension : allocation.Extends laterAllocation)
    (agrees :
      ∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
        state.heap address = some object →
          memory.AgreesAt laterMemory (allocation.embedding address))
    (tied : MpzTied ghost entry allocation state memory) :
    MpzTied ghost entry laterAllocation
      ((state.allocateConstructor info fields).1.write fvarId value) laterMemory :=
  ⟨tied.1.trans extension, fun address object integer _ found payload => by
    by_cases fresh : address = state.next
    · subst fresh
      have allocated :
          (state.allocateConstructor info fields).1.heap state.next = some object := found
      rw [CertiLean.Runtime.State.allocateConstructor_lookup] at allocated
      cases allocated
      simp [CertiLean.Runtime.HeapObject.initialConstructor] at payload
    · have old : state.heap address = some object :=
        (CertiLean.Runtime.State.allocate_preserves_lookup state
          (CertiLean.Runtime.HeapObject.initialConstructor info fields) address
          fresh).symm.trans found
      have below := relation.heapAddressBelow old
      rw [extension.toBlock_eq below, framed.agrees (agrees old)]
      exact tied.2 below old payload⟩

/-- **The laws of a predicate of the world, the source state and the memory that the steps of the
contract line keep.** From `good` at a world, a source state and a memory: `good` holds at every
later world and memory after a step that keeps the source state and every existing block
(`preserve`), after the write of a source local with the assignment of a local block of the
generated function (`write`), after the release of blocks that the world of a related heap avoids
(`freeList`, the release of the local blocks at a `return`), at every source state with the same
heap (`heap`), and after the allocation of a constructor object with the write of its local, at
every later world and every memory that keeps the frontier and the block of each allocated source
address (`allocateConstructor`, `Memory.State.PreservesReservedBlocks` at that block).
`MpzGhost.Framed.keeps` (the tie of a ghost with the frame law), `ArrayTieAt.keeps` (the array tie)
and `TieKeeps.and` (both at once) are instances. -/
structure TieKeeps (projectionIds : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  /-- `good` survives a step that keeps the source state and every existing block. -/
  preserve :
    ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
      good allocation state memory →
        AllocationStateRelation projectionIds reserved allocation state memory →
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
        good laterAllocation state laterMemory
  /-- `good` survives the write of a source local with the assignment of a local block. -/
  write :
    ∀ ⦃composites assignedComposites : CompositeEnvironment⦄
      ⦃locals : ClightSemantics.LocalEnvironmentData Block⦄ ⦃allocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄ ⦃fvarId : FVarId⦄
      ⦃value : CertiLean.Runtime.Value⦄ ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄
      ⦃localType assignedType : Clight.CType⦄ ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄
      ⦃assigned : Value⦄,
      good allocation state memory →
        GeneratedFunctionStateRelation projectionIds composites locals allocation
          (state.write fvarId value) laterMemory →
        locals identifier = some (block, localType) →
        Memory.assignLocation assignedComposites assignedType memory block offset bitfield
            assigned = some laterMemory →
        good allocation (state.write fvarId value) laterMemory
  /-- `good` survives the release of blocks of `reserved`, which the world avoids. -/
  freeList :
    ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory freed : Memory.State⦄
      ⦃ranges : List (Block × Int × Int)⦄,
      good allocation state memory →
        AllocationStateRelation projectionIds reserved allocation state freed →
        (∀ range ∈ ranges, reserved range.1) → memory.freeList ranges = some freed →
        good allocation state freed
  /-- `good` reads the source state only through its heap. -/
  heap :
    ∀ ⦃allocation : BlockAllocation⦄ ⦃state later : CertiLean.Runtime.State⦄
      ⦃memory : Memory.State⦄,
      good allocation state memory → later.heap = state.heap → good allocation later memory
  /-- `good` survives the allocation of a constructor object and the write of a source local. -/
  allocateConstructor :
    ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄ ⦃info : CtorInfo⦄
      ⦃fields : List CertiLean.Runtime.Value⦄ ⦃fvarId : FVarId⦄
      ⦃value : CertiLean.Runtime.Value⦄,
      good allocation state memory →
        AllocationStateRelation projectionIds reserved allocation state memory →
        allocation.Extends laterAllocation →
        (∀ ⦃address : SourceAddress⦄ ⦃object : CertiLean.Runtime.HeapObject⦄,
          state.heap address = some object →
            memory.PreservesReservedBlocks (· = allocation.embedding address) laterMemory) →
        good laterAllocation ((state.allocateConstructor info fields).1.write fvarId value)
          laterMemory

/-- The tie of a ghost with the frame law keeps the laws of `TieKeeps`
(`MpzTied.of_preservesExistingBlocks`, `MpzTied.write_of_assignLocation`, `MpzTied.freeList`,
`MpzTied.allocateConstructor`; the tie reads the heap of the state only). -/
theorem MpzGhost.Framed.keeps {ghost : MpzGhost} (framed : ghost.Framed)
    (projectionIds : ProjectionHeaderClight.Identifiers) (entry : BlockAllocation) :
    TieKeeps projectionIds (MpzTied ghost entry) where
  preserve := fun _ _ _ _ _ _ tied relation extension preserved =>
    tied.of_preservesExistingBlocks framed relation extension preserved
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tied laterRelation lookup assignment =>
    tied.write_of_assignLocation framed laterRelation lookup assignment
  freeList := fun _ _ _ _ _ _ tied relation freedReserved freedEquation =>
    tied.freeList framed relation.avoidsReserved freedReserved freedEquation
  heap := fun _ _ _ _ tied same => ⟨tied.1, by rw [same]; exact tied.2⟩
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ tied relation extension agrees =>
    tied.allocateConstructor framed relation extension fun _ _ found => (agrees found).agrees _ rfl

/-- Two predicates with the laws of `TieKeeps` keep them together. -/
theorem TieKeeps.and {projectionIds : ProjectionHeaderClight.Identifiers}
    {good other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) (keepsOther : TieKeeps projectionIds other) :
    TieKeeps projectionIds fun allocation state memory =>
      good allocation state memory ∧ other allocation state memory where
  preserve := fun _ _ _ _ _ _ both relation extension preserved =>
    ⟨keeps.preserve both.1 relation extension preserved,
      keepsOther.preserve both.2 relation extension preserved⟩
  write := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ both laterRelation lookup assignment =>
    ⟨keeps.write both.1 laterRelation lookup assignment,
      keepsOther.write both.2 laterRelation lookup assignment⟩
  freeList := fun _ _ _ _ _ _ both relation freedReserved freedEquation =>
    ⟨keeps.freeList both.1 relation freedReserved freedEquation,
      keepsOther.freeList both.2 relation freedReserved freedEquation⟩
  heap := fun _ _ _ _ both same => ⟨keeps.heap both.1 same, keepsOther.heap both.2 same⟩
  allocateConstructor := fun _ _ _ _ _ _ _ _ _ _ both relation extension agrees =>
    ⟨keeps.allocateConstructor both.1 relation extension agrees,
      keepsOther.allocateConstructor both.2 relation extension agrees⟩

/-- `ResultRelation` with the predicate `good` of the world, the source state and the memory at a
return: a returned source value and state related to a Clight `returning` state are related in a
world extending `rootAllocation` that relates the source state to the final memory, the source
value to the returned C value, and satisfies `good` with them. -/
def ResultRelationAt
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (returnContinuation : ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) :
    ExecResult (CertiLean.Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop :=
  fun sourceResult targetState =>
    ResultRelation program runtime primitives projectionIds returnContinuation targetLocals
        rootAllocation sourceResult targetState ∧
      ∀ value state targetValue continuation memory,
        sourceResult = .returned value state →
        targetState = .returning targetValue continuation memory →
        ∃ allocation, rootAllocation.Extends allocation ∧
          AllocationStateRelation projectionIds (LocalBlock targetLocals) allocation state
            memory ∧
          allocation.ValueRelation value targetValue ∧ good allocation state memory

namespace LocatedRecursiveWith

/-- Selecting a byte-switch arm changes the execution continuation, but not its call
continuation or the world at which the entry premise holds. -/
theorem scalarSwitch_entryPremise
    {frame : Option RootFrame} {invariant : Option (CertiLean.Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation : ExecResult (CertiLean.Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {root : Option LexicalRoot} {typeName : Name} {resultType discriminantType : Expr}
    {discriminant : FVarId} {alternatives : List (Alt .impure)}
    (route : caseAlternativesUseSwitch alternatives = true)
    (lookup : directContext.localType discriminant = some discriminantType)
    (byte : Direct.ofImpureType? discriminantType = some .uint8)
    (joins : ∀ alternative ∈ alternatives,
      Direct.emitJoinPoints directContext alternative.getCode = .ok [])
    (arms : ∀ alternative ∈ alternatives,
      ∀ armContinuation : ClightSemantics.Continuation (clightModel program runtime),
        armContinuation.callContinuation = executionContinuation.callContinuation →
        LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
          lowered functionContinuation armContinuation targetLocals rootAllocation sourceJoins
          sourceResult resultRelation alternative.getCode [] root [premise]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
      [] root [premise] := by
  refine intro_entryPremise fun premises located held typed holds extension preserved execution => ?_
  apply LocatedEntryRelation.scalarSwitchSimulation located route lookup byte typed execution
  intro armLoweringState armContinuation armTail tag armCode selected lowering armLocated
    armExecution same
  obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selected
  obtain ⟨surface, initial, finalState, emitted, loweredJoins⟩ := lowering
  have empty := Except.ok.inj (emitted.symm.trans (joins alternative member))
  subst surface
  rw [ToClight.lowerStatements] at loweredJoins
  have tailEmpty : armTail = [] :=
    (congrArg Prod.fst (Except.ok.inj (show Except.ok ([], initial) = _ from loweredJoins))).symm
  subst armTail
  exact (arms alternative member armContinuation same).elim_entryPremise premises armLocated held
    typed holds extension preserved armExecution

/--
**A `return` at every frame, invariant, Clight tail and lexical root, with a predicate `good` at
the return.** `LocatedRecursiveWith.returnLocal` at the entry premise `good` and the result
relation `ResultRelationAt good`: the returned value and state are related in the world of the
entry, at the memory after the release of the callee's local blocks, which keeps `good` (`keep`,
from the relation of the source state to the released memory; an instance of which is
`TieKeeps.freeList`).
-/
theorem returnLocal_at
    {frame : Option RootFrame}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {fvarId : FVarId}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keep :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory freed : Memory.State⦄,
        AllocationStateRelation projectionIds (LocalBlock targetLocals) allocation state freed →
        memory.freeList (blocksOfLocals program.composites targetLocals) = some freed →
        good allocation state memory → good allocation state freed)
    (ready : RootFrame.ReturnReady frame directContext fvarId) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation frame
        (ResultRelationAt good program runtime primitives
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.return fvarId) clightTail root [good] :=
  intro_entryPremise fun {_ _ _ targetMemory _} premises located holds sourceTyped _
      rootExtension preserved sourceExecution => by
    obtain ⟨sourceValue, sourceRead, rfl⟩ :=
      (Exec.return_iff _ _ _ _ _).mp sourceExecution
    rcases
        located.unanchored.entry.returnLeafResourcesOf (primitives := primitives)
          (functionEntry := Clight1FunctionEntry program runtime)
          (continuation := executionContinuation)
          (resultRelation := ResultRelationAt good program runtime primitives
            projectionIds executionContinuation.callContinuation targetLocals rootAllocation)
          sourceTyped sourceRead fun cleanup valueRelated =>
            ⟨ResultRelation.returned rootExtension cleanup.state valueRelated,
              fun _ _ _ _ _ returned returning => by
                cases returned
                cases returning
                exact ⟨_, rootExtension, cleanup.state, valueRelated,
                  keep cleanup.state cleanup.freeLocals holds⟩⟩ with
      ⟨resources⟩
    rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
    · exact ⟨resources.recursive clightTail⟩
    have frame :
        rootMemory.PreservesReservedBlocks reserved resources.targetMemory :=
      Memory.State.PreservesReservedBlocks.freeList (reserved := reserved)
        (ranges := blocksOfLocals program.composites targetLocals)
        (memory := targetMemory) (freed := resources.targetMemory) preserved
        (fun range member => by
          obtain ⟨_, _, lookup⟩ := localBlock_of_mem_blocksOfLocals member
          exact premises.2.2.2 lookup)
        resources.freeLocals
    have typed : GeneratedValueType sourceValue returnType := by
      obtain ⟨localType, _, lookup, localEmission, returnEmission⟩ := ready
      obtain ⟨sourceType, sourceLookup, sourceValueTyped⟩ := sourceTyped sourceRead
      rw [lookup] at sourceLookup
      cases sourceLookup
      exact sourceValueTyped.ofSameEmission (returnEmission.trans localEmission.symm)
    exact
      ⟨ReturnLeafResources.recursive
        (resultRelation :=
          FramedResultRelation reserved rootMemory returnType
            (ResultRelationAt good program runtime primitives
              projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
        { resources with
          resultRelated := ⟨resources.resultRelated, fun _ _ _ returning => by
            cases returning
            exact frame, fun _ _ returned => by
            cases returned
            exact typed⟩ }
        clightTail⟩

/--
**An `unreachable` at every frame, invariant and lexical root, at a predicate `good`.**
`LocatedRecursiveWith.unreachable` at the entry premise `good` and the result relation
`ResultRelationAt good`: `.unreachable state` is not a returned value, so the condition of
`ResultRelationAt` at a return holds.
-/
theorem unreachable_at
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {frame : Option RootFrame}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {root : Option LexicalRoot}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (environment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      UnreachableHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (type : Lean.Expr) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation frame
        (ResultRelationAt good program runtime primitives
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      (.unreach type) [] root [good] :=
  intro_entryPremise fun _ located _ _ _ rootExtension _ sourceExecution => by
    obtain rfl := (Exec.unreachable_iff _ _ _ _ _).mp sourceExecution
    rcases
        located.entry.unanchored.unreachableLeafResources (primitives := primitives)
          (functionEntry := Clight1FunctionEntry program runtime)
          (continuation := executionContinuation) environment header rootExtension with
      ⟨resources⟩
    have related :
        ResultRelationAt good program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation _ _ :=
      ⟨resources.resultRelated, fun _ _ _ _ _ returned => nomatch returned⟩
    rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
    · exact ⟨UnreachableLeafResources.recursive { resources with resultRelated := related }⟩
    exact
      ⟨UnreachableLeafResources.recursive
        (resultRelation :=
          FramedResultRelation reserved rootMemory returnType
            (ResultRelationAt good program runtime primitives
              projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
        { resources with
          resultRelated :=
            ⟨related, fun _ _ _ returning => (nomatch returning),
              fun _ _ returned => (nomatch returned)⟩ }⟩

/-- `LocatedEntryRelation.persistentIncRecursive` at an entry premise `premise`: a persistent
increment `inc x n c true` keeps the world, the source state and the memory (the emitter prints
no statement for it), so `premise` at its entry is `premise` at the entry of its continuation
`next`, for every root frame, invariant, result relation and Clight tail: it is
`LocatedEntryRelation.persistentIncRecursiveWith` at one entry premise. -/
theorem persistentInc_entryPremise
    {frame : Option RootFrame}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail none [premise]) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.inc objectId count check true next) clightTail none
      [premise] :=
  LocatedEntryRelation.persistentIncRecursiveWith nextRecursive

/-- The kept constructor step at the fixed runtime of the constructor edge
(`referenceConstructorLet_at`). -/
private theorem referenceConstructorLet_at_extend
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (ConstructorRuntimeLayer.extend base program projectionIds))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (ConstructorRuntimeLayer.extend base program projectionIds))}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State
          (clightModel program (ConstructorRuntimeLayer.extend base program projectionIds)) →
          Prop}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (environment :
      ReferenceConstructorProgramEnvironment certified
        program base projectionIds functionDeclaration directContext
        lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program
        (ConstructorRuntimeLayer.extend base program projectionIds) primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation next [] none
        [good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program
      (ConstructorRuntimeLayer.extend base program projectionIds) primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) [] none
      [good] := by
  refine intro_entryPremise ?_
  intro loweringState targetTemps allocation targetMemory sourceState premises located tied
    sourceTyped _ rootExtension rootFrame sourceExecution
  obtain ⟨reservedValid, -, -, localsUnreserved⟩ := id premises
  have rootFrame : rootMemory.PreservesReservedBlocks reserved targetMemory := rootFrame
  have notTail :
      Direct.isTailCall directContext (.let declaration next) = false :=
    isTailCall_let_constructor valueShape
  obtain ⟨evaluatedState, value, valueStep, nextExecution⟩ :=
    (Exec.let_iff _ _ _ _ _ _).mp sourceExecution
  obtain ⟨edge⟩ :=
    environment.referenceConstructorEdge setterHeader sourceTyped located
      valueShape reference valueStep notTail
  have constructorStep :
      EvalLet (Runtime.model primitives) sourceState declaration.type
        (.ctor info arguments) evaluatedState value := by
    simpa only [valueShape] using valueStep
  rcases
      (EvalLet.constructor_iff
        (Runtime.model primitives) sourceState evaluatedState declaration.type
        info arguments value).mp constructorStep with
    ⟨sourceArguments, argumentsEvaluated, sourceAllocation⟩
  change
    Runtime.ConstructorAllocation info sourceArguments sourceState
      evaluatedState value at sourceAllocation
  replace sourceAllocation :=
    Runtime.ConstructorAllocation.allocate_of_reference reference sourceAllocation
  have arguments_eq : sourceArguments = edge.sourceArguments :=
    EvalArgs.values_eq argumentsEvaluated edge.argumentsEvaluated
  subst arguments_eq
  have evaluatedState_eq :
      evaluatedState =
        (sourceState.allocateConstructor info edge.sourceArguments).1 := by
    exact (congrArg Prod.fst sourceAllocation).symm
  have value_eq :
      value = (sourceState.allocateConstructor info edge.sourceArguments).2 := by
    exact (congrArg Prod.snd sourceAllocation).symm
  subst evaluatedState
  subst value
  rcases located.entry.lexicalEntry with ⟨lexicalEntry⟩
  have objectType : Direct.isObjectType declaration.type = true :=
    lexicalEntry.objectRepresentationsReady.letDecl_value
      |>.referenceConstructorResult valueShape reference
  have allocatedTyped :
      SourceStateTyped directContext
        (sourceState.allocateConstructor info edge.sourceArguments).1 :=
    sourceTyped.ofReads fun fvarId =>
      CertiLean.Runtime.State.read_allocateConstructor sourceState info
        edge.sourceArguments fvarId
  have childTyped :
      SourceStateTyped directContext
        ((sourceState.allocateConstructor info edge.sourceArguments).1.write
          declaration.fvarId
          (sourceState.allocateConstructor info edge.sourceArguments).2) :=
    allocatedTyped.writeEmitted edge.destination.localEmission
      edge.destination.typeEmission
      (GeneratedValueType.heap sourceState.next declaration.type
        (Direct.ofImpureType_of_isObjectType declaration.type objectType))
  have targetNext_eq : targetMemory.nextBlock = allocation.targetNext :=
    located.entry.invariant.state.runtime.targetNext_eq
  have older :
      ∀ block, reserved block →
        targetMemory.validBlock block ∧ block ≠ allocation.targetNext := by
    intro block member
    have valid := rootFrame.validBlock (reservedValid block member)
    refine ⟨valid, fun equal => ?_⟩
    unfold Memory.State.validBlock at valid
    rw [equal, ← targetNext_eq] at valid
    exact Nat.lt_irrefl _ valid
  have childFrame :
      rootMemory.PreservesReservedBlocks reserved edge.outcome.finalCursor.memory :=
    rootFrame.trans (edge.outcome.preservation older localsUnreserved)
  have relation := located.entry.invariant.state.runtime
  have childTied :
      good edge.outcome.finalCursor.allocation
        ((sourceState.allocateConstructor info edge.sourceArguments).1.write
          declaration.fvarId
          (sourceState.allocateConstructor info edge.sourceArguments).2)
        edge.outcome.finalCursor.memory :=
    keeps.allocateConstructor tied relation edge.outcome.allocationExtension
      (fun address _ found =>
        (edge.outcome.preservation (reserved := (· = allocation.embedding address))
          (fun block same => by
            subst same
            have valid := relation.heapBlockValid found
            refine ⟨valid, fun equal => ?_⟩
            unfold Memory.State.validBlock at valid
            rw [equal, ← targetNext_eq] at valid
            exact Nat.lt_irrefl _ valid)
          (fun lookup same => relation.heapBlock_not_reserved found
            (by rw [← same]; exact located.entry.invariant.state.localBlock lookup))))
  obtain ⟨child⟩ :=
    nextRecursive.elim_entryPremise premises edge.child childTied childTyped trivial
      (rootExtension.trans edge.outcome.allocationExtension) childFrame nextExecution
  obtain ⟨statementPrefix⟩ :=
    edge.outcome.statementPrefix lowered.function executionContinuation
      (child.simulation.clightStatements ++ [])
      (fun statements =>
        Clight.Statement.sourceSeq_append_ne_skip_of_right statements _
          (recursiveBasicBlockSimulation_sourceSeq_append_ne_skip child))
  have targetPrefix := statementPrefix.execution
  rw [← List.append_assoc] at targetPrefix
  let resources :=
    RecursiveSimulation.BasicBlockSuccessor.Resources.ordinaryLet notTail
      edge.outcome.emission statementPrefix.lowering valueStep
      child.simulation targetPrefix
  exact
    ⟨{
      simulation := resources.toSimulation
      derivation :=
        .successor child.derivation (.ordinaryLet notTail) resources
    }⟩

/--
**A reference constructor `let` at a kept entry premise.** A `let x := ctor info arguments` of a
constructor with at least one field (`reference`) extends a recursive simulation of its
continuation `next` at the root frame `⟨reserved, rootMemory, returnType⟩`, no source invariant and
the entry premise `good` with the laws of `TieKeeps`, at every result relation, to the `let`, for
every runtime that includes the constructor layer (`includes`). The step is the one of
`referenceConstructorLetFramedRecursive`: `lean_alloc_ctor`, the store into the destination local
and the `lean_ctor_set` stores into the new object block; these keep the block of every allocated
source address, which is valid, below the target frontier and no local block, so `good` carries
(`TieKeeps.allocateConstructor`).
-/
theorem referenceConstructorLet_at
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next [] none
        [good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      [] none [good] := by
  have runtime_eq := ConstructorRuntimeLayer.extend_eq_of_includes includes
  revert functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive
  rw [← runtime_eq]
  intro functionContinuation executionContinuation targetLocals resultRelation functionNames
    nextRecursive
  exact
    referenceConstructorLet_at_extend (certified := certified) keeps
      ⟨checkedProgramInput, directContext_eq, functionNames⟩ setterHeader valueShape reference
      nextRecursive

/-- `referenceConstructorLet_at` at the entry premise `MpzTied ghost entry` of a ghost with the
frame law (`MpzGhost.Framed.keeps`). -/
theorem referenceConstructorLet_mpzTied
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next [] none
        [MpzTied ghost entry]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      [] none [MpzTied ghost entry] :=
  referenceConstructorLet_at (certified := certified) (framed.keeps projectionIds entry) includes
    checkedProgramInput directContext_eq functionNames setterHeader valueShape reference
    nextRecursive

/--
**A boxed scalar `let` at a kept entry premise.** A `let` of a value that lowers to
`lean_box(index)` for an index below `2 ^ 31` (`Clight1.BoxedScalarValue index`: `◾` at the index
`0`, or a constructor with no runtime field at its constructor index) with an object-represented
destination extends a recursive simulation of its continuation `next` at the root frame
`⟨reserved, rootMemory, returnType⟩`, no source invariant and the entry premise `good` with the
laws of `TieKeeps`, at every result relation, to the `let`. The step is
`LocatedEntryRelation.boxedScalarLetSimulation`: the source state is unchanged, the call of
`lean_box` keeps every existing block (`TieKeeps.preserve`) and the store of the result assigns a
local block (`TieKeeps.write`).
-/
theorem boxedScalarLet_at
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (objectType : Direct.isObjectType declaration.type = true)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next [] none
        [good]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      [] none [good] :=
  LocatedRecursiveWith.intro_entryPremise
    fun premises located tied typed _ rootExtension preserved execution =>
      LocatedEntryRelation.boxedScalarLetSimulation environment boxHeader literalRefinement
        valueShape fit objectType located typed execution
        fun edge _ childTyped nextExecution =>
          nextRecursive.elim_entryPremise premises edge.child
            (keeps.write
              (keeps.preserve tied located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation)
              edge.child.entry.invariant.state
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
            childTyped trivial
            (rootExtension.trans edge.execution.targetExecution.allocationExtension)
            ((preserved.existing premises
                edge.execution.targetExecution.callPreservation).assignLocation
              premises edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
            nextExecution

/-- `boxedScalarLet_at` at the entry premise `MpzTied ghost entry` of a ghost with the frame law
(`MpzGhost.Framed.keeps`). -/
theorem boxedScalarLet_mpzTied
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    (valueShape : Clight1.BoxedScalarValue index declaration.value)
    (fit : index < 2 ^ 31)
    (objectType : Direct.isObjectType declaration.type = true)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation next [] none
        [MpzTied ghost entry]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      primitives projectionIds directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.let declaration next)
      [] none [MpzTied ghost entry] :=
  boxedScalarLet_at (certified := certified) (framed.keeps projectionIds entry) environment
    boxHeader literalRefinement valueShape fit objectType nextRecursive

/-- A `LocatedRecursiveWith` at the one entry premise `premise` is one at every entry premise
`other` that gives `premise` at the entries of the frame (`implies`): under the root premises of
the frame (`RootFrame.Premises`), at a world that the root allocation extends and a memory that
preserves the frame (`RootFrame.Preserves`). -/
theorem change_entryPremise
    {frame : Option RootFrame}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premise other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root [premise])
    (implies :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃sourceState : CertiLean.Runtime.State⦄
        ⦃targetMemory : Memory.State⦄,
        RootFrame.Premises frame targetLocals rootAllocation → rootAllocation.Extends allocation →
          RootFrame.Preserves frame targetMemory → other allocation sourceState targetMemory →
          premise allocation sourceState targetMemory) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root [other] :=
  intro_entryPremise fun premises located entry typed holds extension preserved execution =>
    recursive.elim_entryPremise premises located (implies premises extension preserved entry)
      typed holds extension preserved execution

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime

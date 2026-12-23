/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.CountedStaticReached
import CertiLean.EndToEnd.Closing.ScalarShapedInitial
import CertiLean.Runtime.Contract.PayloadHeaderDrops
import CertiLean.Tactic.Certify.RouteReady

/-!
# The tie of a counted body at the memories that a program reaches

A claim about a counted body runs from every memory in which the tie `RouteTie` holds. This module
proves the tie at every memory that a program reaches from its initial memory by the emitted
allocations of closures and constructor objects, so a claim from these memories has no premise on
them.

* `GroundValueInitialWorld.routeTie`: the tie holds at the initial memory of a program with string
  and constructor statics.
* `ClosureStaticReached.routeTie`: it holds at every memory reached from there by placed closures,
  constructor objects and stores into the reserved blocks, at the code map of the closures;
  `ClosureEntryReached.routeTie` is the case with no statics.
* `ClosureEntryReached.tieReady`: a reached memory has all that a counted body asks of its entry.
* `CountedReachedRun.of_routeTie`: a run under the tie at every code map and entry world runs from
  every reached memory.

One condition is on the source heap, and only with `scalars`: `NarrowConstructors`, no constructor
object has a `size_t` field or more than 7 scalar bytes. `lean_alloc_ctor` leaves such an area
undefined, and the steps of a reached memory do not include the setters that fill it.

All results hold for every program, need, code map and ghost.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Claim (stringRep)

/-- The block of a string of the memory holds the string tag. -/
theorem HeaderTagRelation.of_stringRep {memory : Memory.State} {block : Block} {text : String}
    (valid : memory.validBlock block)
    (holds : stringRep.holds memory text (.pointer block Offset.zero)) :
    HeaderTagRelation memory block CertiLean.Runtime.SpecialTag.string.encode := by
  obtain ⟨_, same, _, header, _⟩ := holds
  cases same
  exact .ofHeaderWord valid (by decide) header
    (extractBitfield_setHeaderTagOther (sizeFieldCarrier 0) LeanHeader.constants.stringTag 0
      (by decide))

/-- The scalar area of a constructor block survives the stores of the object fields. -/
theorem ConstructorScalarRelation.storeObjectFields {fields : List SourceValue}
    {usizeFields : List UInt64} {scalarBytes : List UInt8} {block : Block} :
    ∀ (values : List Value) (start : Nat) {memory : Memory.State},
      ConstructorScalarRelation fields usizeFields scalarBytes memory block →
      start + values.length ≤ fields.length →
        ConstructorScalarRelation fields usizeFields scalarBytes
          (Runtime.storeObjectFields block start values memory) block
  | [], _, _, relation, _ => relation
  | value :: rest, start, memory, relation, inside => by
      have inside : start + 1 + rest.length ≤ fields.length := by
        simpa [Nat.add_assoc, Nat.add_comm 1] using inside
      refine storeObjectFields rest (start + 1) ?_ inside
      cases stored : memory.store .int64 block (Int.ofNat (8 + 8 * start)) value with
      | none => exact relation
      | some assigned =>
          exact
            { usizeRead := fun index word field => by
                rw [Option.getD_some, Memory.State.load_store_other_same_block stored
                  (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
                exact relation.usizeRead index word field
              scalarRead := fun index byte field => by
                rw [Option.getD_some, Memory.State.load_store_other_same_block stored
                  (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
                exact relation.scalarRead index byte field }

/-- No constructor object of the heap has a `size_t` field or more than 7 scalar bytes. -/
def NarrowConstructors (heap : CertiLean.Runtime.Heap) : Prop :=
  ∀ ⦃address object objectFields usizeFields scalarBytes⦄, heap address = some object →
    object.payload = .constructor objectFields usizeFields scalarBytes →
      usizeFields = [] ∧ scalarBytes.length < 8

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {program : CheckedProgram} {need : RouteNeeds} {code : Name → Value} {strings : Prop}
  {ghost : MpzGhost} {reserved : Block → Prop} {allocation : BlockAllocation}
  {state : CertiLean.Runtime.State} {memory : Memory.State}

/-- **The tie holds at the initial memory of a program with statics**, at every `need`, code map and
ghost: its heap holds ground strings and constructor statics only, all uncounted. -/
theorem GroundValueInitialWorld.routeTie {declarations : List (Lean.Compiler.LCNF.Decl .impure)}
    {pointers : List (Name × Clight.Ident)} {texts : List (Name × String)}
    {address : Name → SourceAddress} {objects : SourceAddress → CertiLean.Runtime.HeapObject}
    (world : GroundValueInitialWorld program declarations pointers texts memory address allocation
      objects) :
    RouteTie need code strings ghost allocation allocation
      (GroundStatics.initialSourceOf allocation.sourceNext objects) memory := by
  have ready := ClosureCallerReady.of_staticWorld world dispatcherIds code
  have held : ∀ {source object},
      (GroundStatics.initialSourceOf allocation.sourceNext objects).heap source = some object →
        source < allocation.sourceNext ∧ objects source = object ∧
          ((∃ text, object = CertiLean.Runtime.HeapObject.groundString text) ∨
            ∃ tag fields, object = constructorStaticObject address tag fields) := by
    intro source object found
    have below := ready.1.heapAddressBelow found
    rw [GroundStatics.initialSourceOf_heap below] at found
    obtain rfl := Option.some.inj found
    obtain ⟨entry, member, rfl⟩ := world.2.2.2.2.2.2 source below
    exact ⟨below, rfl, (world.2.2.2.2.2.1 entry member).imp
      (fun ⟨text, _, _, same, _⟩ => ⟨text, same⟩)
      fun ⟨_, _, _, tag, fields, _, same⟩ => ⟨tag, fields, same⟩⟩
  exact
    { mpz := ⟨.refl _, fun _ _ _ _ found payload => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> cases payload⟩
      released := fun _ _ _ found => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> exact .inl rfl
      scalarHeaders := fun _ => world.payloadHeaders _
      closureHeap := fun _ => ready.2.2
      others := fun _ source object found other valid => by
        obtain ⟨below, same, ⟨text, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found
        · obtain ⟨_, _, holds⟩ := world.strings source below _ _ _ _ (congrArg (·.payload) same)
          exact .of_stringRep valid holds
        · exact absurd ⟨_, _, _, rfl⟩ other
      scalarHeap := fun _ => world.scalarHeapReady
      reads := fun _ =>
        ⟨fun _ _ _ _ _ found payload => (by
            obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> cases payload),
          fun _ =>
            ⟨fun source _ _ _ _ _ found payload => (by
                obtain ⟨below, same, _⟩ := held found
                exact world.strings source below _ _ _ _ (same ▸ payload)),
              fun _ _ _ _ found payload => (by
                obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> cases payload)⟩⟩
      byteArrays := fun _ _ _ found => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;>
          exact Tactic.Certify.ByteArrayCall.ByteArrayHeld.of_ne nofun }

/-- **The tie holds at every reached memory.** In every world, source state and memory reached from
an initial memory with statics by placed closures at the code map `code`, constructor objects and
stores into the reserved blocks, the tie of a counted body holds at every `need`, `strings` and
ghost, with the world itself as the entry world. With `scalars` the constructor objects of the heap
must be narrow (`NarrowConstructors`). -/
theorem ClosureStaticReached.routeTie
    (reached : ClosureStaticReached program code reserved allocation state memory)
    (narrow : need.scalars = true → NarrowConstructors state.heap) :
    RouteTie need code strings ghost allocation allocation state memory := by
  suffices ∃ (framed : MpzGhost) (entry : BlockAllocation), framed.Framed ∧
      RouteTie need code strings framed entry allocation state memory by
    obtain ⟨_, _, _, tied⟩ := this
    exact { tied with mpz := reached.mpzTied ghost }
  induction reached with
  | @initial _ _ _ _ _ allocation _ _ world _ =>
      exact ⟨_, _, MpzGhost.withMalloc_framed allocation CertiLean.Runtime.Heap.empty,
        world.routeTie⟩
  | @place allocation state memory _ _ function arity fixedArgs _ _ _ reached arityFit numFixedFit
      codePointer lengths related objects allocated set tied =>
      have relation := (reached.ready dispatcherIds).1.1
      obtain ⟨ghost, entry, framed, tied⟩ := tied fun on _ _ _ _ _ found =>
        narrow on ((CertiLean.Runtime.Heap.insert_other _ _ _ _
          (Nat.ne_of_lt (relation.sourceNext_eq ▸ relation.heapAddressBelow found))).trans found)
      obtain ⟨_, preservation, _⟩ :=
        ClosureRuntimeLayer.closureInitialization_memory codePointer lengths related objects
          allocated set
      have closures := ((ClosureStaticReached.place reached arityFit numFixedFit codePointer lengths
        related objects allocated set).ready dispatcherIds).1.2.2
      exact ⟨ghost, entry, framed,
        (RouteTie.step framed (projectionIds := dispatcherIds)).closure relation rfl
          allocation.extend_extends preservation.frontierMonotone
          (fun _ _ found => preservation.agrees _ (relation.heapBlockValid found))
          ⟨function, arity, fixedArgs, rfl, Nat.lt_trans numFixedFit arityFit,
            closures _ _ _ _ _ (CertiLean.Runtime.Heap.insert_self _ _ _) rfl⟩ tied⟩
  | @construct allocation state memory allocatedMemory info fields targets reached readiness arity
      lengths related objects allocated tied =>
      have relation := (reached.ready dispatcherIds).1.1
      obtain ⟨ghost, entry, framed, tied⟩ := tied fun on _ _ _ _ _ found =>
        narrow on ((CertiLean.Runtime.Heap.insert_other _ _ _ _
          (Nat.ne_of_lt (relation.sourceNext_eq ▸ relation.heapAddressBelow found))).trans found)
      have preservation : memory.PreservesExistingBlocks
          (Runtime.storeObjectFields memory.nextBlock 0 targets allocatedMemory) :=
        preservesExistingBlocks_storeObjectFields (by simp [Memory.State.validBlock]) 0 targets
          allocatedMemory allocated.preservesExistingBlocks
      refine ⟨ghost, entry, framed,
        RouteTie.keepsAllocation framed relation rfl allocation.extend_extends
          preservation.frontierMonotone
          (fun _ _ found => preservation.agrees _ (relation.heapBlockValid found))
          { released := fun _ => .inr (.inr ⟨1, rfl, .inl ⟨_, _, _, rfl⟩⟩)
            scalarHeap := fun on _ _ _ payload => ?_ } tied⟩
      obtain ⟨noUSize, small⟩ :=
        narrow on (CertiLean.Runtime.Heap.insert_self _ _ _) rfl
      cases payload
      have noUSize : info.usize = 0 := by simpa using noUSize
      rw [← arity, noUSize] at allocated
      rw [noUSize, relation.sourceNext_eq, BlockAllocation.extend_new, ← relation.targetNext_eq]
      exact (ConstructorScalarRelation.ofConstructorAllocation allocated
        (by simpa using small)).storeObjectFields targets 0 (by omega)
  | store reached frontier agrees tied =>
      have relation := (reached.ready dispatcherIds).1.1
      obtain ⟨ghost, entry, framed, tied⟩ := tied narrow
      exact ⟨ghost, entry, framed,
        (RouteTie.step framed (projectionIds := dispatcherIds)).jump relation rfl (.refl _)
          (Nat.le_of_eq (congrArg _ frontier.symm))
          (fun address _ found => agrees _
            (relation.avoidsReserved address (relation.heapAddressBelow found))) tied⟩

/-- The tie holds at every memory reached from an initial memory without statics. -/
theorem ClosureEntryReached.routeTie
    (reached : ClosureEntryReached program code allocation state memory)
    (narrow : need.scalars = true → NarrowConstructors state.heap) :
    RouteTie need code strings ghost allocation allocation state memory :=
  (ClosureStaticReached.of_entry reached).routeTie narrow

/-- **A reached memory has all that a counted body asks of its entry**: the relation to its source
state with no block reserved, the counts of the heap, and the tie. -/
theorem ClosureEntryReached.tieReady
    (reached : ClosureEntryReached program code allocation state memory)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (narrow : need.scalars = true → NarrowConstructors state.heap) :
    TieReady projectionIds (RouteTie need code strings ghost allocation) allocation state memory :=
  have ready := reached.ready projectionIds
  ⟨ready.1, ready.2.1, reached.routeTie narrow⟩

/-- **A run under the tie runs from every reached memory.** Let a Clight call run under the counts
and the tie of a counted body at every code map and every entry world, with the ghost and the
runtime of that entry world and the heap of the source state. Then it runs from every memory reached
by placed closures and constructor objects, with no premise on the memory. With `scalars` the
constructor objects of the source heap must be narrow. -/
theorem CountedReachedRun.of_routeTie
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (narrow : need.scalars = true → NarrowConstructors state.heap)
    (run : ∀ (code : Name → Value) (entry : BlockAllocation),
      ClightCallRunAt (WithCounts 0 (RouteTie need code strings (ghostOf entry state.heap) entry))
        program (runtime entry state.heap) projectionIds function resultTyped arguments state
        finalState result) :
    CountedReachedRun program runtime projectionIds function resultTyped arguments state finalState
      result := by
  intro code allocation memory argumentValues reached related casted caller callerLocals callerTemps
    continuation temporary
  obtain ⟨relation, held⟩ := reached.tieReady projectionIds narrow
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, finalRelation, -,
      value, typed⟩ :=
    run code allocation (fun _ => False) allocation memory argumentValues caller callerLocals
      callerTemps continuation temporary relation held (fun _ => False.elim) related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, finalRelation, value,
    typed⟩

end CertiLean.EndToEnd

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.StaticReached
public import CertiLean.EndToEnd.Closing.Scalar.ShapedInitial
public import CertiLean.EndToEnd.Contract.PayloadHeaderDrops
public import CertiLean.Tactic.Certify.Route.Ready

/-!
# The tie of a counted body at the memories that a program reaches

A claim about a counted body runs from every memory in which the tie `RouteTie` holds. This module
proves the tie at every memory that a program reaches from its initial memory by the emitted
allocations of closures and constructor objects, so a claim from these memories has no premise on
them.

* `GroundValueInitialWorld.routeTie`: the tie holds at the initial memory of a program with string
  and constructor statics.
* `ReachedFrom.routeTie`: it holds at every memory reached from given worlds by placed closures,
  constructor objects and stores, when it holds at these worlds;
* `ClosureStaticReached.routeTie`: it holds at every memory reached from an initial memory with
  statics, at the code map of the closures; `ClosureEntryReached.routeTie` is the case with no
  statics.
* `ClosureEntryReached.tieReady`: a reached memory has all that a counted body asks of its entry.
* `CountedReachedRun.of_routeTie`: a run under the tie at every code map and entry world runs from
  every reached memory.

One part of the tie is not derived, and only with `scalars`: `ScalarHeapReady`, the scalar area of
every constructor object holds its `size_t` fields and its scalar bytes. `lean_alloc_ctor` leaves an
area of 8 bytes or more undefined, and a reached memory may have an area that no setter has filled
yet, so a claim that reads scalar fields is about the reached memories where all are filled.

All results hold for every program, need, code map and ghost.
-/

@[expose] public section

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

/-- The tie holds without its part on the scalar areas. -/
theorem RouteTie.withoutScalars {need : RouteConfig} {code : Lean.Name → Value} {strings : Prop}
    {ghost : MpzGhost} {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State}
    (tied : RouteTie need code strings ghost entry allocation state memory) :
    RouteTie { need with scalars := false } code strings ghost entry allocation state memory :=
  { tied with scalarHeap := nofun }

/-- **The tie at a later world is the tie of an entry at that world**, at every ghost: no other part of the
tie than the order of the worlds reads the entry. The claims of the counted route take their ghost from
the table of digits of the world at the call (`MpzGhost.withMalloc`), and a later world of the same
execution has the same table. So a call under such a claim may follow another one. -/
theorem RouteTie.reenter {need : RouteConfig} {code : Lean.Name → Value} {strings : Prop}
    {ghost : MpzGhost} {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory : Memory.State} (tied : RouteTie need code strings ghost entry allocation state memory) :
    RouteTie need code strings ghost allocation allocation state memory :=
  { tied with mpz := ⟨.refl allocation, tied.mpz.2⟩ }

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {program : CheckedProgram} {need : RouteConfig} {code : Name → Value} {strings : Prop}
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
      released := fun _ => .of_releasedHeap (fun _ _ found => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> exact .of_count?_eq_none rfl) _ _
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
                exact (world.strings source below _ _ _ _ (same ▸ payload)).imp
                  fun _ held => ⟨held.1, CertiLean.Source.Claim.stringRep_object held.2⟩),
              fun _ _ _ _ found payload => (by
                obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> cases payload)⟩⟩
      floatArrays := fun _ _ _ found => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> exact fun _ _ _ eq => by cases eq
      byteSpace := fun _ _ _ found _ _ _ _ eq => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> cases eq
      byteOwner := fun _ _ _ found counted => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> exact absurd rfl (counted rfl)
      byteArrays := fun _ _ _ found => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;>
          exact Tactic.Certify.ByteArrayCall.ByteArrayHeld.of_ne nofun
      stringCaps := fun _ _ source _ found _ _ _ _ _ payload => by
        obtain ⟨below, rfl, _⟩ := held found
        obtain ⟨entry, member, rfl⟩ := world.2.2.2.2.2.2 source below
        rcases world.2.2.2.2.2.1 entry member with
          ⟨text, _, _, heap, _, ground, data, _, readback, _⟩ |
            ⟨_, _, _, _, _, _, heap⟩
        · rw [heap] at payload
          cases payload
          rw [← data]
          exact (ToClight.StringObject.stringRep_capacity ground readback).2
        · rw [heap] at payload
          cases payload
      stringAreas := fun _ _ _ _ found counted => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> exact absurd rfl (counted rfl)
      arrayWrites := fun _ _ _ found _ => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> exact nofun
      externals := fun _ _ _ found _ => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> exact nofun
      cellWrites := fun _ _ _ found _ => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> exact nofun
      tasks := fun _ _ _ found _ => by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, rfl⟩⟩ := held found <;> trivial }

/-- Reaching a new memory preserves the starting number reader and any property of it
and the digit table. The reader may depend on the particular start. Allocating a fresh
block extends the address map and preserves the digit table. -/
theorem ReachedFrom.routeTieWith (allowed : DigitTable → MpzGhost → Prop)
    {initial : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (reached : ReachedFrom initial code reserved allocation state memory)
    (filled : need.scalars = true → ScalarHeapReady allocation state memory)
    (ready : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ClosureCallerReady projectionIds code allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (started : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ∃ (reader : MpzGhost) (entry : BlockAllocation), allowed allocation.digits reader ∧
          reader.Framed ∧ RouteTie { need with scalars := false } code strings
            reader entry allocation state memory) :
    ∃ reader : MpzGhost, allowed allocation.digits reader ∧ reader.Framed ∧
      RouteTie need code strings reader allocation allocation state memory := by
  suffices ∃ (reader : MpzGhost) (entry : BlockAllocation), allowed allocation.digits reader ∧
      reader.Framed ∧ RouteTie { need with scalars := false } code strings
        reader entry allocation state memory by
    obtain ⟨reader, _, accepted, framed, tied⟩ := this
    exact ⟨reader, accepted, framed, { tied.reenter with scalarHeap := filled }⟩
  clear filled
  induction reached with
  | start start => exact started start
  | @place allocation state memory _ _ function arity fixedArgs _ _ _ reached arityFit numFixedFit
      codePointer lengths related objects allocated set tied =>
      have relation := (reached.ready ready).1.1
      obtain ⟨reader, entry, accepted, framed, tied⟩ := tied
      obtain ⟨_, preservation, _⟩ :=
        ClosureRuntimeLayer.closureInitialization_memory codePointer lengths related objects
          allocated set
      have closures := ((ReachedFrom.place reached arityFit numFixedFit codePointer lengths related
        objects allocated set).ready ready).1.2.2
      exact ⟨reader, entry, accepted, framed,
        (RouteTie.step framed (projectionIds := projectionIds)).closure relation rfl
          allocation.extend_extends preservation.frontierMonotone
          (fun _ _ found => preservation.agrees _ (relation.heapBlockValid found))
          ⟨function, arity, fixedArgs, rfl, Nat.lt_trans numFixedFit arityFit,
            closures _ _ _ _ _ (CertiLean.Runtime.Heap.insert_self _ _ _) rfl⟩ tied⟩
  | @construct allocation state memory allocatedMemory info fields targets reached readiness arity
      lengths related objects allocated tied =>
      have relation := (reached.ready ready).1.1
      obtain ⟨reader, entry, accepted, framed, tied⟩ := tied
      have preservation : memory.PreservesExistingBlocks
          (Runtime.storeObjectFields memory.nextBlock 0 targets allocatedMemory) :=
        preservesExistingBlocks_storeObjectFields (by simp [Memory.State.validBlock]) 0 targets
          allocatedMemory allocated.preservesExistingBlocks
      exact ⟨reader, entry, accepted, framed,
        RouteTie.keepsAllocation framed relation rfl allocation.extend_extends
          preservation.frontierMonotone
          (fun _ _ found => preservation.agrees _ (relation.heapBlockValid found))
          { released := fun _ => .of_cascades (.inl ⟨_, _, _, rfl⟩)
            scalarHeap := nofun } tied⟩
  | @setScalar allocation _ _ _ _ reached step tied =>
      obtain ⟨reader, entry, accepted, framed, tied⟩ := tied
      exact ⟨reader, entry, accepted, framed,
        step.keeps
          (RouteTie.keeps framed (projectionIds := projectionIds) rfl).replaceStore
          (reached.ready ready).1.1 tied⟩
  | @store allocation _ _ _ reached frontier agrees tied =>
      have relation := (reached.ready ready).1.1
      obtain ⟨reader, entry, accepted, framed, tied⟩ := tied
      exact ⟨reader, entry, accepted, framed,
        (RouteTie.step framed (projectionIds := projectionIds)).jump relation rfl (.refl _)
          (Nat.le_of_eq (congrArg _ frontier.symm))
          (fun address _ found => agrees _
            (relation.avoidsReserved address (relation.heapAddressBelow found))) tied⟩

/-- From any framed starting representation, a chosen reader gives the full tie precisely
when it reads the mapped integers of the reached heap. This covers the abstract heap reader
at every memory and identifies the exact check for a concrete digit reader. -/
theorem ReachedFrom.routeTieAt (reader : MpzGhost)
    {initial : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (reached : ReachedFrom initial code reserved allocation state memory)
    (filled : need.scalars = true → ScalarHeapReady allocation state memory)
    (ready : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ClosureCallerReady projectionIds code allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (started : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ∃ (framed : MpzGhost) (entry : BlockAllocation), framed.Framed ∧
          RouteTie { need with scalars := false } code strings framed.headed entry allocation state
            memory) :
    RouteTie need code strings reader allocation allocation state memory ↔
      reader.Ties allocation state.heap memory := by
  constructor
  · exact fun tied => tied.mpz.2
  · intro reads
    obtain ⟨_, _, _, tied⟩ := reached.routeTieWith (fun _ _ => True) filled ready fun start => by
      obtain ⟨_, entry, framed, tied⟩ := started start
      exact ⟨_, entry, trivial, framed.headed, tied⟩
    exact { tied with mpz := ⟨.refl allocation, reads⟩ }

/-- **The tie is kept along reached memories.** When each world, source state and memory of
`initial` meets the caller conditions (`ready`) and the tie of a counted body at the ghost of its own table of
digits with some entry world (`started`), everything reached from there by placed
closures at the code map `code`, constructor objects, stores into their scalar areas and stores into
the reserved blocks (`ReachedFrom`) meets the tie at the ghost of its table with itself as the entry
world (`RouteTie.reenter`), at every `need` and `strings`. A reached world has the table of its start.
With `scalars` the scalar areas must hold the scalar fields of the source state (`filled`); of a start this
is not asked. No count is assumed: an object of the start may be uncounted or shared as the tie allows. -/
theorem ReachedFrom.routeTie
    {initial : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (reached : ReachedFrom initial code reserved allocation state memory)
    (filled : need.scalars = true → ScalarHeapReady allocation state memory)
    (ready : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ClosureCallerReady projectionIds code allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (started : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
      {memory : Memory.State}, initial allocation state memory →
        ∃ entry : BlockAllocation, RouteTie { need with scalars := false } code strings
          allocation.digits.ghost entry allocation state memory) :
    RouteTie need code strings allocation.digits.ghost allocation allocation state memory := by
  obtain ⟨_, rfl, _, tied⟩ := reached.routeTieWith (fun table reader => table.ghost = reader)
    filled ready fun start => by
      obtain ⟨entry, tied⟩ := started start
      exact ⟨_, entry, rfl, DigitTable.ghost_framed _, tied⟩
  exact tied

/-- **The tie holds at every initial memory with statics** (`StaticStart`), at every `need`, code map, ghost
and `strings`, with the world itself as the entry world. -/
theorem StaticStart.routeTie (start : StaticStart program reserved allocation state memory) :
    RouteTie need code strings ghost allocation allocation state memory :=
  let ⟨_, _, _, _, _, _, world, _, same⟩ := start
  same ▸ world.routeTie

/-- **The tie holds at every reached memory.** In every world, source state and memory reached from
an initial memory with statics by placed closures at the code map `code`, constructor objects,
stores into their scalar areas and stores into the reserved blocks, the tie of a counted body holds
at every `need`, `strings` and ghost, with the world itself as the entry world. With `scalars` the
scalar areas must hold the scalar fields of the source state (`filled`). -/
theorem ClosureStaticReached.routeTie
    (reached : ClosureStaticReached program code reserved allocation state memory)
    (filled : need.scalars = true → ScalarHeapReady allocation state memory) :
    RouteTie need code strings ghost allocation allocation state memory := by
  have tied := ReachedFrom.routeTie (need := need) (strings := strings) reached filled
    (fun start => (ClosureStaticReached.ready (.start start) dispatcherIds))
    fun start => ⟨_, start.routeTie⟩
  exact { tied with mpz := reached.mpzTied ghost }

/-- The tie holds at every memory reached from an initial memory without statics. -/
theorem ClosureEntryReached.routeTie
    (reached : ClosureEntryReached program code allocation state memory)
    (filled : need.scalars = true → ScalarHeapReady allocation state memory) :
    RouteTie need code strings ghost allocation allocation state memory :=
  (ClosureStaticReached.of_entry reached).routeTie filled

/-- **A reached memory has all that a counted body asks of its entry**: the relation to its source
state with no block reserved, the counts of the heap, and the tie. -/
theorem ClosureEntryReached.tieReady
    (reached : ClosureEntryReached program code allocation state memory)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (filled : need.scalars = true → ScalarHeapReady allocation state memory) :
    TieReady projectionIds (RouteTie need code strings ghost allocation) allocation state memory :=
  have ready := reached.ready projectionIds
  ⟨ready.1, ready.2.1, reached.routeTie filled⟩

/-- **A run under the tie runs from every reached memory.** Let a Clight call run under the counts
and the tie of a counted body at every code map and every entry world, with the ghost and the
runtime of that entry world and the heap of the source state. Then it runs from every memory reached
by placed closures and constructor objects, with no premise on the memory, for a tie without
`scalars`. -/
theorem CountedReachedRun.of_routeTie
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    {runtime : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (noScalars : need.scalars = false)
    (run : ∀ (code : Name → Value) (entry : BlockAllocation),
      ClightCallRunAt (WithCounts 0 (RouteTie need code strings (ghostOf entry state.heap) entry))
        program (runtime entry state.heap) projectionIds function resultTyped arguments state
        finalState result) :
    CountedReachedRun program runtime projectionIds function resultTyped arguments state finalState
      result := by
  intro code allocation memory argumentValues reached related casted caller callerLocals callerTemps
    continuation temporary
  obtain ⟨relation, held⟩ := reached.tieReady projectionIds fun on =>
    absurd (noScalars.symm.trans on) Bool.false_ne_true
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, -, finalRelation, -,
      value, typed⟩ :=
    run code allocation (fun _ => False) allocation memory argumentValues caller callerLocals
      callerTemps continuation temporary relation held (fun _ => False.elim) related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, finalRelation, value,
    typed⟩

end CertiLean.EndToEnd

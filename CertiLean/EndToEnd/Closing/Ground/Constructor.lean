/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Ground
public import CertiLean.Simulation.Concrete.Body.GroundConstructor

/-!
# The claim at the initial memory with the objects of constructor statics

`GroundInitialRefines` takes a source state whose object of every static is uncounted, related to
the initial memory by `AllocationStateRelation`. For a body that reads constructor statics whose
fields are boxed scalars (`ToClight.flatConstructorStatics`), this module states the claim with the
source object of every static, which the block of its address represents:

* `GroundConstructorInitialRefines`: `GroundInitialRefines` at the source state
  `GroundStatics.initialSourceOf` whose object at the address of each static is an uncounted
  constructor object with tagged object fields and no `size_t` field or scalar byte, related to
  the initial memory (`AllocationStateRelation.ofInitialObjects`), so the block of the address of
  each static represents its object (`EmbeddedConstructorBlockRelation`);
* `GroundConstructorInitialRefines.groundInitialRefines`: it gives `GroundInitialRefines`;
* `Closing.Input.CalleeEntryReady.groundConstructorInitialRefines`: that claim for a table whose
  pointer globals pass `Closing.Input.groundReadCheck` and point to statics that pass
  `ToClight.flatConstructorStatics`, with the object of each static read by
  `ToClight.flatConstructor?` (`Program.Certificate.flatConstructor?_blockRelation`).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
The claim of a body that reads the constructor statics `pointers`, at the initial memory of the
program, with the value of every static: `program` has an initial memory `memory`, and for some
source address of each name of `pointers`, some world `allocation` and some object at each source
address, with the pointer blocks of the table as the reserved set, the table is placed in `memory`
(`GroundStatics.Placed`), the pointer blocks are valid blocks of `memory`, the world avoids them
and its frontier is that of `memory`, the source state `GroundStatics.initialSourceOf` of these
objects at the source frontier of the world is in `AllocationStateRelation` with the world and
`memory` (so the block of the address of each constructor object represents it,
`EmbeddedConstructorBlockRelation`), the object at the address of each name of `pointers` is an
uncounted constructor object whose object fields are boxed scalars (`Value.tagged`) and that has
no `size_t` field and no scalar byte, and the Clight function `function` refines the body `code`
of `declaration` over the table from that world (`GroundCallRefinesFrom`).
-/
def GroundConstructorInitialRefines (program : CheckedProgram)
    (pointers : List (Name × Clight.Ident)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∃ memory, Global.initialMemory program.input = some memory ∧
    ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
      (objects : SourceAddress → CertiLean.Runtime.HeapObject),
      (GroundStatics.mk pointers address).Placed program.input
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory ∧
        (∀ block, (GroundStatics.mk pointers address).PointerBlock program.input block →
          memory.validBlock block) ∧
        allocation.embedding.Avoids
          ((GroundStatics.mk pointers address).PointerBlock program.input) ∧
        allocation.targetNext = memory.nextBlock ∧
        AllocationStateRelation dispatcherIds
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation
          (GroundStatics.initialSourceOf allocation.sourceNext objects) memory ∧
        (∀ entry ∈ pointers, (objects (address entry.1)).header.references = .uncounted ∧
          ∃ payloads : List Nat, (objects (address entry.1)).payload =
            .constructor (payloads.map CertiLean.Runtime.Value.tagged) [] []) ∧
        GroundCallRefinesFrom program ⟨pointers, address⟩
          ((GroundStatics.mk pointers address).PointerBlock program.input) allocation memory
          function declaration code

/-- `GroundConstructorInitialRefines` gives `GroundInitialRefines`: its source state holds the
uncounted constructor object of every static at its address. -/
theorem GroundConstructorInitialRefines.groundInitialRefines {program : CheckedProgram}
    {pointers : List (Name × Clight.Ident)} {function : Clight.Function}
    {declaration : Decl .impure} {code : Code .impure}
    (refines : GroundConstructorInitialRefines program pointers function declaration code) :
    GroundInitialRefines program pointers function declaration code := by
  obtain ⟨memory, initialized, address, allocation, objects, placed, valid, avoids, frontier,
    related, values, from_⟩ := refines
  refine ⟨memory, initialized, address, allocation, placed, valid, avoids, frontier,
    ⟨_, related, fun entry member => ?_⟩, from_⟩
  obtain ⟨_, _, _, below, _⟩ := placed entry member
  exact ⟨_, GroundStatics.initialSourceOf_heap below, (values entry member).1⟩

namespace Closing.Input

variable {input : Input}

/-- The same constructor-static initial world from any proof of ground-call refinement for
its address assignment. The memory and object construction is independent of the body fragment. -/
theorem groundConstructorObjectsOfRefines (input : Input)
    {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (refines : ∀ address : Name → SourceAddress,
      GroundCallRefines input.program ⟨pointers, address⟩ input.function input.declaration
        input.code)
    {names : List (Name × String)}
    (table :
      pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true)
    (constructorRead :
      ToClight.flatConstructorStatics input.programCertificate.surfaceUnit.items names = true) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
        (objects : SourceAddress → CertiLean.Runtime.HeapObject),
        (GroundStatics.mk pointers address).Placed input.program.input
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) allocation
            memory ∧
          (∀ block, (GroundStatics.mk pointers address).PointerBlock input.program.input block →
            memory.validBlock block) ∧
          allocation.embedding.Avoids
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) ∧
          allocation.targetNext = memory.nextBlock ∧
          AllocationStateRelation dispatcherIds
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) allocation
            (GroundStatics.initialSourceOf allocation.sourceNext objects) memory ∧
          (∀ entry ∈ names, ∃ target,
            ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 =
              some target ∧
            ToClight.flatConstructor? input.programCertificate.surfaceUnit.items target =
              some (objects (address entry.1))) ∧
          GroundCallRefinesFrom input.program ⟨pointers, address⟩
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) allocation
            memory input.function input.declaration input.code := by
  classical
  obtain ⟨distinct, reads⟩ := of_groundReadCheck read
  have values := ToClight.exists_of_flatConstructorStatics constructorRead
  subst table
  obtain ⟨memory, initialized⟩ := input.initialMemory_exists
  obtain ⟨address, allocation, placed, valid, avoids, frontier, -⟩ :=
    GroundStatics.placed_avoids_initialMemory input.programCertificate initialized distinct
      reads
  have target := findSymbol_pointerTarget initialized placed reads
  let objectAt : SourceAddress → CertiLean.Runtime.HeapObject := fun location =>
    if exists_ : ∃ entry ∈ names, address entry.1 = location then
      (((ToClight.pointerTarget? input.programCertificate.surfaceUnit.items
          (Classical.choose exists_).2).bind
        (ToClight.flatConstructor? input.programCertificate.surfaceUnit.items)).getD
          (CertiLean.Runtime.HeapObject.groundString ""))
    else CertiLean.Runtime.HeapObject.groundString ""
  -- At the address of a static, the object is the source object of the global that the pointer
  -- global of some static at that address points to, and that global's block is the block of
  -- the address.
  have chosen : ∀ location, (exists_ : ∃ entry ∈ names, address entry.1 = location) →
      ∃ cTarget, ToClight.flatConstructor? input.programCertificate.surfaceUnit.items cTarget =
          some (objectAt location) ∧
        (Global.ofProgram input.programCertificate.program).findSymbol
          (LP64ClightContext.sourceIdentifier cTarget) =
            some (allocation.embedding.toBlock location) := by
    intro location exists_
    obtain ⟨chosenMember, chosenAddress⟩ := Classical.choose_spec exists_
    obtain ⟨cTarget, object, pointer, object_eq⟩ := values _ chosenMember
    obtain ⟨symbolTarget, symbolPointer, symbol⟩ := target _ chosenMember
    rw [pointer, Option.some.injEq] at symbolPointer
    subst symbolPointer
    refine ⟨cTarget, ?_, chosenAddress ▸ symbol⟩
    simp only [objectAt, dite_eq_left exists_, pointer, Option.bind_some, object_eq,
      Option.getD_some]
  refine ⟨memory, initialized, address, allocation, objectAt, placed, valid, avoids, frontier,
    AllocationStateRelation.ofInitialObjects avoids frontier (fun location _ => ?_)
      (fun location _ => ?_), fun entry member => ?_,
    (refines address).from_placed valid placed⟩
  · by_cases exists_ : ∃ entry ∈ names, address entry.1 = location
    · obtain ⟨cTarget, object_eq, -⟩ := chosen location exists_
      obtain ⟨-, -, -, -, objectValid, -⟩ :=
        input.programCertificate.flatConstructor?_blockRelation initialized object_eq
      exact objectValid
    · simp only [objectAt, dite_eq_right exists_]
      exact CertiLean.Runtime.HeapObject.groundString_valid _
  · intro objectFields usizeFields scalarBytes payload
    by_cases exists_ : ∃ entry ∈ names, address entry.1 = location
    · obtain ⟨cTarget, object_eq, symbol⟩ := chosen location exists_
      obtain ⟨block, blockSymbol, -, -, -, relation⟩ :=
        input.programCertificate.flatConstructor?_blockRelation initialized object_eq
      rw [symbol, Option.some.injEq] at blockSymbol
      subst blockSymbol
      exact relation objectFields usizeFields scalarBytes payload _ allocation.embedding
    · simp only [objectAt, dite_eq_right exists_] at payload
      simp [CertiLean.Runtime.HeapObject.groundString,
        CertiLean.Runtime.HeapObject.initialString,
        CertiLean.Runtime.HeapObject.withReferences] at payload
  · -- Two names at one address have pointer globals that point to one global, the global of the
    -- block of that address (`Global.ofProgram_symbolsDistinct`).
    obtain ⟨cTarget, object_eq, symbol⟩ := chosen (address entry.1) ⟨entry, member, rfl⟩
    obtain ⟨ownTarget, pointer, ownSymbol⟩ := target entry member
    cases LP64ClightContext.sourceIdentifier_injective
      ((Global.ofProgram_symbolsDistinct _).injective _ _ _ ownSymbol symbol)
    exact ⟨_, pointer, object_eq⟩

/--
The world, source addresses and objects of the constructor statics of a body at the initial
memory of its program, with the global each object is read from.

For an input whose `CalleeEntryReady` holds, the facts `body` of its body, a table `pointers` of
ground statics that passes `groundTableCheck` and is the table of the names `names` with the LP64
identifiers of their C names, whose pointer globals pass `groundReadCheck` and point to constructor
statics that pass `ToClight.flatConstructorStatics`, and the certificate `bodyReady` of
`groundCallRefines`: the world and source addresses are those of
`GroundStatics.placed_avoids_initialMemory`; the object at the address of a static is the source
object that `ToClight.flatConstructor?` reads from the global its pointer global points to
(chosen through one name at that address, and the same for every name at that address, because
their pointer globals point to the global of the block of that address,
`Global.ofProgram_symbolsDistinct`), and the uncounted empty string object at every other
address; the block of the address of each static is the block of that global, which represents the
object in persistent storage (`Certificate.flatConstructor?_blockRelation`), so
`AllocationStateRelation.ofInitialObjects` relates the source state; and the call refines by
`groundCallRefines` at that world.
-/
theorem CalleeEntryReady.groundConstructorObjects (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table :
      pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true)
    (constructorRead :
      ToClight.flatConstructorStatics input.programCertificate.surfaceUnit.items names = true) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ (address : Name → SourceAddress) (allocation : BlockAllocation)
        (objects : SourceAddress → CertiLean.Runtime.HeapObject),
        (GroundStatics.mk pointers address).Placed input.program.input
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) allocation
            memory ∧
          (∀ block, (GroundStatics.mk pointers address).PointerBlock input.program.input block →
            memory.validBlock block) ∧
          allocation.embedding.Avoids
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) ∧
          allocation.targetNext = memory.nextBlock ∧
          AllocationStateRelation dispatcherIds
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) allocation
            (GroundStatics.initialSourceOf allocation.sourceNext objects) memory ∧
          (∀ entry ∈ names, ∃ target,
            ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 =
              some target ∧
            ToClight.flatConstructor? input.programCertificate.surfaceUnit.items target =
              some (objects (address entry.1))) ∧
          GroundCallRefinesFrom input.program ⟨pointers, address⟩
            ((GroundStatics.mk pointers address).PointerBlock input.program.input) allocation
            memory input.function input.declaration input.code := by
  exact input.groundConstructorObjectsOfRefines checked
    (fun address => ready.groundCallRefines body checked bodyReady address)
    table read constructorRead

/--
**The body of a declaration that reads constructor statics refines under its closed calls at
the initial memory of its program, from the source state that holds their constructor objects
(compiler IR → C refinement).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body, a table `pointers` of
ground statics that passes `groundTableCheck` and is the table of the names `names` with the LP64
identifiers of their C names, whose pointer globals pass `groundReadCheck` and point to constructor
statics that pass `ToClight.flatConstructorStatics`, and the certificate `bodyReady` of
`groundCallRefines`, `GroundConstructorInitialRefines` holds at the world, source addresses and
objects of `groundConstructorObjects`: each object is `ToClight.flatObject` of its global
(`ToClight.flatConstructor?_eq_flatObject`).
-/
theorem CalleeEntryReady.groundConstructorInitialRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) {pointers : List (Name × Clight.Ident)}
    (checked : input.groundTableCheck pointers = true)
    (bodyReady :
      CalleeBodyReadyAt input.programCertificate input.program (dispatcher input.program)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun _ => none) (ready.callee body input.program (dispatcher input.program)) false
        pointers input.code)
    {names : List (Name × String)}
    (table :
      pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true)
    (constructorRead :
      ToClight.flatConstructorStatics input.programCertificate.surfaceUnit.items names = true) :
    GroundConstructorInitialRefines input.program pointers input.function input.declaration
      input.code := by
  obtain ⟨memory, initialized, address, allocation, objects, placed, valid, avoids, frontier,
    related, values, from_⟩ :=
    ready.groundConstructorObjects body checked bodyReady table read constructorRead
  refine ⟨memory, initialized, address, allocation, objects, placed, valid, avoids, frontier,
    related, fun entry member => ?_, from_⟩
  subst table
  obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨_, -, object_eq⟩ := values source sourceMember
  obtain ⟨objectHeader, payloads, flat⟩ := ToClight.flatConstructor?_eq_flatObject object_eq
  rw [flat]
  exact ⟨rfl, payloads, rfl⟩

end Closing.Input

end CertiLean.EndToEnd

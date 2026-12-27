/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Initial
public import CertiLean.EndToEnd.Closing.Ground
public import CertiLean.Program.Ground.Represents

/-!
# Ground closure statics at program entry

Pointer globals identify concrete closure blocks. Their count words, arities and code pointers
come from the same checked readback. This world is for loading closures whose fixed arguments are all boxed scalars.
The source name decoder is arbitrary because loading the pointer never invokes the closure.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- A leaf closure can hold any number of boxed scalar captures below its arity. -/
def boxedCaptures (fixed : List ToClight.GroundValue) : Bool :=
  fixed.all fun value => match value with
    | .boxed _ => true
    | _ => false

private theorem of_boxedCaptures {fixed : List ToClight.GroundValue}
    (ok : boxedCaptures fixed = true) :
    ∃ values : List Nat, fixed = values.map ToClight.GroundValue.boxed := by
  induction fixed with
  | nil => exact ⟨[], rfl⟩
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨values, rfl⟩ := ih rest
    cases head with
    | boxed n => exact ⟨n :: values, rfl⟩
    | _ => contradiction

/-- Check one level of every pointer target and each captured scalar. -/
noncomputable def Input.staticClosureCheck (input : Input) (names : List (Name × String)) : Bool :=
  names.all fun entry =>
    match ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1 entry.2 with
    | some (.closure _ arity fixed) => decide (fixed.length < arity) && boxedCaptures fixed
    | _ => false

/-- A static closure has an uncounted header. -/
def staticClosureObject (f : Name) (arity : Nat) (values : List Nat) : CertiLean.Runtime.HeapObject :=
  (CertiLean.Runtime.HeapObject.initialClosure f arity
    (values.map CertiLean.Runtime.Value.tagged)).withReferences .uncounted

/-- Every object below the frontier is a closure with checked target bytes. -/
def StaticClosureWorld (program : CheckedProgram) (pointers : List (Name × Clight.Ident))
    (decode : String → Name) (memory : Memory.State) (address : Name → SourceAddress)
    (allocation : BlockAllocation) (objects : SourceAddress → CertiLean.Runtime.HeapObject) : Prop :=
  let statics := GroundStatics.mk pointers address
  let reserved := statics.PointerBlock program.input
  let source := GroundStatics.initialSourceOf allocation.sourceNext objects
  statics.Placed program.input reserved allocation memory ∧
    (∀ block, reserved block → memory.validBlock block) ∧
    AllocationStateRelation dispatcherIds reserved allocation source memory ∧
    CountsReady 0 allocation source memory ∧
    ∀ a, a < allocation.sourceNext → ∃ f arity, ∃ values : List Nat, values.length < arity ∧
      Global.GroundRepresents memory (Global.ofProgram program.input)
        (.pointer (allocation.embedding a) (Offset.ofInt 0))
        (.closure f arity (values.map ToClight.GroundValue.boxed)) ∧
      objects a = staticClosureObject (decode f) arity values

/-- Construct the heap at the actual initial memory, allowing aliases of closure globals. -/
theorem Input.staticClosureWorld (input : Input) {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true)
    (closures : input.staticClosureCheck names = true) (decode : String → Name) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ address allocation objects,
        StaticClosureWorld input.program pointers decode memory address allocation objects := by
  obtain ⟨distinct, reads⟩ := Input.of_groundReadCheck read
  subst table
  obtain ⟨memory, initialized⟩ := input.initialMemory_exists
  obtain ⟨address, allocation, placed, valid, avoids, frontier, onto⟩ :=
    GroundStatics.placed_avoids_initialMemory input.programCertificate initialized distinct reads
  have populated : ∀ a, ∃ object, a < allocation.sourceNext → ∃ f arity, ∃ values : List Nat, values.length < arity ∧
      Global.GroundRepresents memory (Global.ofProgram input.program.input)
        (.pointer (allocation.embedding a) (Offset.ofInt 0))
        (.closure f arity (values.map ToClight.GroundValue.boxed)) ∧
      object = staticClosureObject (decode f) arity values := by
    intro a
    by_cases below : a < allocation.sourceNext
    · obtain ⟨entry, member, rfl⟩ := onto a below
      obtain ⟨b, symbol, -, -, load⟩ := placed entry member
      obtain ⟨e, mem, rfl⟩ := List.mem_map.mp member
      have checked := List.all_eq_true.mp closures e mem
      split at checked
      · rename_i f arity fixed eq
        obtain ⟨fits, boxed⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨values, rfl⟩ := of_boxedCaptures boxed
        obtain ⟨block, word, found, loaded, rep⟩ :=
          input.programCertificate.pointerGroundValue?_represents initialized
            (fun _ member => member) eq
        obtain rfl := Option.some.inj (found.symm.trans symbol)
        obtain rfl := Option.some.inj (loaded.symm.trans load)
        exact ⟨_, fun _ => ⟨f, arity, values, by simpa using of_decide_eq_true fits, rep, rfl⟩⟩
      · contradiction
    · exact ⟨staticClosureObject .anonymous 1 [], fun h => (below h).elim⟩
  let objects := fun a => Classical.choose (populated a)
  have desc := fun a => Classical.choose_spec (populated a)
  refine ⟨memory, initialized, address, allocation, objects, placed, valid,
    AllocationStateRelation.ofInitialObjects avoids frontier ?_ ?_, ?_, desc⟩
  · intro a below
    obtain ⟨f, arity, values, fits, -, eq⟩ := desc a below
    change objects a = _ at eq
    rw [eq]
    simp [CertiLean.Runtime.HeapObject.Valid, staticClosureObject,
      CertiLean.Runtime.HeapObject.initialClosure, CertiLean.Runtime.HeapObject.withReferences,
      CertiLean.Runtime.RefCount.Live, fits, Nat.zero_lt_of_lt fits,
      CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject]
  · intro a below fields usizes bytes payload
    obtain ⟨_, _, _, -, -, eq⟩ := desc a below
    change objects a = _ at eq
    rw [eq] at payload
    cases payload
  · intro a object lookup
    have below : a < allocation.sourceNext :=
      Nat.lt_of_not_le fun above => by
        simp [GroundStatics.initialSourceOf, Nat.not_lt.mpr above] at lookup
    rw [GroundStatics.initialSourceOf_heap below] at lookup
    obtain rfl := Option.some.inj lookup
    obtain ⟨f, arity, values, -, rep, eq⟩ := desc a below
    change objects a = _ at eq
    rw [eq]
    cases rep with
    | closure _ _ _ _ _ _ _ rc _ _ _ _ _ _ =>
      exact ⟨⟨0, rc, rfl⟩, trivial, fun counted => (counted rfl).elim⟩

end CertiLean.EndToEnd.Closing

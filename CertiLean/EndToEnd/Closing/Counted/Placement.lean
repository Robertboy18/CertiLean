/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.StaticReached
public import CertiLean.EndToEnd.Closing.Counted.Reached

/-!
# Counted entries with opaque objects

A caller may interleave constructor and closure placements with allocations
of other objects such as arrays and strings. We allow any contents of their
fresh block before writing the count. This makes no claim about operations
that need a payload relation, such as an array read.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- An object whose only required target field in the plain counted model is its
reference count. Constructors and closures use their own placement steps. -/
structure OpaqueObject (obj : CertiLean.Runtime.HeapObject) (rc : Int32) : Prop where
  valid : obj.Valid RuntimeLimits.lean64
  other : ∀ fields words bytes, obj.payload ≠ .constructor fields words bytes
  data : ∀ fn arity args, obj.payload ≠ .closure fn arity args
  encoded : obj.header.references.Encodes rc

/-- Between opaque allocations, build constructors containing the new pointers,
initialize scalar fields and place closures with captured arguments. -/
inductive CountedPlacement (program : CheckedProgram) (code : Name → Value) :
    BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop
  | start {w s m} (reached : ClosureEntryReached program code w s m) :
      CountedPlacement program code w s m
  | push {w s m allocated final obj rc}
      (before : CountedPlacement program code w s m)
      (object : OpaqueObject obj rc)
      (fresh : ObjectAllocationMemory m allocated)
      (write : allocated.store .int32 m.nextBlock 0 (.int rc.toUInt32) = some final) :
      CountedPlacement program code w.extend (s.allocate obj).1 final
  | build {w s m next later final}
      (before : CountedPlacement program code w s m)
      (steps : ReachedFrom (fun a b c => a = w ∧ b = s ∧ c = m) code (fun _ => False)
        next later final) :
      CountedPlacement program code next later final

namespace CountedPlacement

variable {program : CheckedProgram} {code : Name → Value} {w : BlockAllocation}
  {s : CertiLean.Runtime.State} {m : Memory.State}

/-- A count store on a fresh block constructs the count invariant. All older
objects retain their contents and the world maps the new address to this block. -/
theorem ready (placed : CountedPlacement program code w s m)
    (ids : ProjectionHeaderClight.Identifiers) : ClosureCallerReady ids code w s m := by
  induction placed with
  | start reached => exact reached.ready ids
  | build _ steps ih =>
    refine (steps.ready (projectionIds := ids) ?_).1
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨ih, fun _ => False.elim⟩
  | @push w s m allocated final obj rc _ object fresh write ih =>
    obtain ⟨relation, counts, closures⟩ := ih
    have transition : ObjectAllocationMemory m final :=
      ⟨fresh.preservesExistingBlocks.store (by simp [Memory.State.validBlock]) write,
        by unfold Memory.State.validBlock; rw [Memory.State.nextBlock_store write]
           exact fresh.freshBlockValid,
        (Memory.State.nextBlock_store write).trans fresh.nextBlock⟩
    have word : DecRef.CountAt final m.nextBlock Offset.zero rc := DecRef.CountAt.of_store write
    have writable : final.validAccess .int32 m.nextBlock 0 .writable = true := by
      rw [Memory.State.validAccess_store write]
      exact Memory.State.validAccess_of_store write
    refine ⟨(relation.allocateNonConstructorObject id obj object.valid object.other transition).1,
      counts.allocate relation transition.preservesExistingBlocks ⟨rc, word, object.encoded⟩
        object.encoded.incrementFits_zero writable, ?_⟩
    have kept := EmbeddedClosureHeapRelation.transport closures
      (fun _ _ found => relation.heapAddressBelow found) w.extend_extends
      transition.preservesExistingBlocks
    intro a o fn arity args lookup payload
    by_cases same : a = s.next
    · subst same
      rw [CertiLean.Runtime.State.allocate_lookup] at lookup
      cases lookup
      exact False.elim (object.data _ _ _ payload)
    rw [s.allocate_preserves_lookup _ _ same] at lookup
    exact kept a o fn arity args lookup payload

/-- Every valid opaque object with an encodable count can be placed. The caller
can choose any block size of at least eight bytes. -/
theorem exists_push (placed : CountedPlacement program code w s m)
    {obj : CertiLean.Runtime.HeapObject} {rc : Int32} (object : OpaqueObject obj rc)
    (size : Int) (large : 8 ≤ size) :
    ∃ final, CountedPlacement program code w.extend (s.allocate obj).1 final := by
  have fresh : ObjectAllocationMemory m (m.allocate 0 size).1 :=
    ⟨(Memory.State.PreservesExistingBlocks.refl m).allocate 0 size,
      m.allocate_validBlock_new 0 size, rfl⟩
  have access := m.allocate_validAccess 0 size .int32 0 .writable (by decide)
    (by change (4 : Int) ≤ size; omega) (by decide)
  obtain ⟨final, stored⟩ := Memory.State.store_exists_of_validAccess _ _ _ _
    (.int rc.toUInt32) access
  exact ⟨final, placed.push object fresh stored⟩

end CountedPlacement

/-- From every counted placement, for every terminating typed execution, the
Clight call returns in an extending world with the related result and state. -/
def PlacedRuns (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (prims : CertiLean.Runtime.Primitives)
    (function : Clight.Function) (decl : Decl .impure) (body : Code .impure) : Prop :=
  ∀ arguments state entry result final,
    ParametersTyped decl.params.toList arguments →
    bindParams (CertiLean.Runtime.model prims) decl.params.toList arguments
      (Source.Model.enter state) = some entry →
    Exec (CertiLean.Runtime.model prims) .empty entry body (.returned result final) →
    ∀ code w m targets, CountedPlacement program code w state m →
      w.ArgumentsRelation (nonvoidEntries decl.params.toList arguments) targets →
      ArgumentsCasted program runtime m (function.parameters.map Prod.snd) targets →
      ∀ caller locals temps continuation temporary,
        ClightCallReturns program runtime ids (fun _ => False) (fun _ => False)
          function targets caller locals temps continuation temporary m w
          (GeneratedValueType · decl.type) (Source.Model.leave state final) result

/-- Specialize a counted entry or module refinement to constructed heaps.
The construction supplies both the state relation and all count words. -/
theorem PlacedRuns.of_counted (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (prims : CertiLean.Runtime.Primitives)
    (function : Clight.Function) (decl : Decl .impure) (body : Code .impure)
    (runs : ∀ arguments state entry result final,
      ParametersTyped decl.params.toList arguments →
      bindParams (CertiLean.Runtime.model prims) decl.params.toList arguments
        (Source.Model.enter state) = some entry →
      Exec (CertiLean.Runtime.model prims) .empty entry body (.returned result final) →
      EntryCountedCallRun program runtime ids function (GeneratedValueType · decl.type) 0
        (nonvoidEntries decl.params.toList arguments) state (Source.Model.leave state final)
        result) :
    PlacedRuns program runtime ids prims function decl body := by
  intro args state entry result final typed bound exec code w m targets placed related casted
    caller locals temps continuation temporary
  obtain ⟨relation, counts, -⟩ := placed.ready ids
  exact runs args state entry result final typed bound exec (fun _ => False) w m targets
    caller locals temps continuation temporary relation counts (fun _ => False.elim) related casted

end CertiLean.EndToEnd

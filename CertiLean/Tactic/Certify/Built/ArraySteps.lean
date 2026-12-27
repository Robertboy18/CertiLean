/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Built.ArrayImage

/-! # Reusing the returned memory for the next array call -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall

/-- Only check the kinds read by the program. In particular a call without
count steps does not require count words for arbitrary caller objects. -/
def ArrayAccess (counts : Bool) (program : CheckedProgram) :=
  if counts then @GatedCountedTie .constant True (StringsDefined program) (ThunksDefined program)
  else @GatedRouteTie .constant (StringsDefined program) (ThunksDefined program)

/-- The old entry condition suffices on exactly the objects the call reaches. -/
theorem ArrayAccess.of_objects {counts program a m s args}
    (objects : ArgumentObjectsRepresented a m s args) :
    ArrayAccess counts program a (s.reachedBy args) m := by
  have tie : @GatedCountedTie .constant True (StringsDefined program) (ThunksDefined program)
      a (s.reachedBy args) m := by
    apply GatedCountedTie.of_represented
    intro address object found
    obtain ⟨reach, lookup⟩ := CertiLean.Runtime.State.reachedBy_heap.mp found
    exact objects address object reach lookup
  cases counts
  · exact tie.1
  · exact tie

/-- After return the same memory supplies the entry checks for any next
argument list. Restricting the source heap changes no surviving object. -/
theorem ArrayAccess.next {counts program a m s}
    (held : ArrayAccess counts program a s m) (args) :
    ArrayAccess counts program a (s.reachedBy args) m := by
  have restrict : @GatedRouteTie .constant (StringsDefined program) (ThunksDefined program) a s m →
      @GatedRouteTie .constant (StringsDefined program) (ThunksDefined program)
        a (s.reachedBy args) m := by
    intro tie
    have old := fun {address object} (h : (s.reachedBy args).heap address = some object) =>
      (CertiLean.Runtime.State.reachedBy_heap.mp h).2
    exact ⟨fun i o n c xs h => tie.1 i o n c xs (old h),
      fun strings => ⟨fun i o n c l bs h => (tie.2 strings).1 i o n c l bs (old h),
        fun thunks i o v k h => (tie.2 strings).2 thunks i o v k (old h)⟩⟩
  cases counts
  · exact restrict held
  · change @GatedCountedTie .constant True _ _ _ _ _ at held
    exact ⟨restrict held.1, fun on i o h =>
      held.2 on i o (CertiLean.Runtime.State.reachedBy_heap.mp h).2⟩

/-- A call on the reached objects of a caller, between two memory predicates. -/
def ArrayStep (program : CheckedProgram) (runtime : MpzGhost → Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (primitives : CertiLean.Runtime.Primitives)
    (function : Clight.Function) (d : Decl .impure) (code : Code .impure)
    (pre : List CertiLean.Runtime.Value → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (post : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ghost args s entry result last,
    ParametersTyped d.params.toList args →
    bindParams (Runtime.model primitives) d.params.toList args
      (Source.Model.enter (CertiLean.Runtime.State.reachedBy s args)) = some entry →
    Exec (Runtime.model primitives) .empty entry code (.returned result last) →
    ClightCallRunBetween (pre args) post
      program (runtime ghost) ids function (GeneratedValueType · d.type)
      (nonvoidEntries d.params.toList args) s (Source.Model.leave s last) result

/-- The returned heap carries its ties and an actual call theorem pinned
to this allocation, source state and memory. -/
def ArrayReturn (counts : Bool) (program : CheckedProgram) (runtime : MpzGhost → Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (primitives : CertiLean.Runtime.Primitives)
    (function : Clight.Function) (d : Decl .impure) (code : Code .impure)
    (a : BlockAllocation) (s : CertiLean.Runtime.State) (m : Memory.State) : Prop :=
  ArrayAccess counts program a s m ∧
    ArrayStep program runtime ids primitives function d code
      (fun _ b t n => b = a ∧ t = s ∧ n = m) (ArrayAccess counts program)

/-- Run from the caller's actual memory, checking only reached objects.
After return the caller may choose a new argument list and run the function
again on the returned state, allocation and memory without any tie premise. -/
def ArraySteps (counts : Bool) (program : CheckedProgram) (runtime : MpzGhost → Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers) (primitives : CertiLean.Runtime.Primitives)
    (function : Clight.Function) (d : Decl .impure) (code : Code .impure) : Prop :=
  ArrayStep program runtime ids primitives function d code
    (fun args a s m => ArrayAccess counts program a (s.reachedBy args) m)
    (ArrayReturn counts program runtime ids primitives function d code)

variable {program : CheckedProgram} {runtime : MpzGhost → Runtime.Interface}
  {ids : ProjectionHeaderClight.Identifiers} {primitives : CertiLean.Runtime.Primitives}
  {function : Clight.Function} {d : Decl .impure} {code : Code .impure}

/-- Apply the checked constant-reading proof on the reached subheap.
The allocation, caller's frame and reserved blocks remain unchanged. -/
theorem ArraySteps.checked (counts : Bool)
    (runs : ∀ ghost args s entry result last,
      ParametersTyped d.params.toList args →
      bindParams (Runtime.model primitives) d.params.toList args (Source.Model.enter s) = some entry →
      Exec (Runtime.model primitives) .empty entry code (.returned result last) →
      ClightCallRunAt (ArrayAccess counts program) program (runtime ghost) ids function
        (GeneratedValueType · d.type) (nonvoidEntries d.params.toList args) s
        (Source.Model.leave s last) result) :
    ArraySteps counts program runtime ids primitives function d code := by
  have first : ArrayStep program runtime ids primitives function d code
      (fun args a s m => ArrayAccess counts program a (s.reachedBy args) m)
      (ArrayAccess counts program) := by
    intro ghost args s entry result last typed bind exec
    intro reserved a m values caller locals temps cont tmp relation held
    exact runs ghost args (s.reachedBy args) entry result last typed bind exec
      reserved a m values caller locals temps cont tmp
      (relation.of_subheap (smaller := s.reachedBy args) rfl
        fun _ _ found => (CertiLean.Runtime.State.reachedBy_heap.mp found).2) held
  intro ghost args s entry result last typed bind exec
  refine ClightCallRunBetween.mono (fun h => h) (fun h => h) ?_
    (first ghost args s entry result last typed bind exec)
  intro a state m held
  refine ⟨held, ?_⟩
  intro ghost' next t b v final types bound run
  refine ClightCallRunBetween.mono (fun h => h) ?_ (fun h => h)
    (first ghost' next t b v final types bound run)
  rintro _ _ _ ⟨rfl, rfl, rfl⟩
  exact held.next next

/-- Recover every original caller, including persistent arrays, without
changing the runtime, arguments, result or final memory guarantee. -/
theorem ArraySteps.original {counts}
    (steps : ArraySteps counts program runtime ids primitives function d code) :
    ArgumentsArrayRuns (ArrayAccess counts program) program runtime ids primitives function d code := by
  intro ghost args s entry result last typed bind exec
  exact ClightCallRunBetween.mono (fun h => h) ArrayAccess.of_objects (fun h => h.1)
    (steps ghost args s entry result last typed bind exec)

/-- Allocation establishes the first call's ties. Its execution supplies
the second call's ties, without allocating a new graph between calls. -/
theorem ArraySteps.images {counts}
    (steps : ArraySteps counts program runtime ids primitives function d code) :
    ArrayImageRuns (ArrayReturn counts program runtime ids primitives function d code)
      program runtime ids primitives function d code := by
  apply ArgumentsArrayRuns.graph
  intro ghost args s entry result last typed bind exec
  exact ClightCallRunBetween.mono (fun h => h) ArrayAccess.of_objects (fun h => h)
    (steps ghost args s entry result last typed bind exec)

end CertiLean.EndToEnd

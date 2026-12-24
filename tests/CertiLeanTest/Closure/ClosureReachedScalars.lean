/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.ReachedScalars

/-!
# Closure claims at scalar arguments

The premise of `ClosureEntryReached.argumentsReady_of_scalars` holds at arguments that name no
heap object, and the closure-owned claim at reached memories gives its run at such kept arguments
without `ArgumentsReady` (`ClosureReachedRun.of_scalars`); a claim whose selector keeps no
parameter is stated without that premise (`ModuleEntryClosureOwnedReachedRefines.unkept`).
-/

namespace CertiLeanTest.Closure.ClosureReachedScalars

open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Tagged arguments name no heap object, so the premise of the scalar corollaries holds. -/
example : ∀ value ∈ ([.tagged 0, .tagged 7] : List CertiLean.Runtime.Value),
    ∀ address, value ≠ .heap address := by
  intro value member address
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> simp

/-- No argument names a heap object: the premise holds with no arguments at all. -/
example : ∀ value ∈ ([] : List CertiLean.Runtime.Value), ∀ address,
    value ≠ .heap address := by
  simp

/-- At scalar arguments every reached source state meets `ArgumentsReady`, for both values of
`closures`. -/
example {program code allocation memory} {state : CertiLean.Runtime.State}
    (reached : ClosureEntryReached program code allocation state memory) :
    CertiLean.Runtime.ArgumentsReady [.tagged 0, .tagged 7] state true ∧
      CertiLean.Runtime.ArgumentsReady [.tagged 0, .tagged 7] state false := by
  have scalars : ∀ value ∈ ([.tagged 0, .tagged 7] : List CertiLean.Runtime.Value),
      ∀ address, value ≠ .heap address := by
    intro value member address
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp
  exact ⟨reached.argumentsReady_of_scalars scalars, reached.argumentsReady_of_scalars scalars⟩

/-- The closure-owned claim at reached memories runs at kept arguments that name no heap object
with no `ArgumentsReady` premise. -/
example {program runtime projectionIds globals P function declaration body code keep tagged shared
      room closures applyClosure}
    (refines : ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P
      function declaration body code keep tagged shared room closures applyClosure)
    (arguments : List CertiLean.Runtime.Value) (state entryState bodyState)
    (result : CertiLean.Runtime.Value)
    (scalars : ∀ value ∈ keptArguments keep declaration.params.toList arguments,
      ∀ address, value ≠ .heap address) discriminants sharedValues typed bound execution :=
  ClosureReachedRun.of_scalars scalars fun ready =>
    refines.2 arguments state entryState result bodyState ready discriminants sharedValues typed
      bound execution

/-- The premise `none` of the claims keeping no parameter holds, by `rfl`, at the selector that
certify builds from no kept names. -/
example : ∀ param : Lean.Compiler.LCNF.Param .impure,
    List.elem param.fvarId.name ([] : List Lean.Name) = false :=
  fun _ => rfl

/-- A closure-owned claim at reached memories whose selector keeps no parameter gives the claim
without `ArgumentsReady` (`ModuleEntryClosureOwnedUnkeptRefines`). -/
example {program runtime projectionIds globals P function declaration body code tagged shared
      room closures applyClosure}
    (refines : ModuleEntryClosureOwnedReachedRefines program runtime projectionIds globals P
      function declaration body code (fun param => List.elem param.fvarId.name []) tagged shared
      room closures applyClosure) :
    ModuleEntryClosureOwnedUnkeptRefines program runtime projectionIds globals P function
      declaration body code (fun param => List.elem param.fvarId.name []) tagged shared room
      closures applyClosure :=
  refines.unkept fun _ => rfl

end CertiLeanTest.Closure.ClosureReachedScalars

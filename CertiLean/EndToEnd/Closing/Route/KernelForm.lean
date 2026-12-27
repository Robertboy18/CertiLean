/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.KernelForm
public import CertiLean.EmitC.VariableIndex
public import CertiLean.EndToEnd.Closing.Route.Shared

/-!
# The entry checks of a callee of the counted route, in the form that the kernel evaluates

The entry checks look every variable of a body up among the variables in scope, once where a `let` binds it and once for
each use. `entryChecksInKernel` is `entryChecksAt` without a scan of these variables (`EmitC.containsVariable`), so its
cost grows with the length of a chain of `let`s and not with the square of the length. `of_sharedChecksInKernel` and
`of_entryChecksInKernel` are `of_sharedChecks` and `of_entryChecksAt` for a check in this form.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Input

open CertiLean.EmitC

/-- `entryChecksAt`, in the form that the kernel evaluates. -/
kernel_form entryChecksInKernel : entryChecksAt using containsVariable_eq

/-- `of_entryChecksAt` for a check in the form that the kernel evaluates. -/
theorem of_entryChecksInKernel (input reference : Input) (same : input.recording = reference.recording)
    {evaluation : Evaluation} (evaluation_eq : input.evaluation = evaluation) {names : Bool}
    (checked : (input.withEvaluation evaluation evaluation_eq).entryChecksInKernel reference names = true) :
    (input.withEvaluation evaluation evaluation_eq).entryChecksWithNames names = true := by
  rw [entryChecksInKernel_eq] at checked
  exact of_entryChecksAt input reference same evaluation_eq checked

/-- `of_sharedChecks` for a check in the form that the kernel evaluates. -/
theorem of_sharedChecksInKernel (input reference : Input) (same : input.recording = reference.recording)
    {evaluation : Evaluation} (evaluation_eq : input.evaluation = evaluation)
    (checked : (input.withEvaluation evaluation evaluation_eq).entryChecksInKernel reference
      reference.localNamesIndexed = true) :
    input.RouteCalleeReady := by
  rw [entryChecksInKernel_eq] at checked
  exact of_sharedChecks input reference same evaluation_eq checked

end CertiLean.EndToEnd.Closing.Input

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Evaluation.Phases
public import CertiLean.ToClight.KernelForm
public import CertiLean.ToClight.Ready.OnePass

import all CertiLean.EndToEnd.Evaluation.Reuse
import all CertiLean.ToClight.KernelForm

/-!
# The evaluation, in the form that the kernel evaluates

`evaluateInKernel` is `evaluate` (`evaluateInKernel_eq`) with cheaper forms of some of its parts:

* the readiness of the function section, whose seven checks each go through every body and build a certificate, by one
  pass over the bodies that makes all tests of a node (`FunctionSectionReadiness.checkOnce`);
* the lowering, by structural recursion in the place of a measure (`ToClight.lowerExpr.structural`);
* the lookup of names in lists, by an index (`ToClight.containsIndexed`, `ToClight.redeclaresIndexed`), and the search
  for the main function, by the list of the declarations (`Initialization.find_declaration_eq`);
* the functions that a unit takes from the integer table of `lean.h`, by an index of the table
  (`ToClight.select_headerSymbols_eq`).

The kernel checks the equation of a certificate, `evaluate cfg r = .ok e`, as `evaluateInKernel cfg r = .ok e`
(`evaluate_of_inKernel`). For a large recording it checks the stages of `evaluate_of_phases` one at a time, in the same
forms: `FunctionSectionReadiness.checkOnce`, `evaluateFunctionsInKernel`, `initializationTextInKernel`, `buildInKernel`
and `lowerWithDefinitionsInKernel`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.EmitC

/-- `evaluate`, in the form that the kernel evaluates. -/
kernel_form evaluateInKernel : evaluate using
  FunctionSectionReadiness.checkOnce_eq,
  ToClight.ofType.structural_eq,
  ToClight.lowerExpr.structural_eq, ToClight.lowerExprList.structural_eq, ToClight.lowerLValue.structural_eq,
  ToClight.lowerStatements.structural_eq,
  ToClight.containsIndexed_eq, ToClight.containsBytesIndexed_eq, ToClight.containsBytesIndexed_eq_hasBytes,
  ToClight.select_headerSymbols_eq,
  ToClight.redeclaresIndexed_eq, Initialization.find_declaration_eq

/-- The equation of a certificate from the one that the kernel checks. -/
theorem evaluate_of_inKernel {cfg : Config} {r : Recording} {e : Evaluation}
    (checked : evaluateInKernel cfg r = .ok e) : evaluate cfg r = .ok e := by
  rw [← evaluateInKernel_eq, checked]

/-- The equation of the single check from the equation of a certificate. -/
theorem evaluateInKernel_of {cfg : Config} {r : Recording} {e : Evaluation}
    (evaluated : evaluate cfg r = .ok e) : evaluateInKernel cfg r = .ok e := by
  rw [evaluateInKernel_eq, evaluated]

/-! ## One stage at a time -/

/-- `evaluateFunctions`, in the form that the kernel evaluates. -/
kernel_form evaluateFunctionsInKernel : evaluateFunctions using
  ToClight.ofType.structural_eq,
  ToClight.lowerExpr.structural_eq, ToClight.lowerExprList.structural_eq, ToClight.lowerLValue.structural_eq,
  ToClight.lowerStatements.structural_eq

/-- `Initialization.initializationAndMainText`, in the form that the kernel evaluates. -/
kernel_form initializationTextInKernel : Initialization.initializationAndMainText using
  Initialization.find_declaration_eq

/-- `Clight.build`, in the form that the kernel evaluates. -/
kernel_form buildInKernel : Clight.build using Initialization.find_declaration_eq

/-- `lowerWithDefinitions`, in the form that the kernel evaluates. -/
kernel_form lowerWithDefinitionsInKernel : lowerWithDefinitions using
  ToClight.ofType.structural_eq,
  ToClight.lowerExpr.structural_eq, ToClight.lowerExprList.structural_eq, ToClight.lowerLValue.structural_eq,
  ToClight.lowerStatements.structural_eq,
  ToClight.containsIndexed_eq, ToClight.containsBytesIndexed_eq, ToClight.containsBytesIndexed_eq_hasBytes,
  ToClight.select_headerSymbols_eq,
  ToClight.redeclaresIndexed_eq

end CertiLean.EndToEnd

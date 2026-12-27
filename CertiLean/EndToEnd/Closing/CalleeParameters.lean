/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Callee

/-!
# The parameter fields of a generated callee, from one check

`calleeParametersCheck directContext state declaration targets` is one Boolean on the recorded
data of a declaration: no parameter is of the void type (tested on the UTF-8 bytes of the type's
name, `Utf8.Expr.bytesIsVoid`), and each parameter is ready for the C parameter of its position
in `targets`, in the lowering locals of `state`, as a scalar of a row (`ScalarRow`) or as an
object (`calleeParametersReady`). For every declaration whose check passes:

* `nonvoid_of_calleeParametersCheck`: the parameters that are not void are all the parameters;
* `ready_of_calleeParametersCheck`: the `CalleeParameterReady` facts of the parameters that are
  not void, the list a `GeneratedCallee` binds;
* `checkedOrigins`: lexical origins of those parameters at `state`, chosen, whose C parameters
  are `targets` (`clightParameters_checkedOrigins`);
* `localTypes_of_calleeParametersCheck`: the emitter context types each parameter at its LCNF
  type.

These are the parameter fields `origins`, `parameters_eq`, `parametersByValue` and
`parameterTypes` of a `GeneratedCallee`; `certilean_certificate callee` takes them from the kernel's
evaluation of the check.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- Whether no parameter of `declaration` is void and each one is ready for the C parameter of
its position in `targets`, in the lowering locals of `state`, as a scalar or an object. -/
def calleeParametersCheck (directContext : Direct.Context) (state : ToClight.State)
    (declaration : Decl .impure) (targets : List (Clight.Ident × Clight.CType)) : Bool :=
  (declaration.params.toList.all fun parameter => !Utf8.Expr.bytesIsVoid parameter.type) &&
    calleeParametersReady directContext state.locals declaration.params.toList targets

variable {directContext : Direct.Context} {state : ToClight.State} {declaration : Decl .impure}
  {targets : List (Clight.Ident × Clight.CType)}

/-- The parameters of a declaration whose `calleeParametersCheck` passes are not void. -/
theorem nonvoid_of_calleeParametersCheck
    (checked : calleeParametersCheck directContext state declaration targets = true) :
    (declaration.params.toList.filter fun parameter => !parameter.type.isVoid) =
      declaration.params.toList := by
  simp only [calleeParametersCheck, Bool.and_eq_true, List.all_eq_true,
    Utf8.Expr.bytesIsVoid_eq] at checked
  exact List.filter_eq_self.mpr checked.1

/-- `calleeParametersCheck` is sound: each parameter that is not void is ready for the C
parameter of its position. -/
theorem ready_of_calleeParametersCheck
    (checked : calleeParametersCheck directContext state declaration targets = true) :
    List.Forall₂ (CalleeParameterReady directContext state.locals)
      (declaration.params.toList.filter fun parameter => !parameter.type.isVoid) targets := by
  rw [nonvoid_of_calleeParametersCheck checked]
  simp only [calleeParametersCheck, Bool.and_eq_true] at checked
  exact of_calleeParametersReady checked.2

/-- Origins of the parameters of a declaration whose `calleeParametersCheck` passes, chosen;
every choice has the checked C parameters (`clightParameters_checkedOrigins`). -/
noncomputable def checkedOrigins
    (checked : calleeParametersCheck directContext state declaration targets = true) :
    ParameterVariableData (LocalBindingOrigin directContext LP64ClightContext.context state)
      (declaration.params.toList.filter fun parameter => !parameter.type.isVoid) :=
  Classical.choose (calleeOrigins (ready_of_calleeParametersCheck checked))

/-- The C parameters of `checkedOrigins` are the checked C parameters. -/
theorem clightParameters_checkedOrigins
    (checked : calleeParametersCheck directContext state declaration targets = true) :
    (checkedOrigins checked).clightParameters = targets :=
  Classical.choose_spec (calleeOrigins (ready_of_calleeParametersCheck checked))

/-- The emitter context gives each parameter of a declaration whose `calleeParametersCheck`
passes its LCNF type. -/
theorem localTypes_of_calleeParametersCheck
    (checked : calleeParametersCheck directContext state declaration targets = true) :
    ∀ parameter ∈ declaration.params.toList,
      directContext.localType parameter.fvarId = some parameter.type := by
  have ready := ready_of_calleeParametersCheck checked
  rw [nonvoid_of_calleeParametersCheck checked] at ready
  exact localType_of_calleeParametersReady ready

end CertiLean.EndToEnd.Closing

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Ready

/-!
# The parameters of a lexical scope

`Scope.addParams` adds the variables of a parameter list to a lexical scope. This module
characterizes the result:

* `Scope.addParams_used`: a name used after adding the parameters is a parameter or was used
  before;
* `Scope.addParams_variables`: a parameter and every variable of the scope are variables after
  adding the parameters;
* `Scope.of_addParams_variables`: conversely, a variable after adding the parameters is a
  parameter or a variable of the scope.
-/

@[expose] public section

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

/-- A name used after adding parameters to a scope is a parameter or was used in the scope. -/
theorem Scope.addParams_used {fvarId : FVarId} :
    ∀ {scope : Scope} {parameters : List (Param .impure)},
      (scope.addParams parameters).used fvarId →
        fvarId ∈ parameters.map (·.fvarId) ∨ scope.used fvarId
  | _, [], used => .inr used
  | _, parameter :: parameters, used => by
      rcases Scope.addParams_used (parameters := parameters) used with member | used
      · exact .inl (List.mem_cons_of_mem _ member)
      · rcases used with rfl | used
        · exact .inl List.mem_cons_self
        · exact .inr used

/-- A parameter and every variable of a scope are variables after adding the parameters. -/
theorem Scope.addParams_variables {fvarId : FVarId} :
    ∀ {scope : Scope} {parameters : List (Param .impure)},
      fvarId ∈ parameters.map (·.fvarId) ∨ scope.variables fvarId →
        (scope.addParams parameters).variables fvarId
  | _, [], bound => by
      rcases bound with member | inScope
      · cases member
      · exact inScope
  | _, parameter :: parameters, bound => by
      apply Scope.addParams_variables (parameters := parameters)
      rcases bound with member | inScope
      · rcases List.mem_cons.mp member with rfl | member
        · exact .inr (.inl rfl)
        · exact .inl member
      · exact .inr (.inr inScope)

/-- A variable after adding parameters to a scope is a parameter or a variable of the scope. -/
theorem Scope.of_addParams_variables {fvarId : FVarId} :
    ∀ {scope : Scope} {parameters : List (Param .impure)},
      (scope.addParams parameters).variables fvarId →
        fvarId ∈ parameters.map (·.fvarId) ∨ scope.variables fvarId
  | _, [], bound => .inr bound
  | _, parameter :: parameters, bound => by
      rcases Scope.of_addParams_variables (parameters := parameters) bound with member | inScope
      · exact .inl (List.mem_cons_of_mem _ member)
      · rcases inScope with rfl | inScope
        · exact .inl List.mem_cons_self
        · exact .inr inScope

end CertiLean

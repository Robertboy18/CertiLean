/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.LabelAttribute
public meta import Lean.Meta.Tactic.Simp.RegisterCommand

public import Lean.LabelAttribute
public import Lean.Meta.Tactic.Simp.RegisterCommand

/-!
# Attributes of the tactic library

This module registers the simp sets and label attributes that the tactics of
`CertiLean.Tactic` read. Lean only lets a module use an attribute that an
imported module registered, so registration is kept apart from use; lemmas
are tagged in the modules that prove them or, for core lemmas, next to the
tactic that reads the attribute. Each registration below names its reader and
the shape a tagged declaration must have. The simp sets are only used as
`simp only [set]` inside their tactic and are never part of the global simp
set. An attribute for a tool that does not exist yet is registered with the
change that adds the tool.
-/

@[expose] public section

namespace CertiLean.Tactic

open Lean

/--
Monad normalization for `lowering_cases`: equations that rewrite a hypothesis
`computation = .ok result` into a chain of binds of primitive steps
(associativity of `bind`, `pure_bind`, the `Except` and `liftM` binds, list
traversals, and the Boolean and `if` reductions that decide a known branch).
The normal form is a right-nested bind whose head is a single step.
-/
register_simp_attr lower_monad_simps

/--
Step evaluation for `lowering_cases`: equations that compute the result of
one primitive step of `Except ε` or `StateT σ (Except ε)` (`pure`, `get`,
`set`, `modify`, `modifyGet`, lifts and `throw`) and split the resulting
constructor equations. The normal form is a conjunction of equations between
the step's outputs and the values it determines, or `False` for a `throw`.
-/
register_simp_attr lower_step_simps

/--
Premise facts that `clight_steps` uses without being given them. A tagged
declaration proves a premise of a `ClightSemantics.Step` constructor (an
`EvalExpr` or `EvalExprList` judgment, a `Continuation.IsCall` fact, or an
equation for `fundefType`), possibly after instantiating its arguments, and
none of its hypotheses mentions the execution state.
-/
register_label_attr clight_step

/--
`@[kernel_exempt "reason"]` marks a definition that `#assert_kernel_reducible`
accepts although the kernel cannot (or cannot cheaply) unfold it: an opaque
constant, a constant built on an axiom that is not a proposition, or a
definition by well-founded recursion. The reason is printed by
`#kernel_blockers`. Only declarations of the current module can be tagged.
-/
syntax (name := kernel_exempt) "kernel_exempt " str : attr

/-- The reasons recorded by `@[kernel_exempt "reason"]`. -/
initialize kernelExemptAttr : ParametricAttribute String ←
  registerParametricAttribute {
    name := `kernel_exempt
    descr := "a definition that #assert_kernel_reducible accepts, with the reason"
    getParam := fun _ stx => do
      match stx[1].isStrLit? with
      | some reason => return reason
      | none => throwError "kernel_exempt: expected a reason string"
  }

end CertiLean.Tactic

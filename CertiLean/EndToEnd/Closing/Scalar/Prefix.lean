/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Joined.Callee
public import CertiLean.Simulation.Concrete.Jump.ScalarPrefix

import all Lean.Compiler.LCNF.Basic

/-!
# The bodies that `ScalarPrefix.check` accepts, as bodies of the join route

The facts of a callee's body that the join route takes from `JoinBodyReady` (no self call, the
partial applications, the compiler readiness, `selfCallsReady_of_joinBodyReady` and its
companions) hold for the bodies whose `let` steps have the shapes of the route. A body that
`ScalarPrefix.check` accepts is such a body when the field reads of its prefix count as `let`
steps:

* `ScalarPrefix.readCheck_value`: a `let` that `ScalarPrefix.readCheck` accepts binds a `sproj` or
  a `uproj`;
* `ScalarPrefix.joinBodyCheck_of_check`: a body that `ScalarPrefix.check` accepts with the `let`
  check `letCheck` is accepted by `JoinBodyReady.check` under the same join declarations with every
  `let` check that accepts the `let`s of `letCheck` and the field reads of `ScalarPrefix.readCheck`.

They hold for every body. On the closing side:

* `Closing.scalarPrefixBodyCheck`: the selection test of such bodies, on the body alone;
* `Closing.Input.ScalarPrefixBody extraCheck functionArity`: the body facts of the join route
  (`Closing.Input.JoinStepsBody`) with `ScalarPrefix.check` in place of `JoinBodyReady.check`;
* `Closing.Input.ScalarPrefixBody.joinStepsBody`: such a body has the facts `JoinStepsBody` with
  the `let`s of `extraCheck` and the field reads of `ScalarPrefix.readCheck`;
* `Closing.Input.scalarPrefixBodyWith`: the Boolean check of `ScalarPrefixBody`, which the kernel
  evaluates, sound by `Closing.Input.ScalarPrefixBody.of_check`;
* `Closing.Input.CalleeEntryReady.scalarPrefixCallee`: the callee of such a body, in every checked
  program with the input of the declaration's program and every runtime.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EmitC

/-- A `let` that `ScalarPrefix.readCheck` accepts reads a scalar field (`sproj`) or a `usize`
field (`uproj`). -/
theorem ScalarPrefix.readCheck_value {declaration : LetDecl .impure}
    (checked : ScalarPrefix.readCheck declaration = true) :
    (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, declaration.value = .uproj index objectId := by
  unfold ScalarPrefix.readCheck at checked
  split at checked
  · rename_i wordIndex offset objectId valueShape
    exact .inl ⟨wordIndex, offset, objectId, valueShape⟩
  · rename_i index objectId valueShape
    exact .inr ⟨index, objectId, valueShape⟩
  · cases checked

/-- **The prefix check is a join-body check with the field reads as `let` steps.** A body that
`ScalarPrefix.check` accepts under the join declarations `joins` with the `let` check `letCheck` is
accepted by `JoinBodyReady.check` under `joins` with every `let` check `widerCheck` that accepts
the `let`s that `letCheck` accepts (`widen`) and the field reads that `ScalarPrefix.readCheck`
accepts (`reads`): each join declaration of the prefix is a `jp` that `JoinBodyReady.check`
accepts, each field read a `let` step, and the rest is accepted with the wider `let` check
(`JoinBodyReady.check_of_letCheck`). For every body. -/
theorem ScalarPrefix.joinBodyCheck_of_check {directContext : Direct.Context} {returnType : Expr}
    {leafCheck : Code .impure → Bool} {letCheck widerCheck : LetDecl .impure → Bool}
    (widen : ∀ declaration, letCheck declaration = true → widerCheck declaration = true)
    (reads :
      ∀ declaration, ScalarPrefix.readCheck declaration = true → widerCheck declaration = true) :
    ∀ (joins : List (FunDecl .impure)) (code : Code .impure),
      ScalarPrefix.check directContext returnType leafCheck letCheck joins code = true →
        JoinBodyReady.check directContext returnType leafCheck widerCheck joins code = true
  | joins, .jp ⟨fvarId, binderName, params, type, value⟩ next, checked => by
      simp only [ScalarPrefix.check, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with whole | ⟨⟨fresh, body⟩, rest⟩
      · exact JoinBodyReady.check_of_letCheck widen joins _ whole
      · simp only [JoinBodyReady.check, JoinBodyReady.checkWith, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true]
        exact .inl ⟨⟨fresh, JoinBodyReady.check_of_letCheck widen joins value body⟩,
          ScalarPrefix.joinBodyCheck_of_check widen reads _ next rest⟩
  | joins, .let declaration next, checked => by
      simp only [ScalarPrefix.check, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with whole | ⟨read, rest⟩
      · exact JoinBodyReady.check_of_letCheck widen joins _ whole
      · simp only [JoinBodyReady.check, JoinBodyReady.checkWith, Bool.true_and, Bool.or_eq_true,
          Bool.and_eq_true]
        exact .inl ⟨.inr (reads _ read),
          ScalarPrefix.joinBodyCheck_of_check widen reads joins next rest⟩
  | joins, .return fvarId, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.return fvarId) checked
  | joins, .jmp fvarId arguments, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.jmp fvarId arguments) checked
  | joins, .cases cases, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.cases cases) checked
  | joins, .fun a1 a2 a3, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.fun a1 a2 a3) checked
  | joins, .unreach a1, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.unreach a1) checked
  | joins, .oset a1 a2 a3 a4 a5, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.oset a1 a2 a3 a4 a5) checked
  | joins, .uset a1 a2 a3 a4 a5, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.uset a1 a2 a3 a4 a5) checked
  | joins, .sset a1 a2 a3 a4 a5 a6 a7, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.sset a1 a2 a3 a4 a5 a6 a7) checked
  | joins, .setTag a1 a2 a3 a4, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.setTag a1 a2 a3 a4) checked
  | joins, .inc a1 a2 a3 a4 a5 a6, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.inc a1 a2 a3 a4 a5 a6) checked
  | joins, .dec a1 a2 a3 a4 a5 a6 a7, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.dec a1 a2 a3 a4 a5 a6 a7) checked
  | joins, .del a1 a2 a3, checked =>
      JoinBodyReady.check_of_letCheck widen joins (.del a1 a2 a3) checked

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace Closing

/-- The selection test of the join route with a spine prefix of join declarations and field
reads, on the body `code` with the result type `returnType` and the parameters `parameters` under
the emitter context `directContext`: `joinCallsBodyCheck` with projection and unbox `let`s, with
`ScalarPrefix.check` in place of `JoinBodyReady.check`. -/
def scalarPrefixBodyCheck (directContext : Direct.Context) (returnType : Expr)
    (parameters : List (Param .impure)) (code : Code .impure) : Bool :=
  ScalarPrefix.check directContext returnType (fun _ => false)
      (fun declaration => JoinLetStep.check declaration ||
        match declaration.value with
        | .fap name _ => directContext.currentFunction != name
        | .oproj .. | .unbox _ => true
        | _ => false) [] code &&
    joinLexicalCheck (joinTagRoot code) (lineArity directContext) (parameters.map (·.fvarId))
      (parameters.map (·.fvarId)) [] code

namespace Input

variable {input : Input}

variable (input) in
/--
The body facts of the join route with a spine prefix of join declarations and field reads, with
the `let`s of `extraCheck` and the function arities `functionArity`: a body that
`ScalarPrefix.check` accepts with no leaf and the `let` check that accepts the steps of
`JoinLetStep.check` and the `let`s of `extraCheck` and which passes `joinLexicalCheck` over
`functionArity` from the parameters, and at most `closureMaxArgs` parameters, none of them of the
void type. `JoinStepsBody` with `ScalarPrefix.check` in place of `JoinBodyReady.check`.
-/
structure ScalarPrefixBody (extraCheck : LetDecl .impure → Bool)
    (functionArity : Name → Option Nat) : Prop where
  prefixBody :
    ScalarPrefix.check input.directContext input.declaration.type (fun _ => false)
      (fun declaration => JoinLetStep.check declaration || extraCheck declaration) []
      input.code = true
  lexical :
    joinLexicalCheck (joinTagRoot input.code) functionArity (input.parameters.map (·.fvarId))
      (input.parameters.map (·.fvarId)) [] input.code = true
  unboxed : input.declaration.params.size ≤ (input.resolved.context input.runtime).closureMaxArgs
  nonvoid : ∀ parameter ∈ input.parameters, parameter.type.isVoid = false

/-- A body with the facts `ScalarPrefixBody extraCheck functionArity` has the body facts
`JoinStepsBody` of the join route with the `let`s of `extraCheck` and the field reads of
`ScalarPrefix.readCheck`: `ScalarPrefix.joinBodyCheck_of_check` on its prefix check. For every
input. -/
theorem ScalarPrefixBody.joinStepsBody {extraCheck : LetDecl .impure → Bool}
    {functionArity : Name → Option Nat} (body : input.ScalarPrefixBody extraCheck functionArity) :
    input.JoinStepsBody
      (fun declaration => extraCheck declaration || ScalarPrefix.readCheck declaration)
      functionArity where
  stepBody :=
    ScalarPrefix.joinBodyCheck_of_check
      (fun _ accepted => by
        simp only [Bool.or_eq_true] at accepted ⊢
        exact accepted.imp_right .inl)
      (fun _ read => by simp [read]) [] _ body.prefixBody
  lexical := body.lexical
  unboxed := body.unboxed
  nonvoid := body.nonvoid

variable (input) in
/-- The Boolean check of `ScalarPrefixBody extraCheck functionArity`, which the kernel evaluates:
`ScalarPrefix.check` with no leaf and the `let` check `JoinLetStep.check d || extraCheck d`,
`joinLexicalCheck` over `functionArity` from the parameters,
`unboxedCheck` and `nonvoidCheck`. -/
def scalarPrefixBodyWith (extraCheck : LetDecl .impure → Bool)
    (functionArity : Name → Option Nat) : Bool :=
  ScalarPrefix.check input.directContext input.declaration.type (fun _ => false)
      (fun declaration => JoinLetStep.check declaration || extraCheck declaration) []
      input.code &&
    joinLexicalCheck (joinTagRoot input.code) functionArity (input.parameters.map (·.fvarId))
      (input.parameters.map (·.fvarId)) [] input.code &&
    input.unboxedCheck && input.nonvoidCheck

/-- `scalarPrefixBodyWith` is sound: a body that it accepts has the facts `ScalarPrefixBody`. -/
theorem ScalarPrefixBody.of_check {extraCheck : LetDecl .impure → Bool}
    {functionArity : Name → Option Nat}
    (checked : input.scalarPrefixBodyWith extraCheck functionArity = true) :
    input.ScalarPrefixBody extraCheck functionArity := by
  simp only [scalarPrefixBodyWith, unboxedCheck, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨prefixBody, lexical⟩, unboxed⟩, nonvoid⟩ := checked
  exact ⟨prefixBody, lexical, of_decide_eq_true unboxed, nonvoid_of_nonvoidCheck nonvoid⟩

/-- The callee of a declaration with the entry facts `CalleeEntryReady` and the body facts
`ScalarPrefixBody extraCheck functionArity`, whose `let`s of `extraCheck` satisfy `extraStep`
(`extraSound`) and have the step shapes of `CalleeEntryReady.joinStepsCallee` (`extraShape`), with
the globals of the constructor tags of `joinTagRoot input.code` and the arities `functionArity`,
which the emitter context covers (`covered`): `CalleeEntryReady.joinStepsCallee` at
`ScalarPrefixBody.joinStepsBody`, whose field reads are `sproj` and `uproj` steps
(`ScalarPrefix.readCheck_value`). -/
noncomputable def CalleeEntryReady.scalarPrefixCallee (ready : input.CalleeEntryReady)
    {extraCheck : LetDecl .impure → Bool} {functionArity : Name → Option Nat}
    (body : input.ScalarPrefixBody extraCheck functionArity) {extraStep : LetDecl .impure → Prop}
    (extraSound : ∀ declaration, extraCheck declaration = true → extraStep declaration)
    (extraShape : ∀ declaration, extraStep declaration →
      (∃ name arguments, declaration.value = .fap name arguments ∧
        name ≠ input.directContext.currentFunction) ∨
      (∃ index objectId, declaration.value = .oproj index objectId) ∨
      (∃ valueId, declaration.value = .unbox valueId) ∨
      (∃ wordIndex offset objectId, declaration.value = .sproj wordIndex offset objectId) ∨
      ∃ index objectId, declaration.value = .uproj index objectId)
    (covered :
      Readiness.ContextCoversGlobals input.directContext
        (bodyGlobals (joinTagRoot input.code) functionArity))
    (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    [SameInput program input.program] : JoinedCallee program runtime :=
  ready.joinStepsCallee body.joinStepsBody
    (extraStep := fun declaration =>
      extraStep declaration ∨ ScalarPrefix.readCheck declaration = true)
    (fun declaration accepted =>
      ((Bool.or_eq_true _ _).mp accepted).imp_left (extraSound declaration))
    (fun declaration step => step.elim (extraShape declaration)
      fun read => .inr (.inr (.inr (ScalarPrefix.readCheck_value read))))
    covered program runtime

end Input

end Closing

end CertiLean.EndToEnd

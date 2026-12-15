/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Step
import CertiLeanAsm.Globals
import CertiLeanAsm.Assign
import CertiLeanAsm.Hypotheses

/-!
# Statements: assignments and calls are CompCert4Lean's

For every checked program `program` and every runtime:
* `eval_exprlist`: if our semantics evaluates the arguments of a call (`EvalExprList`: each
  argument evaluated and cast to its parameter type), CompCert4Lean's `eval_exprlist` evaluates
  the translated arguments at the translated types to the values under `Values.val`, at every
  global environment `ge` with `Expr.Agrees`;
* `assign`: from a state matching ours (`Step.Match`), our assignment step is matched by
  `step_assign` of `Clight.step1` to a state matching ours in the memory after the assignment, at
  every `ge`;
* `call`: from a matching state, our call step is matched by `step_call` to a matching calling
  state with a `Kcall` frame, at the global environment `Clight.globalenv q` of every translation
  `q` of `program`;
* `external`: at the runtime interface `closed` there is no external call, so ours has no builtin
  step and no step of an external function.

Each lemma takes the match of the state before the step and the premises of our step constructor,
so that a case on our `Step` is one application.
-/

namespace CertiLean.Step

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.ClightSemantics (EvalExpr EvalLValue EvalExprList fundefType)
open CompCert4Lean.Cfrontend CompCert4Lean.Lib CompCert4Lean.Lib.Maps
open CompCert4Lean.Common.Events (E0)
open CompCert4Lean.Common.ExternalCalls (ExternalCalls)
open Translate (ident statement)
open Values (val)

/-- **No external calls at `closed`**: for every checked program, the external-call relation of
our model at the runtime interface `closed` never holds. So ours has no `builtin` step and no
`externalFunction` step at `closed`. -/
theorem external {program : CheckedProgram} {ef : Clight.ExternalFunction} {vs : List Value}
    {memory : Memory.State} {t : Unit} {v : Value} {memory' : Memory.State}
    (h : (clightModel program closed).externalCall ef vs memory t v memory') : False :=
  h

open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt (Z.of_nat)

variable [BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)]
  [BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)]
  {program : CheckedProgram} {runtime : Runtime.Interface} {ge : Clight.genv}
  {locals : ClightSemantics.LocalEnvironmentData Block} {temps : Clight.Ident → Option Value}
  {memory : Memory.State} {e : Clight.env} {le : Clight.temp_env}
  {m : CompCert4Lean.Common.Memory.Mem.mem}

/-- **Argument lists agree.** For every checked program, runtime and global environment `ge`, given
`Expr.Agrees`: if our semantics evaluates the arguments `as` at the parameter types `ts` to `vs`
(each value cast to its type), CompCert4Lean's `eval_exprlist` evaluates the translated arguments at
the translated types to `vs.map val`. -/
theorem eval_exprlist (h : Expr.Agrees program ge locals temps memory e le m) :
    ∀ {as : List Clight.Expr} {ts : List Clight.CType} {vs : List Value},
      EvalExprList (clightModel program runtime) locals temps memory as ts vs →
        Clight.eval_exprlist ge e le m (as.map Translate.expr) (Translate.types ts) (vs.map val)
  | _, _, _, .nil => .nil
  | _, _, _, .cons heval hcast hl => .cons _ _ _ _ _ _ _ (Expr.eval_expr_val h heval) (by
      rw [Expr.typeof_expr]
      exact Cast.sem_cast_val (CertiLean.Memory.valid h.memory _).weak hcast)
      (eval_exprlist h hl)

variable {f : Clight.Function} {k : ClightSemantics.Continuation (clightModel program runtime)}
  {s' : Clight.state}

/-- **Assignments agree.** For every checked program, runtime, global environment `ge` and
external-call model `xi`: if our state at `l = r` matches `s'`, and our assignment step evaluates
`l` to a location, `r` to `v`, casts `v` to `v'` at the type of `l` and assigns it, giving the
memory `memory'`, then `Clight.step1` steps from `s'` with the empty trace (`step_assign`) to a
state matching our state after the step, `skip` in `memory'`. -/
theorem assign (xi : ExternalCalls) {l r : Clight.Expr} {b : Block}
    {o : Offset} {bf : Bitfield} {v v' : Value} {memory' : Memory.State}
    (hm : Match program ge (.executing f (.assign l r) k locals temps memory) s')
    (hl : EvalLValue (clightModel program runtime) locals temps memory l b o bf)
    (hr : EvalExpr (clightModel program runtime) locals temps memory r v)
    (hc : (clightModel program runtime).cast v r.typeOf l.typeOf memory = some v')
    (ha : (clightModel program runtime).assign l.typeOf memory b o bf v' memory') :
    ∃ s₂', Clight.step1 xi ge s' E0 s₂' ∧
      Match program ge (.executing f .skip k locals temps memory') s₂' := by
  cases hm with
  | executing h hk =>
    obtain ⟨m', hs, a⟩ := Assign.assign h.composites h.memory ha
    have hc' := Cast.sem_cast_val (CertiLean.Memory.valid h.memory _).weak hc
    rw [← Expr.typeof_expr, ← Expr.typeof_expr] at hc'
    rw [← Expr.typeof_expr] at hs
    exact ⟨_, Clight.step.step_assign _ _ _ _ _ _ _ _ _ _ _ _ _ (Expr.eval_lvalue_val h hl)
      (Expr.eval_expr_val h hr) hc' hs, .executing { h with memory := a } hk⟩

/-- **Calls agree.** For every checked program `program`, runtime, translation
`e : Translate.program program.input = .OK q` and external-call model `xi`, at the global
environment `Clight.globalenv q`: if our state at the call `r := a(as)` matches `s'`, and our call
step classifies the type of `a` as a function type with parameter types `ts`, evaluates `a` to `v`
and the arguments to `vs`, finds the function `fd` at `v` and checks its type, then `Clight.step1`
steps from `s'` with the empty trace (`step_call`) to a state matching our calling state of `fd`
with the arguments `vs` and the call frame. -/
theorem call {q : Clight.program}
    (e : Translate.program program.input = .OK q) (xi : ExternalCalls) {r : Option Clight.Ident}
    {a : Clight.Expr} {as : List Clight.Expr} {ts : List Clight.CType} {t : Clight.CType}
    {c : Clight.CallingConvention} {v : Value} {vs : List Value} {fd : Clight.Fundef}
    (hm : Match program (Clight.globalenv q) (.executing f (.call r a as) k locals temps memory) s')
    (hc : (clightModel program runtime).classifyFunction a.typeOf = some (ts, t, c))
    (ha : EvalExpr (clightModel program runtime) locals temps memory a v)
    (hl : EvalExprList (clightModel program runtime) locals temps memory as ts vs)
    (hf : (clightModel program runtime).findFunction v = some fd)
    (ht : fundefType fd = .function ts t c) :
    ∃ s₂', Clight.step1 xi (Clight.globalenv q) s' E0 s₂' ∧
      Match program (Clight.globalenv q) (.calling fd vs (.call r f locals temps k) memory)
        s₂' := by
  cases hm with
  | executing h hk =>
    have hc' : Cop.classify_fun (Clight.typeof (Translate.expr a)) =
        .fun_case_f (Translate.types ts) (Translate.type t) (Translate.cc c) := by
      rw [Expr.typeof_expr, Classify.classify_fun_type]
      change classifyFunctionType a.typeOf = _ at hc
      unfold classifyFunctionType at hc
      split at hc
      next hcase =>
        cases hc
        rw [hcase]
        rfl
      next => cases hc
    have ht' : Clight.type_of_fundef (Translate.fundef fd) =
        .Tfunction (Translate.types ts) (Translate.type t) (Translate.cc c) := by
      rw [Globals.type_of_fundef, ht]
      rfl
    exact ⟨_, Clight.step.step_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc'
      (Expr.eval_expr_val h ha) (eval_exprlist h hl) (Globals.funct e hf) ht',
      .calling h.composites h.symbols h.memory (.call h.locals h.temps hk)⟩

end CertiLean.Step

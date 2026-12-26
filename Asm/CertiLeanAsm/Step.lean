/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Expr
import CertiLean.CompCert.V318.Semantics.Step

/-!
# Statements: our Clight steps are CompCert4Lean's

For every checked program, every runtime, every CompCert4Lean global environment `ge` and every
external-call model `xi`:
* `Cont`, the continuation relation: our continuations against CompCert4Lean's, frame for frame,
  with the translated statements and functions, and in each call frame local variables and
  temporaries related by `Expr.Locals` and `Expr.Temps`. `call_cont` commutes with it
  (`Cont.call_cont`), and `IsCall` is `is_call_cont` (`Cont.isCall`).
* `Match`, the state relation: an executing state against `State` of the translated function and
  statement, with `Expr.Agrees` for the running frame; a calling state against `Callstate` of the
  translated function definition and the arguments under `Values.val`; a returning state against
  `Returnstate` of the returned value under `Values.val`; in the last two, the composite
  environments, the global symbols and the memories agree.
* The functions of `switch` and `goto` commute with the translation: `sem_switch_arg_val`,
  `select_switch_labeled`, `seq_of_labeled_statement_labeled`, and `find_label_statement`
  (`find_label` of the translation agrees with our `findLabel` under `Cont`, failures included).
* `step`, lockstep simulation: from matching states, every step of ours out of a `Plain` state
  (every state except those of an assignment, a call, a builtin, a `return`, a `skip` at the end of
  a function body, and a calling state) has the empty trace, and `Clight.step1` takes one step with
  the empty trace to a matching state.

The steps out of the excluded states (`assign`, `call`, `builtin`, `returnNone`, `returnSome`,
`skipCall`, `internalFunction`, `externalFunction`) are not simulated here: assignments, calls,
builtins and external functions are in `CertiLeanAsm.Step.Call`, and `CertiLeanAsm.Lockstep`
assembles all the steps.
-/

namespace CertiLean.Step

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.ClightSemantics (Continuation State findLabel findLabelInLabeled
  selectSwitch selectSwitchCase selectSwitchDefault sequenceOfLabeledStatements setOptionalTemp
  TempEnvironment)
open CompCert4Lean.Cfrontend CompCert4Lean.Lib CompCert4Lean.Lib.Maps
open CompCert4Lean.Foundation.Numbers.Rocq.Coq (zOfInt intOfZ intOfZ_zOfInt)
open Translate (ident statement labeled)
open Values (val)

variable {program : CheckedProgram} {runtime : Runtime.Interface}

/-- **The continuation relation**, frame for frame: `stop` is `Kstop`; `sequence`, `loopBody`,
`loopIncrement` and `switch` are `Kseq`, `Kloop1`, `Kloop2` and `Kswitch` of the translated
statements; a call frame is `Kcall` of the translated result identifier and function, with local
variables related by `Expr.Locals` and temporaries by `Expr.Temps`. For every program and runtime. -/
inductive Cont : Continuation (clightModel program runtime) → Clight.cont → Prop
  | stop : Cont .stop .Kstop
  | sequence {s k k'} : Cont k k' → Cont (.sequence s k) (.Kseq (statement s) k')
  | loopBody {b i k k'} : Cont k k' → Cont (.loopBody b i k) (.Kloop1 (statement b) (statement i) k')
  | loopIncrement {b i k k'} :
      Cont k k' → Cont (.loopIncrement b i k) (.Kloop2 (statement b) (statement i) k')
  | switch {k k'} : Cont k k' → Cont (.switch k) (.Kswitch k')
  | call {r f locals temps k e le k'} : Expr.Locals locals e → Expr.Temps temps le → Cont k k' →
      Cont (.call r f locals temps k) (.Kcall (r.map ident) (Translate.function f) e le k')

/-- `call_cont` commutes with `Cont`: the call continuations of related continuations are related,
for every program and runtime. -/
theorem Cont.call_cont {k : Continuation (clightModel program runtime)} {k' : Clight.cont}
    (h : Cont k k') : Cont k.callContinuation (Clight.call_cont k') := by
  induction h with
  | stop => exact .stop
  | sequence _ ih => exact ih
  | loopBody _ ih => exact ih
  | loopIncrement _ ih => exact ih
  | switch _ ih => exact ih
  | call hl ht hk => exact .call hl ht hk

/-- Our `IsCall` is `is_call_cont` on related continuations, for every program and runtime. -/
theorem Cont.isCall {k : Continuation (clightModel program runtime)} {k' : Clight.cont}
    (h : Cont k k') : k.IsCall ↔ Clight.is_call_cont k' := by
  cases h <;> exact Iff.rfl

/-- **The state relation**, for the checked program `program` and CompCert4Lean's global
environment `ge`, at every runtime: an executing state of ours is `State` of the translated
function and statement, with a related continuation and `Expr.Agrees` for its frame; a calling
state is `Callstate` of the translated function definition and the arguments under `val`, and a
returning state is `Returnstate` of the returned value under `val`, each with a related
continuation, agreeing composite environments, global symbols and memories. -/
inductive Match (program : CheckedProgram) (ge : Clight.genv) {runtime : Runtime.Interface} :
    State (clightModel program runtime) → Clight.state → Prop
  | executing {f s k locals temps memory k' e le m} :
      Expr.Agrees program ge locals temps memory e le m → Cont k k' →
      Match program ge (.executing f s k locals temps memory)
        (.State (Translate.function f) (statement s) k' e le m)
  | calling {fd args k memory k' m} :
      Composites.Agree program.composites ge.genv_cenv → Expr.Symbols program ge →
      CertiLean.Memory.Agrees memory m → Cont k k' →
      Match program ge (.calling fd args k memory)
        (.Callstate (Translate.fundef fd) (args.map val) k' m)
  | returning {v k memory k' m} :
      Composites.Agree program.composites ge.genv_cenv → Expr.Symbols program ge →
      CertiLean.Memory.Agrees memory m → Cont k k' →
      Match program ge (.returning v k memory) (.Returnstate (val v) k' m)

/-- The states whose steps `step` simulates, at every model: every executing state except those of
an assignment, a call, a builtin and a `return`, and those of a `skip` whose continuation is a call
continuation; and every returning state. -/
def Plain {model : ClightSemantics.Model} : State model → Prop
  | .executing _ (.assign ..) .. | .executing _ (.call ..) .. | .executing _ (.builtin ..) ..
  | .executing _ (.return _) .. => False
  | .executing _ .skip k .. => ¬ k.IsCall
  | .calling .. => False
  | _ => True

/-- Setting an optional temporary keeps `Expr.Temps`: if our temporaries `temps` agree with `le`,
then setting `r` to `v` in ours and its translation to `val v` in `le` (`set_opttemp`) agree, for
every program, runtime, identifier and value. -/
theorem temps_set {temps : TempEnvironment (clightModel program runtime)} {le : Clight.temp_env}
    (h : Expr.Temps temps le) (r : Option Clight.Ident) (v : Value) :
    Expr.Temps (setOptionalTemp r v temps) (Clight.set_opttemp (r.map ident) (val v) le) := by
  cases r with
  | none => exact h
  | some i =>
    intro j w hj
    simp only [setOptionalTemp, ClightSemantics.TempEnvironment.set] at hj
    by_cases e : j = i
    · subst e
      rw [ite_eq_left rfl] at hj
      cases hj
      exact PTree.gss (ident j) (val v) le
    · rw [ite_eq_right e] at hj
      exact (PTree.gso (val v) le (fun q => e (Values.ident_injective q))).trans (h j w hj)

/-! ## `switch` -/

/-- **The switch argument agrees**, for every value `v` and type `t`: `sem_switch_arg` of the
translations is our `switchArgument` as a `Z`, undefined cases included. -/
theorem sem_switch_arg_val (v : Value) (t : Clight.CType) :
    Cop.sem_switch_arg (val v) (Translate.type t) = (Scalar.switchArgument v t).map zOfInt := by
  unfold Cop.sem_switch_arg Scalar.switchArgument
  rw [Classify.classify_switch_type]
  cases classifySwitch t <;> cases v <;> simp only [Classify.switchCase, val, Option.map]
  · exact congrArg some (Words.unsigned_word (w := 32) _)
  · exact congrArg some (Words.unsigned_word (w := 64) _)

/-- `select_switch_default` commutes with the translation of labeled statements. -/
private theorem select_switch_default_labeled : ∀ ls : Clight.LabeledStatements,
    Clight.select_switch_default (labeled ls) = labeled (selectSwitchDefault ls)
  | .nil => rfl
  | .cons none _ _ => rfl
  | .cons (some _) _ ls => select_switch_default_labeled ls

/-- `select_switch_case` commutes with the translation of labeled statements. -/
private theorem select_switch_case_labeled (n : Int) : ∀ ls : Clight.LabeledStatements,
    Clight.select_switch_case (zOfInt n) (labeled ls) = (selectSwitchCase n ls).map labeled
  | .nil => rfl
  | .cons none _ ls => select_switch_case_labeled n ls
  | .cons (some c) s ls => by
    simp only [Translate.labeled, Option.map, Clight.select_switch_case, selectSwitchCase]
    by_cases e : c = n
    · subst e
      rw [ite_eq_left rfl]
      cases Coqlib.zeq (zOfInt c) (zOfInt c) with
      | left => rfl
      | right q => exact absurd rfl q
    · rw [ite_eq_right e]
      cases Coqlib.zeq (zOfInt c) (zOfInt n) with
      | left q => exact absurd (Words.zOfInt_injective q) e
      | right => exact select_switch_case_labeled n ls

/-- **`select_switch` commutes with the translation**, for every case value `n` and labeled
statements `ls`: it selects the translation of our `selectSwitch n ls`. -/
theorem select_switch_labeled (n : Int) (ls : Clight.LabeledStatements) :
    Clight.select_switch (zOfInt n) (labeled ls) = labeled (selectSwitch n ls) := by
  unfold Clight.select_switch selectSwitch
  rw [select_switch_case_labeled]
  cases selectSwitchCase n ls with
  | none => exact select_switch_default_labeled ls
  | some _ => rfl

/-- **`seq_of_labeled_statement` commutes with the translation**, for all labeled statements. -/
theorem seq_of_labeled_statement_labeled : ∀ ls : Clight.LabeledStatements,
    Clight.seq_of_labeled_statement (labeled ls) = statement (sequenceOfLabeledStatements ls)
  | .nil => rfl
  | .cons _ s ls => congrArg (Clight.statement.Ssequence (statement s))
      (seq_of_labeled_statement_labeled ls)

/-! ## `goto` -/

mutual

/-- **`find_label` agrees with our `findLabel`**, for every label `l`, statement `s` and related
continuations `k`, `k'`: both fail, or ours finds `(s₂, k₂)` and CompCert4Lean's finds the
translation of `s₂` with a continuation related to `k₂`. For every program and runtime. -/
theorem find_label_statement (l : Clight.Ident) : ∀ (s : Clight.Statement)
    {k : Continuation (clightModel program runtime)} {k' : Clight.cont}, Cont k k' →
    Option.Rel (fun a b => b.1 = statement a.1 ∧ Cont a.2 b.2) (findLabel l s k)
      (Clight.find_label (ident l) (statement s) k')
  | .skip, _, _, _ | .assign .., _, _, _ | .setTemp .., _, _, _ | .call .., _, _, _
  | .builtin .., _, _, _ | .break, _, _, _ | .continue, _, _, _ | .return _, _, _, _
  | .goto _, _, _, _ => .none
  | .sequence s₁ s₂, k, k', h => by
    have h₁ := find_label_statement l s₁ (Cont.sequence (s := s₂) h)
    have h₂ := find_label_statement l s₂ h
    simp only [findLabel, Translate.statement, Clight.find_label]
    generalize findLabel l s₁ (.sequence s₂ k) = a at h₁ ⊢
    generalize Clight.find_label (ident l) (statement s₁) (.Kseq (statement s₂) k') = a' at h₁ ⊢
    cases h₁ with
    | some r => exact .some r
    | none => exact h₂
  | .ifThenElse _ s₁ s₂, k, k', h => by
    have h₁ := find_label_statement l s₁ h
    have h₂ := find_label_statement l s₂ h
    simp only [findLabel, Translate.statement, Clight.find_label]
    generalize findLabel l s₁ k = a at h₁ ⊢
    generalize Clight.find_label (ident l) (statement s₁) k' = a' at h₁ ⊢
    cases h₁ with
    | some r => exact .some r
    | none => exact h₂
  | .loop s₁ s₂, k, k', h => by
    have h₁ := find_label_statement l s₁ (Cont.loopBody (b := s₁) (i := s₂) h)
    have h₂ := find_label_statement l s₂ (Cont.loopIncrement (b := s₁) (i := s₂) h)
    simp only [findLabel, Translate.statement, Clight.find_label]
    generalize findLabel l s₁ (.loopBody s₁ s₂ k) = a at h₁ ⊢
    generalize Clight.find_label (ident l) (statement s₁)
      (.Kloop1 (statement s₁) (statement s₂) k') = a' at h₁ ⊢
    cases h₁ with
    | some r => exact .some r
    | none => exact h₂
  | .switch _ ls, _, _, h => by
    simp only [findLabel, Translate.statement, Clight.find_label]
    exact find_label_ls_labeled l ls (Cont.switch h)
  | .label c s, k, k', h => by
    have h₁ := find_label_statement l s h
    simp only [findLabel, Translate.statement, Clight.find_label]
    by_cases e : c = l
    · subst e
      rw [ite_eq_left rfl]
      cases CompCert4Lean.Common.AST.ident_eq (ident c) (ident c) with
      | left => exact .some ⟨rfl, h⟩
      | right q => exact absurd rfl q
    · rw [ite_eq_right e]
      cases CompCert4Lean.Common.AST.ident_eq (ident l) (ident c) with
      | left q => exact absurd (Values.ident_injective q).symm e
      | right => exact h₁

/-- **`find_label_ls` agrees with our `findLabelInLabeled`**, for every label, labeled statements
and related continuations, as `find_label_statement`. For every program and runtime. -/
theorem find_label_ls_labeled (l : Clight.Ident) : ∀ (ls : Clight.LabeledStatements)
    {k : Continuation (clightModel program runtime)} {k' : Clight.cont}, Cont k k' →
    Option.Rel (fun a b => b.1 = statement a.1 ∧ Cont a.2 b.2) (findLabelInLabeled l ls k)
      (Clight.find_label_ls (ident l) (labeled ls) k')
  | .nil, _, _, _ => .none
  | .cons _ s ls, k, k', h => by
    have h₁ := find_label_statement l s (Cont.sequence (s := sequenceOfLabeledStatements ls) h)
    have h₂ := find_label_ls_labeled l ls h
    simp only [findLabelInLabeled, Translate.labeled, Clight.find_label_ls,
      seq_of_labeled_statement_labeled]
    generalize findLabel l s (.sequence (sequenceOfLabeledStatements ls) k) = a at h₁ ⊢
    generalize Clight.find_label (ident l) (statement s)
      (.Kseq (statement (sequenceOfLabeledStatements ls)) k') = a' at h₁ ⊢
    cases h₁ with
    | some r => exact .some r
    | none => exact h₂

end

/-! ## Steps -/

open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate)
open CompCert4Lean.Foundation.Numbers.Rocq.Coq.ZArith.BinInt (Z.of_nat)

variable [BinaryNormalizeCertificate (Z.of_nat 53) (Z.of_nat 1024)]
  [BinaryNormalizeCertificate (Z.of_nat 24) (Z.of_nat 128)]

/-- **Lockstep simulation of the statements**, for every checked program, runtime, function-entry
relation `entry`, CompCert4Lean global environment `ge` and external-call model `xi`: if our state
`s` matches `s'` and is `Plain`, then every step of ours from `s` to `s₂` has the empty trace, and
CompCert4Lean's `Clight.step1` steps from `s'` with the empty trace to a state that matches `s₂`. -/
theorem step (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
    {ge : Clight.genv} {entry : ClightSemantics.FunctionEntry (clightModel program runtime)}
    {s s₂ : State (clightModel program runtime)} {t : runtime.Trace} {s' : Clight.state}
    (hm : Match program ge s s') (hp : Plain s)
    (hs : ClightSemantics.Step (clightModel program runtime) entry s t s₂) :
    t = runtime.emptyTrace ∧ ∃ s₂', Clight.step1 xi ge s' CompCert4Lean.Common.Events.E0 s₂' ∧
      Match program ge s₂ s₂' := by
  cases hs with
  | assign | call | builtin | returnNone | returnSome | internalFunction | externalFunction =>
    exact (hp : False).elim
  | skipCall hcall => exact (hp hcall).elim
  | setTemp heval =>
    cases hm with
    | executing h hk =>
      exact ⟨rfl, _, Clight.step.step_set _ _ _ _ _ _ _ _ (Expr.eval_expr_val h heval),
        .executing { h with temps := temps_set h.temps (some _) _ } hk⟩
  | sequence =>
    cases hm with
    | executing h hk => exact ⟨rfl, _, Clight.step.step_seq _ _ _ _ _ _ _, .executing h (.sequence hk)⟩
  | skipSequence =>
    cases hm with
    | executing h hk =>
      cases hk with
      | sequence hk => exact ⟨rfl, _, Clight.step.step_skip_seq _ _ _ _ _ _, .executing h hk⟩
  | continueSequence =>
    cases hm with
    | executing h hk =>
      cases hk with
      | sequence hk => exact ⟨rfl, _, Clight.step.step_continue_seq _ _ _ _ _ _, .executing h hk⟩
  | breakSequence =>
    cases hm with
    | executing h hk =>
      cases hk with
      | sequence hk => exact ⟨rfl, _, Clight.step.step_break_seq _ _ _ _ _ _, .executing h hk⟩
  | ifThenElse heval hbool =>
    cases hm with
    | executing h hk =>
      have hb := (Cast.bool_val_val (CertiLean.Memory.valid h.memory _).weak _ _).trans hbool
      rw [← Expr.typeof_expr] at hb
      refine ⟨rfl, _, Clight.step.step_ifthenelse _ _ _ _ _ _ _ _ _ _
        (Expr.eval_expr_val h heval) hb, ?_⟩
      rw [← apply_ite Translate.statement]
      exact .executing h hk
  | loop =>
    cases hm with
    | executing h hk =>
      exact ⟨rfl, _, Clight.step.step_loop _ _ _ _ _ _ _, .executing h (.loopBody hk)⟩
  | skipLoopBody =>
    cases hm with
    | executing h hk =>
      cases hk with
      | loopBody hk => exact ⟨rfl, _, Clight.step.step_skip_or_continue_loop1 _ _ _ _ _ _ _ _
          (.inl rfl), .executing h (.loopIncrement hk)⟩
  | continueLoopBody =>
    cases hm with
    | executing h hk =>
      cases hk with
      | loopBody hk => exact ⟨rfl, _, Clight.step.step_skip_or_continue_loop1 _ _ _ _ _ _ _ _
          (.inr rfl), .executing h (.loopIncrement hk)⟩
  | breakLoopBody =>
    cases hm with
    | executing h hk =>
      cases hk with
      | loopBody hk => exact ⟨rfl, _, Clight.step.step_break_loop1 _ _ _ _ _ _ _, .executing h hk⟩
  | skipLoopIncrement =>
    cases hm with
    | executing h hk =>
      cases hk with
      | loopIncrement hk =>
        exact ⟨rfl, _, Clight.step.step_skip_loop2 _ _ _ _ _ _ _, .executing h hk⟩
  | breakLoopIncrement =>
    cases hm with
    | executing h hk =>
      cases hk with
      | loopIncrement hk =>
        exact ⟨rfl, _, Clight.step.step_break_loop2 _ _ _ _ _ _ _, .executing h hk⟩
  | switch heval harg =>
    cases hm with
    | executing h hk =>
      have ha := (congrArg (Cop.sem_switch_arg _) (Expr.typeof_expr _)).trans
        ((sem_switch_arg_val _ _).trans (congrArg (Option.map zOfInt) harg))
      refine ⟨rfl, _, Clight.step.step_switch _ _ _ _ _ _ _ _ _
        (Expr.eval_expr_val h heval) ha, ?_⟩
      rw [select_switch_labeled, seq_of_labeled_statement_labeled]
      exact .executing h (.switch hk)
  | skipSwitch =>
    cases hm with
    | executing h hk =>
      cases hk with
      | switch hk => exact ⟨rfl, _, Clight.step.step_skip_break_switch _ _ _ _ _ _ (.inl rfl),
          .executing h hk⟩
  | breakSwitch =>
    cases hm with
    | executing h hk =>
      cases hk with
      | switch hk => exact ⟨rfl, _, Clight.step.step_skip_break_switch _ _ _ _ _ _ (.inr rfl),
          .executing h hk⟩
  | continueSwitch =>
    cases hm with
    | executing h hk =>
      cases hk with
      | switch hk => exact ⟨rfl, _, Clight.step.step_continue_switch _ _ _ _ _, .executing h hk⟩
  | label =>
    cases hm with
    | executing h hk => exact ⟨rfl, _, Clight.step.step_label _ _ _ _ _ _ _, .executing h hk⟩
  | @goto l _ _ f _ _ _ _ hfind =>
    cases hm with
    | @executing _ _ _ _ _ _ k' _ _ _ h hk =>
      have hr := find_label_statement l f.body hk.call_cont
      rw [hfind] at hr
      generalize hq : Clight.find_label (ident l) (statement f.body) (Clight.call_cont k') = r at hr
      cases hr with
      | @some _ b hab =>
        obtain ⟨b₁, b₂⟩ := b
        obtain ⟨e₁, hk₂⟩ := hab
        dsimp only at e₁
        subst e₁
        exact ⟨rfl, _, Clight.step.step_goto _ _ _ _ _ _ _ _ hq, .executing h hk₂⟩
  | returnState =>
    cases hm with
    | returning hc hsym hmem hk =>
      cases hk with
      | call hl ht hk =>
        exact ⟨rfl, _, Clight.step.step_returnstate _ _ _ _ _ _ _,
          .executing ⟨hc, hl, temps_set ht _ _, hsym, hmem⟩ hk⟩

/-! ## Checks -/

open CompCert4Lean.Common.Globalenvs CompCert4Lean.Common.Memory

/-- `step` at one concrete state: at the program `Expr.blank`, the empty
global environment, no local variables or temporaries and the empty memories, our step from
`skip; skip` to `skip` (with the second `skip` next in the continuation) is matched by one step of
`Clight.step1` to a matching state. -/
example (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
    (entry : ClightSemantics.FunctionEntry (clightModel Expr.blank runtime)) (f : Clight.Function) :
    ∃ s₂', Clight.step1 xi ⟨Genv.empty_genv _ _ [], PTree.empty _⟩
        (.State (Translate.function f) (statement (.sequence .skip .skip)) .Kstop (PTree.empty _)
          (PTree.empty _) Mem.empty) CompCert4Lean.Common.Events.E0 s₂' ∧
      Match (runtime := runtime) Expr.blank ⟨Genv.empty_genv _ _ [], PTree.empty _⟩
        (.executing f .skip (.sequence .skip .stop) Expr.noLocals (fun _ => none)
          Concrete.Memory.empty) s₂' :=
  (step (ge := ⟨Genv.empty_genv _ _ [], PTree.empty _⟩) (entry := entry) xi
    (.executing ⟨Composites.Agree.empty, fun _ => rfl, fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), CertiLean.Memory.empty⟩ .stop) (by exact trivial) .sequence).2

end CertiLean.Step

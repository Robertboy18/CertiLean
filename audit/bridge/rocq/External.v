(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** External calls (README.md, S6): the step from a [Callstate] of an
    [External] function and the step of [Sbuiltin], in both directions,
    under an explicit specification of each external function.

    - [external_call_lean] and [external_call_compcert]: the hypotheses on
      one Lean external function [ef], a runtime [r] and a relation [tr]
      between the traces of [r] and CompCert's traces.  From CompCert to
      Lean: every [external_call] of [ef_of_lean ef] at a memory related
      by [mem_match] has a call of [r]'s [externalCall] at the image
      arguments and result, with a related result memory and a trace
      related by [tr].  From Lean to CompCert: the converse, every call of
      [r]'s [externalCall] at the image of CompCert arguments has an
      [external_call] whose result has the Lean result as its image.
    - [step_external_function_match] and [step_external_function_lean]:
      from a [Callstate] of [External (ef_of_lean ef) ..] related to the
      Lean [calling] state, each CompCert step has a Lean [Step] and each
      Lean [Step] a CompCert step, to related states, with traces related
      by [tr].
    - [step_builtin_match] and [step_builtin_lean]: the same at
      [Sbuiltin], with the arguments in [args_fragment], under
      [symbols_match], [fields_match] and [sizes_agree].
    - [step_builtin_match_of_program], [step_builtin_lean_of_program]:
      both at [Clight.globalenv cp], with [symbols_match], [fields_match]
      and [sizes_agree] discharged (Access.v, Layout.v).
    - [undef_runtime], [external_call_debug]: an instance of both
      hypotheses, at every [EF_debug] and a runtime whose calls return
      the undefined value and keep the memory.
    - [nat_compare_sem]: the specification of the slow paths
      [lean_nat_big_eq], [lean_nat_big_lt] and [lean_nat_big_le] of
      lean.h, as the image under [mem_match], [val_to_lean] and
      [list_to_lean] of the Lean rule [Contract.NatComparison.Rule] of
      LeanCodegen/Runtime/Contract.lean: no trace, the memory kept, and
      the result the image of the rule's result at a Lean memory related
      to the CompCert one.  [nat_compare_sound] and
      [nat_compare_admits] say that CompCert's [external_functions_sem]
      at the symbol of the comparison is contained in it and contains it;
      [nat_compare_model_spec] is an instance of both.
    - [runtime_admits_rule] and [runtime_rule_only]: a runtime whose
      calls of one external function include the rule, and one whose
      calls of it are calls of the rule with the empty trace;
      [rule_runtime_spec] is an instance of both.
    - [external_call_lean_nat_compare],
      [external_call_compcert_nat_compare]: under these hypotheses,
      [external_call_lean] and [external_call_compcert] hold at the
      external function of the comparison's symbol, for every ghost
      [MpzGhost] and every signature; [step_nat_compare_match] and
      [step_nat_compare_lean] are the steps from its [Callstate].
      [mem_match_unique] (a CompCert memory has at most one related Lean
      memory) gives the Lean memory of the first.
    - [contract_sem R], [contract_sound], [runtime_admits]: the same
      hypotheses at any Lean rule [R] of one external function whose calls
      have the empty trace (its contract); [contract_model_sound] is an
      instance of the first.  [external_call_lean_contract] gives
      [external_call_lean] from them, [step1_matched_external] and
      [step1_lean_matched_external] the step correspondences of
      [star_step1_match_of_calls] and [star_step1_lean_of_calls] at the
      [Callstate] of any external function from [external_call_lean] and
      [external_call_compcert], and [step1_matched_contract] the first at
      a contracted one.  The Nat comparisons are an instance:
      [nat_compare_sound_contract], and [external_call_lean_nat_compare],
      [step1_matched_nat_compare] and [step1_lean_matched_nat_compare]
      are corollaries.
    - [no_runtime] (the one empty runtime of the bridge, whose external
      calls never step) and [step1_lean_matched_no_runtime]:
      [step1_lean_matched] at the [Callstate] of every external function
      at [no_runtime], with no hypothesis (a Lean step there would be a
      call of the runtime).
    - [box_exists] takes the witness of a Lean existential in [SProp] by
      Lean's [Classical.indefiniteDescription] (the imported
      [Classical.choice]); [builtin_inv] uses it for the argument values
      and the result of a Lean [Step] at [builtin], which its target state
      does not determine when there is no result temporary. *)
From Stdlib Require Import ZArith List Lia FunctionalExtensionality.
From Stdlib Require StrictProp.
From compcert Require Import Coqlib Maps Integers Values AST Memory Ctypes Cop Clight
  Globalenvs Errors Events.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Program Bridge.Value Bridge.Cop
  Bridge.Memory Bridge.Scalar Bridge.EvalExpr Bridge.Access Bridge.Statement Bridge.Call Bridge.Layout.

Module L := Bridge.ImportStep.

Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LMemory p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Memory (CM p r)).
Local Abbreviation LValue p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Value (CM p r)).
Local Abbreviation LState p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State (CM p r)).
Local Abbreviation LExec p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing (CM p r)).
Local Abbreviation LCalling p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_calling (CM p r)).
Local Abbreviation LReturning p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_returning (CM p r)).
Local Abbreviation LStep p r fe := (L.LeanCodegen_CompCert_V318_ClightSemantics_Step (CM p r) fe).
Local Abbreviation LRuntime := L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface.
Local Abbreviation LTrace r := (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_Trace r).
Local Abbreviation LExternalCall r := (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall r).
Local Abbreviation LExternalFunction := L.LeanCodegen_CompCert_V318_Clight_ExternalFunction.
Local Abbreviation LMem := L.LeanCodegen_CompCert_V318_Concrete_Memory_State.
Local Abbreviation LExternal ef tys ty cc := (L.LeanCodegen_CompCert_V318_Clight_Fundef_external ef tys ty cc).
Local Abbreviation LBuiltin res ef tys al := (L.LeanCodegen_CompCert_V318_Clight_Statement_builtin res ef tys al).

(** * The specification of an external function *)

(** From CompCert to Lean at the external function [ef]: every
    [external_call] of its translation from a memory related to [s] has a
    call of the runtime's [externalCall] at the image arguments and
    result, to a memory related to the CompCert one, with a trace related
    by [tr]. *)
Definition external_call_lean (r : LRuntime) (ge : genv) (tr : LTrace r -> trace -> Prop)
    (ef : LExternalFunction) : Prop :=
  forall vargs m t vres m' (s : LMem), mem_match s m ->
    external_call (ef_of_lean ef) ge vargs m t vres m' ->
    exists E s', Box (LExternalCall r ef (list_to_lean val_to_lean vargs) s E (val_to_lean vres) s') /\
      tr E t /\ mem_match s' m'.

(** From Lean to CompCert at the external function [ef]: every call of
    the runtime's [externalCall] at the image of CompCert arguments, from a
    memory related to [m], has an [external_call] of its translation whose
    result has the Lean result as image, to a memory related to the Lean
    one, with a trace related by [tr]. *)
Definition external_call_compcert (r : LRuntime) (ge : genv) (tr : LTrace r -> trace -> Prop)
    (ef : LExternalFunction) : Prop :=
  forall vargs (s : LMem) m E v s', mem_match s m ->
    Box (LExternalCall r ef (list_to_lean val_to_lean vargs) s E v s') ->
    exists t vres m', external_call (ef_of_lean ef) ge vargs m t vres m' /\ v = val_to_lean vres /\
      tr E t /\ mem_match s' m'.

(** * Two facts on [SProp] *)

(** A conjunction in [SProp]. *)
Inductive SAnd (A B : SProp) : SProp := sand : A -> B -> SAnd A B.

(** Both parts of a boxed [SAnd]. *)
Lemma box_sand (A B : SProp) : Box (SAnd A B) -> Box A /\ Box B.
Proof. intros [H]. split; constructor; destruct H; assumption. Qed.

(** The witness of a boxed Lean existential, by Lean's
    [Classical.indefiniteDescription]. *)
Lemma box_exists (A : Type) (P : A -> SProp) : Box (L.Exists A P) -> exists x, Box (P x).
Proof.
  intros [H]. pose proof (L.Classical_indefiniteDescription A P H) as D.
  exists (L.val0 _ _ D). exact (box _ (L.property _ _ D)).
Qed.

(** * The step from a [Callstate] of an external function *)

(** From CompCert to Lean: from a [Callstate] related to the Lean
    [calling] state of [external ef tys ty cc], under
    [external_call_lean r ge tr ef], every CompCert step (at every
    function-entry relation) has a Lean [Step] (at every function entry)
    to a related state, with a trace related to the CompCert one by
    [tr]. *)
Theorem step_external_function_match p r fe (ge : genv) fe' tr ef tys ty cc args kl (s : LMemory p r) S t S'' :
  external_call_lean r ge tr ef ->
  state_match p r (LCalling p r (LExternal ef tys ty cc) args kl s) S -> step ge fe' S t S'' ->
  exists E L', Box (LStep p r fe (LCalling p r (LExternal ef tys ty cc) args kl s) E L') /\ tr E t /\
    state_match p r L' S''.
Proof.
  intros X M H.
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Ea & Kc & Mm). subst fd' args. cbn [fundef_of_lean] in H.
  inversion H; subst.
  match goal with Hx : external_call _ _ _ _ _ _ _ |- _ =>
    destruct (X _ _ _ _ _ s Mm Hx) as (E & s' & [Xl] & Tr & Mm') end.
  exists E, (LReturning p r (val_to_lean vres) kl s'). split; [|split; [exact Tr|]].
  - apply box. exact (L.LeanCodegen_CompCert_V318_ClightSemantics_Step_externalFunction (CM p r) fe ef
      (list_to_lean val_to_lean args') s E (val_to_lean vres) s' tys ty cc kl Xl).
  - exact (conj eq_refl (conj Kc Mm')).
Qed.

(** The Lean [Step] from the [calling] state of an external function goes
    to a [returning] state with the same continuation, by a call of the
    model's [externalCall] with the step's trace. *)
Lemma external_function_inv p r fe : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_calling _ (LExternal ef tys ty cc) args k s =>
      match L' with
      | L.LeanCodegen_CompCert_V318_ClightSemantics_State_returning _ v k' s' =>
          SAnd (Lean.eq k' k) (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_externalCall (CM p r) ef args s E v s')
      | _ => L.False
      end
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  apply sand; [apply L.eq_to_leq; reflexivity | exact hexternal].
Qed.

(** From Lean to CompCert: from a [Callstate] related to the Lean
    [calling] state of [external ef tys ty cc], under
    [external_call_compcert r ge tr ef], every Lean [Step] has a CompCert
    step (at every function-entry relation) to a related state, with a
    trace related to the Lean one by [tr]. *)
Theorem step_external_function_lean p r fe (ge : genv) fec tr ef tys ty cc args kl (s : LMemory p r) S E L' :
  external_call_compcert r ge tr ef ->
  state_match p r (LCalling p r (LExternal ef tys ty cc) args kl s) S ->
  Box (LStep p r fe (LCalling p r (LExternal ef tys ty cc) args kl s) E L') ->
  exists t S', step ge fec S t S' /\ tr E t /\ state_match p r L' S'.
Proof.
  intros X M [H].
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Ea & Kc & Mm). subst fd' args.
  pose proof (external_function_inv p r fe _ E L' H) as I. cbn beta iota in I.
  destruct L' as [fl' sl' kl' lc tp s' | fd2 args2 kl' s' | v kl' s']; try (destruct I; fail).
  destruct (box_sand _ _ (box _ I)) as [[Ek] Xl]. apply L.leq_to_eq in Ek. subst kl'.
  destruct (X args' s m E v s' Mm Xl) as (t & vres & m' & Hx & -> & Tr & Mm').
  exists t, (Returnstate vres k m'). split; [|split; [exact Tr|]].
  - cbn [fundef_of_lean]. apply step_external_function. exact Hx.
  - exact (conj eq_refl (conj Kc Mm')).
Qed.

(** * [Sbuiltin] *)

(** From CompCert to Lean at [Sbuiltin]: from a [State] related to the
    Lean state at [builtin res ef tys al], with the arguments in
    [args_fragment] at the translated types, under [symbols_match],
    [fields_match], [sizes_agree] and [external_call_lean r ge tr ef], every CompCert
    step has a Lean [Step] to a related state, with a trace related to
    the CompCert one by [tr]. *)
Theorem step_builtin_match p r fe (ge : genv) fe' tr fl res ef tys al kl locals temps (s : LMemory p r) S t S'' :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> external_call_lean r ge tr ef ->
  args_fragment (list_of_lean expr_of_lean al) (typelist_of_lean tys) ->
  state_match p r (LExec p r fl (LBuiltin res ef tys al) kl locals temps s) S -> step ge fe' S t S'' ->
  exists E L', Box (LStep p r fe (LExec p r fl (LBuiltin res ef tys al) kl locals temps s) E L') /\ tr E t /\
    state_match p r L' S''.
Proof.
  intros Sy Fm Sg X Fl M H.
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Es & Kc & Lc & T & Mm). cbn [stmt_of_lean] in Es. subst f st.
  inversion H; subst; try (match goal with D : _ \/ _ |- _ => destruct D; discriminate end).
  match goal with Hl : eval_exprlist _ _ _ _ _ _ _ |- _ =>
    destruct (eval_exprlist_of_lean p r ge e le m locals temps s T Lc Sy Fm Sg Mm al _ _ Fl Hl) as [Dl] end.
  rewrite typelist_to_of in Dl.
  match goal with Hx : external_call _ _ _ _ _ _ _ |- _ =>
    destruct (X _ _ _ _ _ s Mm Hx) as (E & s' & [Xl] & Tr & Mm') end.
  exists E, (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_skip kl locals
    (L.LeanCodegen_CompCert_V318_ClightSemantics_setOptionalTemp (CM p r) res (val_to_lean vres) temps) s').
  split; [|split; [exact Tr|]].
  - apply box. exact (L.LeanCodegen_CompCert_V318_ClightSemantics_Step_builtin (CM p r) fe locals temps s al tys
      (list_to_lean val_to_lean vargs) ef E (val_to_lean vres) s' fl res kl Dl Xl).
  - refine (conj eq_refl (conj eq_refl (conj Kc (conj Lc (conj _ Mm'))))).
    destruct res as [|x]; [exact T | exact (temps_match_set p r temps le x vres T)].
Qed.

(** The Lean [Step] from [builtin res ef tys al]: some argument values of
    Lean's [EvalExprList], some result value and some memory, with a call
    of the model's [externalCall] at them and the step's trace, and the
    target is [skip] with the result set by [setOptionalTemp]. *)
Lemma builtin_inv p r fe : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ f (LBuiltin res ef tys al) k locals temps s =>
      L.Exists (L.List_inst1 (LValue p r)) (fun vs => L.Exists (LValue p r) (fun v => L.Exists (LMemory p r) (fun s' =>
        SAnd (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExprList (CM p r) locals temps s al tys vs)
          (SAnd (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_externalCall (CM p r) ef vs s E v s')
            (Lean.eq L' (LExec p r f L.LeanCodegen_CompCert_V318_Clight_Statement_skip k locals
               (L.LeanCodegen_CompCert_V318_ClightSemantics_setOptionalTemp (CM p r) res v temps) s'))))))
  | _ => L.True
  end.
Proof.
  intros L E L' H. destruct H; cbn beta iota; try exact L.True_intro.
  apply (L.Exists_intro _ _ argumentValues), (L.Exists_intro _ _ resultValue), (L.Exists_intro _ _ memory').
  apply sand; [exact harguments | apply sand; [exact hexternal | apply L.eq_to_leq; reflexivity]].
Qed.

(** From Lean to CompCert at [Sbuiltin]: from a [State] related to the
    Lean state at [builtin res ef tys al], with the arguments in
    [args_fragment] at the translated types, under [symbols_match],
    [fields_match], [sizes_agree] and [external_call_compcert r ge tr ef], every Lean
    [Step] has a CompCert step by [step_builtin] to a related state, with
    a trace related to the Lean one by [tr]. *)
Theorem step_builtin_lean p r fe (ge : genv) fec tr fl res ef tys al kl locals temps (s : LMemory p r) S E L' :
  symbols_match p r ge -> fields_match p r ge -> sizes_agree p ge -> external_call_compcert r ge tr ef ->
  args_fragment (list_of_lean expr_of_lean al) (typelist_of_lean tys) ->
  state_match p r (LExec p r fl (LBuiltin res ef tys al) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (LBuiltin res ef tys al) kl locals temps s) E L') ->
  exists t S', step ge fec S t S' /\ tr E t /\ state_match p r L' S'.
Proof.
  intros Sy Fm Sg X Fl M [H].
  destruct S as [f st k e le m | fd' args' k m | v' k m]; cbn [state_match] in M; try contradiction.
  destruct M as (Ef & Es & Kc & Lc & T & Mm). cbn [stmt_of_lean] in Es. subst f st.
  pose proof (builtin_inv p r fe _ E L' H) as I. cbn beta iota in I.
  destruct (box_exists _ _ (box _ I)) as (vs & I1). clear I.
  destruct (box_exists _ _ I1) as (v & I2). clear I1.
  destruct (box_exists _ _ I2) as (s' & I3). clear I2.
  destruct (box_sand _ _ I3) as [[Dl] I4]. clear I3.
  destruct (box_sand _ _ I4) as [Xl [Eq]]. clear I4.
  apply L.leq_to_eq in Eq. subst L'.
  pose proof (L.leq_to_eq _ _ (eval_exprlist_lean_leq p r ge e le m locals temps s T Lc Sy Fm Sg Mm _ _ _ Dl Fl)) as R.
  destruct (option_to_lean_some _ _ _ R) as (ws & Ws & <-).
  destruct (X ws s m E v s' Mm Xl) as (t & vres & m' & Hx & -> & Tr & Mm').
  exists t, (State (function_of_lean fl) Sskip k e (set_opttemp (option_of_lean positive_of_lean res) vres le) m').
  split; [|split; [exact Tr|]].
  - eapply step_builtin; [apply eval_values_sound; exact Ws | exact Hx].
  - refine (conj eq_refl (conj eq_refl (conj Kc (conj Lc (conj _ Mm'))))).
    destruct res as [|x]; [exact T | exact (temps_match_set p r temps le x vres T)].
Qed.

(** [step_builtin_match] at [Clight.globalenv cp], for every checked
    program [p] whose input translates to [cp]: [symbols_match], [fields_match]
    and [sizes_agree] hold there. *)
Corollary step_builtin_match_of_program p r cp fe fe' tr fl res ef tys al kl locals temps (s : LMemory p r) S t S'' :
  program_of_lean (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p) = OK cp ->
  external_call_lean r (Clight.globalenv cp) tr ef ->
  args_fragment (list_of_lean expr_of_lean al) (typelist_of_lean tys) ->
  state_match p r (LExec p r fl (LBuiltin res ef tys al) kl locals temps s) S -> step (Clight.globalenv cp) fe' S t S'' ->
  exists E L', Box (LStep p r fe (LExec p r fl (LBuiltin res ef tys al) kl locals temps s) E L') /\ tr E t /\
    state_match p r L' S''.
Proof.
  intros P. apply step_builtin_match; [exact (symbols_match_of_program p r cp P) |
    exact (fields_match_of_program p r cp P) | exact (sizes_agree_of_program p cp P)].
Qed.

(** [step_builtin_lean] at [Clight.globalenv cp]. *)
Corollary step_builtin_lean_of_program p r cp fe fec tr fl res ef tys al kl locals temps (s : LMemory p r) S E L' :
  program_of_lean (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p) = OK cp ->
  external_call_compcert r (Clight.globalenv cp) tr ef ->
  args_fragment (list_of_lean expr_of_lean al) (typelist_of_lean tys) ->
  state_match p r (LExec p r fl (LBuiltin res ef tys al) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (LBuiltin res ef tys al) kl locals temps s) E L') ->
  exists t S', step (Clight.globalenv cp) fec S t S' /\ tr E t /\ state_match p r L' S'.
Proof.
  intros P. apply step_builtin_lean; [exact (symbols_match_of_program p r cp P) |
    exact (fields_match_of_program p r cp P) | exact (sizes_agree_of_program p cp P)].
Qed.

(** * An instance of the specification *)

(** A runtime whose every external call returns the undefined value,
    keeps the memory and has the trace [tt]. *)
Definition undef_runtime : LRuntime :=
  L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_mk unit tt
    (fun _ _ s _ v s' => SAnd (Lean.eq v (val_to_lean Vundef)) (Lean.eq s' s)).

(** Both hypotheses hold at [undef_runtime], at every debug annotation
    ([EF_debug]), every global environment, with the trace relation that
    relates [tt] to [E0]. *)
Example external_call_debug (ge : genv) k t args :
  external_call_lean undef_runtime ge (fun _ t' => t' = E0)
    (L.LeanCodegen_CompCert_V318_Clight_ExternalFunction_debug k t args) /\
  external_call_compcert undef_runtime ge (fun _ t' => t' = E0)
    (L.LeanCodegen_CompCert_V318_Clight_ExternalFunction_debug k t args).
Proof.
  split.
  - intros vargs m t' vres m' s Mm Hx. cbn [ef_of_lean external_call] in Hx. inversion Hx; subst.
    exists tt, s. split; [|split; [reflexivity | exact Mm]].
    apply box. apply sand; apply L.eq_to_leq; reflexivity.
  - intros vargs s m E v s' Mm H.
    destruct (box_sand _ _ H) as [[Ev] [Es]]. apply L.leq_to_eq in Ev, Es. subst v s'.
    exists E0, Vundef, m. split; [|split; [reflexivity | split; [reflexivity | exact Mm]]].
    cbn [ef_of_lean external_call]. constructor.
Qed.

(** * The slow paths of the [Nat] comparisons of lean.h *)

(** The Lean side is the contract layer of LeanCodegen/Runtime/Contract.lean,
    which the step import contains: [Contract.NatComparison.Rule c g] states
    the calls that the slow path [Contract.NatComparison.symbol c]
    ([lean_nat_big_eq], [lean_nat_big_lt] or [lean_nat_big_le],
    lean.h:1625-1627) admits under the ghost reading [g] of the MPZ objects:
    two arguments, not both tagged words, that represent natural numbers
    under [g], the C [bool] of the comparison as result, and the memory
    unchanged. *)

Local Abbreviation LNatComparison := L.LeanCodegen_CompCert_V318_Concrete_Runtime_Contract_NatComparison.
Local Abbreviation LGhost := L.LeanCodegen_CompCert_V318_Concrete_Runtime_MpzGhost.
Local Abbreviation LRule c g := (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Contract_NatComparison_Rule c g).
Local Abbreviation LSymbol c := (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Contract_NatComparison_symbol c).
Local Abbreviation LEmptyTrace r := (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_emptyTrace r).
Local Abbreviation LExternalOf n sg := (L.LeanCodegen_CompCert_V318_Clight_ExternalFunction_external n sg).
Local Abbreviation LMemValue := L.LeanCodegen_CompCert_V318_Concrete_Memory_MemValue.
Local Abbreviation LPermission := L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission.
Local Abbreviation LSignature := L.LeanCodegen_CompCert_V318_Clight_Signature.

(** ** [mem_match] is a function from CompCert memories to Lean ones *)

Lemma byte_of_uint8_injective (a b : L.UInt8) : byte_of_uint8 a = byte_of_uint8 b -> a = b.
Proof.
  destruct a as [[[v1 h1]]], b as [[[v2 h2]]]. unfold byte_of_uint8.
  cbn [Lean.val L.toFin L.toBitVec1]. intros e. apply (f_equal Byte.unsigned) in e.
  pose proof (bitvec_lt_inv _ _ h1) as k1. pose proof (bitvec_lt_inv _ _ h2) as k2.
  change (Lean.N_of_Nat _) with 8%N in k1 at 2. change (Lean.N_of_Nat _) with 8%N in k2 at 2.
  change (2 ^ 8)%N with 256%N in k1, k2.
  rewrite !Byte.unsigned_repr in e by (change Byte.max_unsigned with 255%Z; lia).
  apply N2Z.inj in e.
  f_equal. f_equal. apply fin_ext.
  rewrite <- (Nat_of_N_of_Nat v1), <- (Nat_of_N_of_Nat v2), e. reflexivity.
Qed.

Lemma memval_of_lean_injective (a b : LMemValue) : memval_of_lean a = memval_of_lean b -> a = b.
Proof.
  destruct a, b; cbn [memval_of_lean]; intros e; try discriminate e.
  - reflexivity.
  - pose proof (f_equal (fun v => match v with Byte b => b | _ => Byte.zero end) e) as E.
    cbv beta iota in E. rewrite (byte_of_uint8_injective _ _ E). reflexivity.
  - pose proof (f_equal (fun v => match v with Fragment w _ _ => w | _ => Vundef end) e) as E1.
    pose proof (f_equal (fun v => match v with Fragment _ q _ => q | _ => Q32 end) e) as E2.
    pose proof (f_equal (fun v => match v with Fragment _ _ n => n | _ => O end) e) as E3.
    cbv beta iota in E1, E2, E3.
    rewrite (val_of_lean_injective _ _ E1), (quantity_of_lean_injective _ _ E2), (nat_of_Nat_injective _ _ E3).
    reflexivity.
Qed.

Lemma perm_of_lean_injective (a b : LPermission) : perm_of_lean a = perm_of_lean b -> a = b.
Proof. destruct a, b; cbn; intros h; first [reflexivity | discriminate h]. Qed.

(** A CompCert memory has at most one related Lean memory. *)
Lemma mem_match_unique (s s' : LMem) m : mem_match s m -> mem_match s' m -> s = s'.
Proof.
  destruct s as [co cu mx nb], s' as [co' cu' mx' nb'].
  intros (N & C & P & Q) (N' & C' & P' & Q'). cbn in N, C, P, Q, N', C', P', Q'.
  assert (co = co') as <-.
  { apply functional_extensionality; intros b; apply functional_extensionality; intros o.
    apply memval_of_lean_injective. rewrite C, C'. reflexivity. }
  assert (cu = cu') as <-.
  { apply functional_extensionality; intros b; apply functional_extensionality; intros o.
    apply (option_of_lean_injective _ perm_of_lean_injective). rewrite P, P'. reflexivity. }
  assert (mx = mx') as <-.
  { apply functional_extensionality; intros b; apply functional_extensionality; intros o.
    apply (option_of_lean_injective _ perm_of_lean_injective). rewrite Q, Q'. reflexivity. }
  rewrite (positive_of_lean_injective _ _ (eq_trans N (eq_sym N'))). reflexivity.
Qed.

(** ** The specification on the CompCert side *)

(** The CompCert reading of [Rule c g]: a call with the empty trace that
    keeps the memory, whose arguments and result are, at a Lean memory
    related to the CompCert one, a call that [Rule c g] admits.  By
    [mem_match_unique] that Lean memory is unique. *)
Definition nat_compare_sem (c : LNatComparison) (g : LGhost) : extcall_sem :=
  fun _ vargs m t vres m' => t = E0 /\ m' = m /\
    exists s, mem_match s m /\ Box (LRule c g (list_to_lean val_to_lean vargs) s (val_to_lean vres) s).

(** The semantics [sem] of the external functions has, at the name
    [Contract.NatComparison.symbol c] and the signature [sg], only calls of
    [nat_compare_sem c g]: what the C function does is within its contract.
    The step theorems take it at CompCert's [external_functions_sem]. *)
Definition nat_compare_sound (sem : String.string -> signature -> extcall_sem) c g sg : Prop :=
  forall ge vargs m t vres m', sem (string_of_lean (LSymbol c)) (signature_of_lean sg) ge vargs m t vres m' ->
    nat_compare_sem c g ge vargs m t vres m'.

(** The semantics [sem] admits, at the name [Contract.NatComparison.symbol c]
    and the signature [sg], every call of [nat_compare_sem c g]: the C
    function answers on its whole contract. *)
Definition nat_compare_admits (sem : String.string -> signature -> extcall_sem) c g sg : Prop :=
  forall ge vargs m vres, nat_compare_sem c g ge vargs m E0 vres m ->
    sem (string_of_lean (LSymbol c)) (signature_of_lean sg) ge vargs m E0 vres m.

(** A semantics of the external functions that is [nat_compare_sem c g] at
    the name [Contract.NatComparison.symbol c] and the signature [sg], and
    has no call elsewhere. *)
Definition nat_compare_model (c : LNatComparison) (g : LGhost) (sg : LSignature) :
    String.string -> signature -> extcall_sem :=
  fun name sg' => if String.string_dec name (string_of_lean (LSymbol c)) then
    if signature_eq sg' (signature_of_lean sg) then nat_compare_sem c g else fun _ _ _ _ _ _ => False
  else fun _ _ _ _ _ _ => False.

(** Both hypotheses hold at [nat_compare_model]. *)
Example nat_compare_model_spec c g sg :
  nat_compare_sound (nat_compare_model c g sg) c g sg /\ nat_compare_admits (nat_compare_model c g sg) c g sg.
Proof.
  unfold nat_compare_sound, nat_compare_admits, nat_compare_model.
  destruct (String.string_dec _ _) as [_|n]; [|contradiction n; reflexivity].
  destruct (signature_eq _ _) as [_|n]; [|contradiction n; reflexivity].
  split; intros; assumption.
Qed.

(** ** The specification on the Lean side *)

(** The runtime [r] admits, at the Lean external function [ef], every call
    of [Rule c g], with the empty trace.  At [ef] the external of the
    registry entry of [c], this is [ContractLayer.Includes.external]
    (LeanCodegen/Runtime/Contract.lean) at every runtime that includes the
    contracts, [ContractLayer.extend base g] among them. *)
Definition runtime_admits_rule (r : LRuntime) (ef : LExternalFunction) c g : Prop :=
  forall args (s : LMem) v s', Box (LRule c g args s v s') -> Box (LExternalCall r ef args s (LEmptyTrace r) v s').

(** The runtime [r] has, at the Lean external function [ef], only calls of
    [Rule c g], with the empty trace. *)
Definition runtime_rule_only (r : LRuntime) (ef : LExternalFunction) c g : Prop :=
  forall args (s : LMem) E v s', Box (LExternalCall r ef args s E v s') ->
    Box (LRule c g args s v s') /\ E = LEmptyTrace r.

(** A runtime whose calls are those of [Rule c g] at [ef], with the trace
    [tt]. *)
Definition rule_runtime (c : LNatComparison) (g : LGhost) (ef : LExternalFunction) : LRuntime :=
  L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_mk unit tt
    (fun ef' args s _ v s' => SAnd (Lean.eq ef' ef) (LRule c g args s v s')).

(** Both hypotheses hold at [rule_runtime]. *)
Example rule_runtime_spec c g ef :
  runtime_admits_rule (rule_runtime c g ef) ef c g /\ runtime_rule_only (rule_runtime c g ef) ef c g.
Proof.
  split.
  - intros args s v s' [R]. apply box. apply sand; [apply L.eq_to_leq; reflexivity | exact R].
  - intros args s [] v s' H. destruct (box_sand _ _ H) as [_ R]. exact (conj R eq_refl).
Qed.

(** The final memory of a call of [Rule c g] is its initial memory. *)
Lemma rule_memory c g args (s : LMem) v s' : Box (LRule c g args s v s') -> s' = s.
Proof.
  intros [R]. apply L.leq_to_eq. hnf in R.
  destruct R as [x [y [a [b [_ [_ [_ [_ [_ F]]]]]]]]]. exact F.
Qed.

(** ** A contracted external function

    The hypotheses of the slow paths at any Lean rule [R] of one external
    function on its arguments, memory, result and final memory, whose
    calls have the empty trace: [R] is the contract of the function. *)

Local Abbreviation LVal := L.LeanCodegen_CompCert_V318_Concrete_Value.

(** The CompCert reading of [R]: a call with the empty trace whose
    arguments, result and memories are, at Lean memories related to the
    CompCert ones, a call that [R] admits.  By [mem_match_unique] the
    Lean memories are unique. *)
Definition contract_sem (R : L.List_inst1 LVal -> LMem -> LVal -> LMem -> SProp) : extcall_sem :=
  fun _ vargs m t vres m' => t = E0 /\ exists s s', mem_match s m /\ mem_match s' m' /\
    Box (R (list_to_lean val_to_lean vargs) s (val_to_lean vres) s').

(** The semantics [sem] of the external functions has, at the name [name]
    and the signature [sg], only calls of [contract_sem R]. *)
Definition contract_sound (sem : String.string -> signature -> extcall_sem) name sg
    (R : L.List_inst1 LVal -> LMem -> LVal -> LMem -> SProp) : Prop :=
  forall ge vargs m t vres m', sem name sg ge vargs m t vres m' -> contract_sem R ge vargs m t vres m'.

(** The runtime [r] admits, at the Lean external function [ef], every call
    of [R], with the empty trace. *)
Definition runtime_admits (r : LRuntime) (ef : LExternalFunction)
    (R : L.List_inst1 LVal -> LMem -> LVal -> LMem -> SProp) : Prop :=
  forall args (s : LMem) v s', Box (R args s v s') -> Box (LExternalCall r ef args s (LEmptyTrace r) v s').

(** A semantics of the external functions that is [contract_sem R] at
    [name] and [sg], and has no call elsewhere. *)
Definition contract_model name sg (R : L.List_inst1 LVal -> LMem -> LVal -> LMem -> SProp) :
    String.string -> signature -> extcall_sem :=
  fun name' sg' => if String.string_dec name' name then
    if signature_eq sg' sg then contract_sem R else fun _ _ _ _ _ _ => False
  else fun _ _ _ _ _ _ => False.

(** [contract_sound] holds at [contract_model]. *)
Example contract_model_sound name sg R : contract_sound (contract_model name sg R) name sg R.
Proof.
  unfold contract_sound, contract_model.
  destruct (String.string_dec _ _) as [_|n]; [|contradiction n; reflexivity].
  destruct (signature_eq _ _) as [_|n]; [|contradiction n; reflexivity].
  intros; assumption.
Qed.

(** From CompCert to Lean at the external function [external n sg]:
    [external_call_lean] holds at every runtime that admits the calls of
    [R] there, when CompCert's semantics of the C function is within the
    contract and the trace relation relates the empty traces. *)
Theorem external_call_lean_contract r ge tr n sg R :
  contract_sound external_functions_sem (string_of_lean n) (signature_of_lean sg) R ->
  runtime_admits r (LExternalOf n sg) R -> tr (LEmptyTrace r) E0 ->
  external_call_lean r ge tr (LExternalOf n sg).
Proof.
  intros Hs Hr Tr vargs m t vres m' s Mm Hx. cbn [ef_of_lean external_call] in Hx.
  destruct (Hs _ _ _ _ _ _ Hx) as (-> & s0 & s' & Mm0 & Mm' & R0).
  rewrite (mem_match_unique _ _ _ Mm0 Mm) in R0.
  exists (LEmptyTrace r), s'. exact (conj (Hr _ _ _ _ R0) (conj Tr Mm')).
Qed.

(** [nat_compare_sound] is [contract_sound] at [Rule c g]. *)
Lemma nat_compare_sound_contract sem c g sg :
  nat_compare_sound sem c g sg -> contract_sound sem (string_of_lean (LSymbol c)) (signature_of_lean sg) (LRule c g).
Proof.
  intros Hs ge vargs m t vres m' H. destruct (Hs _ _ _ _ _ _ H) as (-> & -> & s & Mm & R).
  exact (conj eq_refl (ex_intro _ s (ex_intro _ s (conj Mm (conj Mm R))))).
Qed.

(** ** The instances of the specifications of an external function *)

(** From CompCert to Lean at the slow path [c.symbol], at the signature
    [sg]: [external_call_lean] holds at every runtime that admits the calls
    of [Rule c g] there, when CompCert's semantics of the C function is
    within the contract and the trace relation relates the empty traces. *)
Theorem external_call_lean_nat_compare r ge tr c g sg :
  nat_compare_sound external_functions_sem c g sg ->
  runtime_admits_rule r (LExternalOf (LSymbol c) sg) c g -> tr (LEmptyTrace r) E0 ->
  external_call_lean r ge tr (LExternalOf (LSymbol c) sg).
Proof.
  intros Hs. exact (external_call_lean_contract r ge tr (LSymbol c) sg (LRule c g) (nat_compare_sound_contract _ c g sg Hs)).
Qed.

(** From Lean to CompCert at the slow path [c.symbol], at the signature
    [sg]: [external_call_compcert] holds at every runtime whose calls there
    are those of [Rule c g], when CompCert's semantics of the C function
    admits the contract and the trace relation relates the empty traces. *)
Theorem external_call_compcert_nat_compare r ge tr c g sg :
  nat_compare_admits external_functions_sem c g sg ->
  runtime_rule_only r (LExternalOf (LSymbol c) sg) c g -> tr (LEmptyTrace r) E0 ->
  external_call_compcert r ge tr (LExternalOf (LSymbol c) sg).
Proof.
  intros Hc Hr Tr vargs s m E v s' Mm H.
  destruct (Hr _ _ _ _ _ H) as (R & ->).
  pose proof (rule_memory _ _ _ _ _ _ R) as ->.
  exists E0, (val_of_lean v), m. split; [|split; [symmetry; apply val_to_of | split; [exact Tr | exact Mm]]].
  cbn [ef_of_lean external_call]. apply Hc. split; [reflexivity|split; [reflexivity|]].
  exists s. rewrite val_to_of. exact (conj Mm R).
Qed.

(** The step from a [Callstate] of the slow path [c.symbol], from CompCert
    to Lean, under the hypotheses of [external_call_lean_nat_compare]. *)
Corollary step_nat_compare_match p r fe (ge : genv) fe' tr c g sg tys ty cc args kl (s : LMemory p r) S t S'' :
  nat_compare_sound external_functions_sem c g sg ->
  runtime_admits_rule r (LExternalOf (LSymbol c) sg) c g -> tr (LEmptyTrace r) E0 ->
  state_match p r (LCalling p r (LExternal (LExternalOf (LSymbol c) sg) tys ty cc) args kl s) S ->
  step ge fe' S t S'' ->
  exists E L', Box (LStep p r fe (LCalling p r (LExternal (LExternalOf (LSymbol c) sg) tys ty cc) args kl s) E L') /\
    tr E t /\ state_match p r L' S''.
Proof.
  intros Hs Hr Tr. exact (step_external_function_match p r fe ge fe' tr _ tys ty cc args kl s S t S''
    (external_call_lean_nat_compare r ge tr c g sg Hs Hr Tr)).
Qed.

(** The step from a [Callstate] of the slow path [c.symbol], from Lean to
    CompCert, under the hypotheses of [external_call_compcert_nat_compare]. *)
Corollary step_nat_compare_lean p r fe (ge : genv) fec tr c g sg tys ty cc args kl (s : LMemory p r) S E L' :
  nat_compare_admits external_functions_sem c g sg ->
  runtime_rule_only r (LExternalOf (LSymbol c) sg) c g -> tr (LEmptyTrace r) E0 ->
  state_match p r (LCalling p r (LExternal (LExternalOf (LSymbol c) sg) tys ty cc) args kl s) S ->
  Box (LStep p r fe (LCalling p r (LExternal (LExternalOf (LSymbol c) sg) tys ty cc) args kl s) E L') ->
  exists t S', step ge fec S t S' /\ tr E t /\ state_match p r L' S'.
Proof.
  intros Hc Hr Tr. exact (step_external_function_lean p r fe ge fec tr _ tys ty cc args kl s S E L'
    (external_call_compcert_nat_compare r ge tr c g sg Hc Hr Tr)).
Qed.

(** ** The slow paths inside [Steps]

    At the [Callstate] of the external function [c.symbol] at the signature
    [sg], with any argument types, result type and calling convention, the
    step correspondences [step1_matched] and [step1_lean_matched] of
    [star_step1_match_of_calls] and [star_step1_lean_of_calls] hold.  The
    call has the trace [E0] in CompCert and the model's [emptyTrace]
    ([Interface.emptyTrace r]) in Lean, so the runs of these theorems that
    call the slow paths keep the traces [E0] and [empty_traces p r n]. *)

Local Abbreviation LEmpty p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_emptyTrace (CM p r)).
Local Abbreviation LFE1 p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_FunctionEntry1 (CM p r) (L.LeanCodegen_CompCert_V318_Concrete_allocator p r)).

(** The trace of the model is the trace of the runtime: [emptyTrace] of
    [clightModel p r] is [Interface.emptyTrace r]. *)
Lemma empty_trace_model p r : LEmpty p r = LEmptyTrace r.
Proof. reflexivity. Qed.

(** From CompCert to Lean: [step1_matched] at the [Callstate] of the
    external function [ef], with any argument types, result type and
    calling convention, under [external_call_lean] with the empty traces. *)
Theorem step1_matched_external p r cp ef tys ty cc vargs k m :
  external_call_lean r (Clight.globalenv cp) (fun E t => E = LEmpty p r /\ t = E0) ef ->
  step1_matched p r cp (Callstate (External (ef_of_lean ef) tys ty cc) vargs k m).
Proof.
  intros X L t S'' M H.
  destruct L as [fl sl kl locals temps s | fdl args kl s | v kl s]; cbn [state_match] in M; try contradiction.
  pose proof (proj1 M) as Ef.
  destruct fdl as [fi | efl tysl tyl ccl]; cbn [fundef_of_lean] in Ef; [discriminate Ef|].
  injection Ef as Ee _ _ _.
  apply ef_of_lean_injective in Ee. subst efl.
  destruct (step_external_function_match p r (LFE1 p r) (Clight.globalenv cp) (function_entry1 (Clight.globalenv cp))
    (fun E t => E = LEmpty p r /\ t = E0) ef tysl tyl ccl args kl s
    (Callstate (External (ef_of_lean ef) tys ty cc) vargs k m) t S'' X M H)
    as (Ev & L' & B & [-> ->] & M').
  exact (conj eq_refl (ex_intro _ L' (conj B M'))).
Qed.

(** From Lean to CompCert: [step1_lean_matched] at the [Callstate] of the
    external function [ef], under [external_call_compcert] with the empty
    traces. *)
Theorem step1_lean_matched_external p r cp ef tys ty cc vargs k m :
  external_call_compcert r (Clight.globalenv cp) (fun E t => E = LEmpty p r /\ t = E0) ef ->
  step1_lean_matched p r cp (Callstate (External (ef_of_lean ef) tys ty cc) vargs k m).
Proof.
  intros X L Ev L' M B.
  destruct L as [fl sl kl locals temps s | fdl args kl s | v kl s]; cbn [state_match] in M; try contradiction.
  pose proof (proj1 M) as Ef.
  destruct fdl as [fi | efl tysl tyl ccl]; cbn [fundef_of_lean] in Ef; [discriminate Ef|].
  injection Ef as Ee _ _ _.
  apply ef_of_lean_injective in Ee. subst efl.
  destruct (step_external_function_lean p r (LFE1 p r) (Clight.globalenv cp) (function_entry1 (Clight.globalenv cp))
    (fun E t => E = LEmpty p r /\ t = E0) ef tysl tyl ccl args kl s
    (Callstate (External (ef_of_lean ef) tys ty cc) vargs k m) Ev L' X M B)
    as (t & S' & T & [-> ->] & M').
  exact (conj eq_refl (ex_intro _ S' (conj T M'))).
Qed.

(** The runtime interface whose external calls never step, with the
    trace [tt]: the one empty runtime of the bridge. *)
Definition no_runtime : LRuntime :=
  L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_mk unit tt (fun _ _ _ _ _ _ => StrictProp.sEmpty).

(** From Lean to CompCert at [no_runtime], at EVERY external function
    (all [ef], [tys], [ty], [cc], not one example): [step1_lean_matched]
    holds at the [Callstate] of [External ef tys ty cc], since a Lean
    step there is a call of the runtime's [externalCall], which
    [no_runtime] does not have ([external_call_compcert] holds vacuously).
    So the external-step premise needs no hypothesis at [no_runtime]; a
    Lean run at [no_runtime] calls no runtime function. *)
Theorem step1_lean_matched_no_runtime p cp ef tys ty cc vargs k m :
  step1_lean_matched p no_runtime cp (Callstate (External ef tys ty cc) vargs k m).
Proof.
  intros L E L' M B. pose proof M as M0.
  destruct L as [fl sl kl locals temps s | fdl args kl s | v kl s]; cbn [state_match] in M; try contradiction.
  pose proof (proj1 M) as Ef.
  destruct fdl as [fi | efl tysl tyl ccl]; cbn [fundef_of_lean] in Ef; [discriminate Ef|].
  injection Ef as Ee _ _ _. subst ef.
  refine (step1_lean_matched_external p no_runtime cp efl tys ty cc vargs k m _ _ E L' M0 B).
  intros vargs' s' m' E' v s'' _ [C]. destruct C.
Qed.

(** From CompCert to Lean: [step1_matched] at the [Callstate] of the
    external function [external n sg] with the contract [R], under the
    hypotheses of [external_call_lean_contract]. *)
Corollary step1_matched_contract p r cp n sg R tys ty cc vargs k m :
  contract_sound external_functions_sem (string_of_lean n) (signature_of_lean sg) R ->
  runtime_admits r (LExternalOf n sg) R ->
  step1_matched p r cp (Callstate (External (EF_external (string_of_lean n) (signature_of_lean sg)) tys ty cc) vargs k m).
Proof.
  intros Hs Hr. exact (step1_matched_external p r cp (LExternalOf n sg) tys ty cc vargs k m
    (external_call_lean_contract r _ _ n sg R Hs Hr (conj eq_refl eq_refl))).
Qed.

(** From CompCert to Lean: [step1_matched] at the [Callstate] of the slow
    path [c.symbol] at [sg], under the hypotheses of
    [external_call_lean_nat_compare]. *)
Theorem step1_matched_nat_compare p r cp c g sg tys ty cc vargs k m :
  nat_compare_sound external_functions_sem c g sg ->
  runtime_admits_rule r (LExternalOf (LSymbol c) sg) c g ->
  step1_matched p r cp
    (Callstate (External (EF_external (string_of_lean (LSymbol c)) (signature_of_lean sg)) tys ty cc) vargs k m).
Proof.
  intros Hs Hr. exact (step1_matched_contract p r cp (LSymbol c) sg (LRule c g) tys ty cc vargs k m
    (nat_compare_sound_contract _ c g sg Hs) Hr).
Qed.

(** From Lean to CompCert: [step1_lean_matched] at the [Callstate] of the
    slow path [c.symbol] at [sg], under the hypotheses of
    [external_call_compcert_nat_compare]. *)
Theorem step1_lean_matched_nat_compare p r cp c g sg tys ty cc vargs k m :
  nat_compare_admits external_functions_sem c g sg ->
  runtime_rule_only r (LExternalOf (LSymbol c) sg) c g ->
  step1_lean_matched p r cp
    (Callstate (External (EF_external (string_of_lean (LSymbol c)) (signature_of_lean sg)) tys ty cc) vargs k m).
Proof.
  intros Hc Hr. exact (step1_lean_matched_external p r cp (LExternalOf (LSymbol c) sg) tys ty cc vargs k m
    (external_call_compcert_nat_compare r _ _ c g sg Hc Hr (conj eq_refl eq_refl))).
Qed.

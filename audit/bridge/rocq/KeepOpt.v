(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** The emitted program of the [keepOpt] end-to-end certificate
    ([LeanCodegen/EndToEnd/KeepOpt/Certificate.lean]), imported as the
    literal [BridgeEmitted.keepOptInput] of [audit/bridge/lean/Emitted.lean]
    (in Lean, [keepOptInput_checked] states that it is the input of
    [EndToEnd.KeepOpt.checked]).  Its function [keepOpt] calls the
    external function [lean_inc] of the runtime header.

    - [checked_of i]: the checked program of an input whose composite
      definitions have a CompCert composite environment; its proof of the
      composite check comes from [addCompositeDefinitions_match].
      [checked_program]: [program_of_lean] of its input succeeds;
      [checked_defmap]: the definitions of the program are those of [i].
      [callstate_allowed]: the call of an internal function from [Kstop]
      is in [state_allowed].
    - [keep_opt]: the checked program of [keepOptInput]
      ([keep_opt_composite_env], [keep_opt_program]).
    - The contract of [lean_inc], imported from Emitted.lean:
      [inc_external] is [BridgeEmitted.incExternal], the external function
      [void lean_inc(lean_object * )]; [inc_rule] is
      [BridgeEmitted.IncCall], its calls (a tagged scalar keeps the
      memory; an object's count goes from [rc] to [incOne rc]).  In Lean,
      [call_incExternal_iff] proves that the reference-count rules
      [RefCountRuntimeLayer.Call] of
      LeanCodegen/Simulation/Concrete/Layers/RefCount.lean at
      [incExternal] are [IncCall] with the empty trace.  [inc_admits]: a
      runtime with [BridgeEmitted.IncIncludes] admits [inc_rule] at
      [inc_external] ([runtime_admits]).  In Lean, [IncIncludes] follows
      from [RefCountRuntimeLayer.Includes] ([incIncludes_of_includes]) and
      holds at every [RefCountRuntimeLayer.extend base]
      ([incIncludes_extend]); [inc_runtime_includes] is a Rocq runtime
      with it.
    - [keep_opt_allowed cp]: the function that [prog_defmap cp] maps the
      identifier of [keepOpt] to, and [lean_inc]; [keep_opt_lookup]:
      [keepOpt] is internal, with its body in [stmt_fragment] and in
      [stmt_calls], its one call being of [lean_inc].
      [keep_opt_external]: the premise of [star_step1_match_of_calls] at
      the external functions of [keep_opt_allowed], [step1_matched] at the
      [Callstate] of [lean_inc], from [IncIncludes r] and the hypothesis
      that CompCert's [lean_inc] is within the reading of [inc_rule]
      ([contract_sound]).  [keep_opt_star_match]: S7 from CompCert to Lean
      at [keep_opt] under these two hypotheses;
      [keep_opt_callstate_allowed]: the call of [keepOpt] from [Kstop] is
      in [state_allowed].
    - From Lean to CompCert at a contracted external function:
      [contract_admits] (CompCert's semantics of the C function answers on
      the whole contract, to a memory related to the Lean one) and
      [runtime_only] (the runtime has only the calls of the contract), the
      converse hypotheses of [contract_sound] and [runtime_admits];
      [external_call_compcert_contract] and
      [step1_lean_matched_contract] under them; [inc_runtime_only]: they
      hold on the Lean side at [inc_runtime].
      [keep_opt_lean_external]: the premise of [star_step1_lean_of_calls]
      at [keep_opt_allowed], [step1_lean_matched] at the [Callstate] of
      [lean_inc]; [keep_opt_star_lean]: S7 from Lean to CompCert at
      [keep_opt] under these two hypotheses.

    The proofs reduce by lazy conversion, as in Emitted.v.  The file ends
    with the [Print Assumptions] of its theorems. *)
From Stdlib Require Import ZArith List.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Cop Clight Globalenvs Events.
From compcert Require Smallstep.
From Stdlib Require StrictProp.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Value Bridge.Memory Bridge.Program
  Bridge.EvalExpr Bridge.Offsets Bridge.Access Bridge.Scalar Bridge.Statement Bridge.Call Bridge.Layout
  Bridge.External Bridge.Emitted.

Module L := Bridge.ImportStep.

Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LState p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State (CM p r)).
Local Abbreviation LInput p := (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p).
Local Abbreviation LFE1 p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_FunctionEntry1 (CM p r) (L.LeanCodegen_CompCert_V318_Concrete_allocator p r)).
Local Abbreviation LSteps p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps (CM p r) (LFE1 p r)).
Local Abbreviation LComposites := L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment.
Local Abbreviation LLayoutError := L.LeanCodegen_CompCert_V318_Concrete_LayoutError.
Local Abbreviation LBuild := L.LeanCodegen_CompCert_V318_Concrete_buildCompositeEnvironment.
Local Abbreviation LTypes := L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes.
Local Abbreviation LInputType := L.LeanCodegen_CompCert_V318_Clight_ProgramInput.
Local Abbreviation LRuntime := L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface.
Local Abbreviation LExternalFunction := L.LeanCodegen_CompCert_V318_Clight_ExternalFunction.
Local Abbreviation LIncIncludes := L.BridgeEmitted_IncIncludes.
Local Abbreviation LVal := L.LeanCodegen_CompCert_V318_Concrete_Value.
Local Abbreviation LMem := L.LeanCodegen_CompCert_V318_Concrete_Memory_State.
Local Abbreviation LExternalCall r := (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall r).
Local Abbreviation LEmptyTrace r := (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_emptyTrace r).
Local Abbreviation LExternalOf n sg := (L.LeanCodegen_CompCert_V318_Clight_ExternalFunction_external n sg).

(** * The checked program of an emitted input *)

Section Checked.

Variable i : LInputType.

(** CompCert's composite environment of the input's composite definitions. *)
Hypothesis composite_env :
  exists ce, build_composite_env (list_of_lean composite_of_lean (LTypes i)) = OK ce.

(** The Lean composite check succeeds ([addCompositeDefinitions_match]). *)
Lemma checked_build_ok : exists c, LBuild (LTypes i) = L.Except_ok_inst3 _ _ c.
Proof.
  destruct composite_env as [ce B].
  pose proof (addCompositeDefinitions_match (list_of_lean composite_of_lean (LTypes i))
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (PTree.empty composite)
    composites_match_empty) as H.
  rewrite (list_to_of _ _ composite_to_of) in H. unfold build_composite_env in B. rewrite B in H.
  change (exists c, L.LeanCodegen_CompCert_V318_Concrete_addCompositeDefinitions
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (LTypes i) =
    L.Except_ok_inst3 _ _ c).
  destruct (L.LeanCodegen_CompCert_V318_Concrete_addCompositeDefinitions
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (LTypes i)) as [e|c];
    [exact (False_ind _ H) | exists c; reflexivity].
Qed.

Definition checked_composites : LComposites :=
  match LBuild (LTypes i) with
  | L.Except_ok_inst3 _ _ c => c
  | L.Except_error_inst3 _ _ _ => L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty
  end.

Lemma checked_build_eq : LBuild (LTypes i) = L.Except_ok_inst3 LLayoutError LComposites checked_composites.
Proof. unfold checked_composites. destruct checked_build_ok as [c E]. rewrite E. reflexivity. Qed.

Lemma checked_check : Lean.eq (LBuild (LTypes i)) (L.Except_ok_inst3 LLayoutError LComposites checked_composites).
Proof. rewrite <- checked_build_eq. exact (Lean.eq_refl _). Qed.

Definition checked_of : L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram :=
  L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_mk i checked_composites checked_check.

(** [program_of_lean] of the input succeeds. *)
Theorem checked_program : exists cp, program_of_lean (LInput checked_of) = OK cp.
Proof.
  destruct (program_of_lean (LInput checked_of)) as [cp|e] eqn:P; [exists cp; reflexivity|].
  exfalso. apply make_program_error in P. destruct composite_env as [ce B].
  change (build_composite_env (list_of_lean composite_of_lean (LTypes i)) = Error e) in P.
  rewrite B in P. discriminate P.
Qed.

(** The definitions of the program are those of the input. *)
Lemma checked_defmap cp : program_of_lean (LInput checked_of) = OK cp ->
  prog_defmap cp = PTree_Properties.of_list (list_of_lean entry_of_lean (Bridge.ImportStep.definitions i)).
Proof.
  intros P. apply make_program_fields in P. destruct P as (_ & D & _).
  unfold AST.prog_defmap. change (PTree_Properties.of_list (Ctypes.prog_defs cp) =
    PTree_Properties.of_list (list_of_lean entry_of_lean (Bridge.ImportStep.definitions i))).
  rewrite D. reflexivity.
Qed.

End Checked.

(** [composite_env] at a literal input, by evaluation. *)
Ltac composite_env_exists :=
  match goal with |- exists ce, build_composite_env ?l = OK ce =>
    destruct (build_composite_env l) as [ce|e] eqn:B; [exists ce; reflexivity|];
    exfalso; first
      [ match type of B with ?l' = ?r => let l'' := eval hnf in l' in change (l'' = r) in B end; discriminate B
      | lazy in B; discriminate B ]
  end.

(** The call of an internal function in [A] whose body is in
    [stmt_fragment], from [Kstop], is in [state_allowed]. *)
Lemma callstate_allowed (ge : genv) (A : fundef -> Prop) f vargs m :
  stmt_fragment f (fn_body f) -> A (Internal f) -> state_allowed ge A env_in (Callstate (Internal f) vargs Kstop m).
Proof.
  intros F D. cbn [state_allowed state_fragment state_calls cont_fragment cont_calls fundef_fragment].
  split; [split; [exact F | exact (fun _ => I)] | exact (conj D (fun _ => I))].
Qed.

(** * The program of [keepOpt], which calls [lean_inc] *)

Definition keep_opt_input : LInputType := L.BridgeEmitted_keepOptInput.

(** CompCert's composite environment of the input's composite definitions. *)
Lemma keep_opt_composite_env :
  exists ce, build_composite_env (list_of_lean composite_of_lean (LTypes keep_opt_input)) = OK ce.
Proof. composite_env_exists. Qed.

Definition keep_opt : L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram :=
  checked_of keep_opt_input keep_opt_composite_env.

(** [program_of_lean] of the input succeeds. *)
Corollary keep_opt_program : exists cp, program_of_lean (LInput keep_opt) = OK cp.
Proof. exact (checked_program keep_opt_input keep_opt_composite_env). Qed.

(** The identifier of [keepOpt] ([EndToEnd.KeepOpt.identifier]). *)
Definition keep_opt_id : positive := 61274120973104112168027764630064201122214031286112760063703545101110042048732436382171607010851771428003598483788391316185044924081061253247181912841898434833750261916389617414239717343998750251860946290608246722615566392077599223564604803674890120960482465205320405065373521640088841878206310367522568345333009486493483008%positive.

(** ** The contract of [lean_inc] *)

(** The external function [void lean_inc(lean_object * )]
    ([BridgeEmitted.incExternal]: [external leanIncName leanIncSignature]). *)
Definition inc_external : LExternalFunction := L.BridgeEmitted_incExternal.

(** The contract of [lean_inc]: [BridgeEmitted.IncCall], the rules
    [taggedInc] and [heapInc] of [RefCountRuntimeLayer.Call] without their
    external function. *)
Definition inc_rule := L.BridgeEmitted_IncCall.

(** A runtime with the calls of [IncCall] at [incExternal]
    ([BridgeEmitted.IncIncludes]) admits the contract of [lean_inc]. *)
Lemma inc_admits r : Box (LIncIncludes r) -> runtime_admits r inc_external inc_rule.
Proof. intros [Hi] args s v s' [C]. apply box. exact (Hi _ _ _ _ C). Qed.

(** A runtime whose calls are those of [inc_rule] at [inc_external], with
    the trace [tt]. *)
Definition inc_runtime : LRuntime :=
  L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_mk unit tt
    (fun ef args s _ v s' => SAnd (Lean.eq ef inc_external) (inc_rule args s v s')).

(** [IncIncludes] holds at [inc_runtime]. *)
Example inc_runtime_includes : Box (LIncIncludes inc_runtime).
Proof. apply box. intros args s v s' C. apply sand; [apply L.eq_to_leq; reflexivity | exact C]. Qed.

(** ** The function [keepOpt] *)

(** The function that [prog_defmap cp] maps [keep_opt_id] to, and the
    external function [lean_inc]. *)
Definition keep_opt_allowed (cp : Clight.program) (fd : fundef) : Prop :=
  (prog_defmap cp) ! keep_opt_id = Some (Gfun fd) \/
  exists tys ty cc, fd = External (ef_of_lean inc_external) tys ty cc.

(** [keepOpt] is an internal function whose body ([lean_inc(p); return p])
    is in [stmt_fragment] and whose one call is of [lean_inc]. *)
Lemma keep_opt_lookup cp : program_of_lean (LInput keep_opt) = OK cp ->
  exists f, (prog_defmap cp) ! keep_opt_id = Some (Gfun (Internal f)) /\ stmt_fragment f (fn_body f) /\
    stmt_calls (Clight.globalenv cp) (keep_opt_allowed cp) env_in f (fn_body f).
Proof.
  intros P. pose proof (checked_defmap keep_opt_input keep_opt_composite_env cp P) as D.
  rewrite D. eexists. split; [reflexivity|].
  split; [lazy; fragment_trivial|].
  lazy -[Clight.globalenv keep_opt_allowed env_in call_ok]; repeat first [exact I | split].
  apply call_ok_of_defmap; [| reflexivity |].
  - lazy. intros H. repeat (destruct H as [H|H]; [discriminate H|]). exact H.
  - intros fd F. right. rewrite D in F. lazy in F. injection F as <-. eexists _, _, _. reflexivity.
Qed.

(** The internal function of [keep_opt_allowed] is [keepOpt]. *)
Lemma keep_opt_internal cp : program_of_lean (LInput keep_opt) = OK cp ->
  forall f, keep_opt_allowed cp (Internal f) ->
  stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) (keep_opt_allowed cp) env_in f (fn_body f).
Proof.
  intros P f [D | (tys & ty & cc & E)]; [|discriminate E].
  destruct (keep_opt_lookup cp P) as (g & G & F1 & F2).
  rewrite G in D. injection D as D. subst f. exact (conj F1 F2).
Qed.

(** The premise of [star_step1_match_of_calls] at [keep_opt_allowed]:
    [step1_matched] at the [Callstate] of each external function in it,
    that is of [lean_inc], when the runtime has the calls of [lean_inc]
    ([IncIncludes]) and CompCert's
    [external_functions_sem] at [lean_inc] is within the reading of its
    contract. *)
Theorem keep_opt_external r cp :
  Box (LIncIncludes r) ->
  contract_sound external_functions_sem (string_of_lean L.BridgeEmitted_leanIncName)
    (signature_of_lean L.BridgeEmitted_leanIncSignature) inc_rule ->
  program_of_lean (LInput keep_opt) = OK cp ->
  forall ef tys ty cc vargs k m, keep_opt_allowed cp (External ef tys ty cc) ->
    step1_matched keep_opt r cp (Callstate (External ef tys ty cc) vargs k m).
Proof.
  intros Hi Hs P ef tys ty cc vargs k m [D | (tys' & ty' & cc' & E)].
  - destruct (keep_opt_lookup cp P) as (g & G & _). rewrite G in D. discriminate D.
  - injection E as Ee Et Ety Ec. subst ef tys ty cc.
    exact (step1_matched_contract keep_opt r cp L.BridgeEmitted_leanIncName L.BridgeEmitted_leanIncSignature
      inc_rule tys' ty' cc' vargs k m Hs (inc_admits r Hi)).
Qed.

(** The call of [keepOpt] from [Kstop] is in [state_allowed]. *)
Lemma keep_opt_callstate_allowed cp f vargs m : program_of_lean (LInput keep_opt) = OK cp ->
  (prog_defmap cp) ! keep_opt_id = Some (Gfun (Internal f)) ->
  state_allowed (Clight.globalenv cp) (keep_opt_allowed cp) env_in (Callstate (Internal f) vargs Kstop m).
Proof.
  intros P D. exact (callstate_allowed _ _ f vargs m (proj1 (keep_opt_internal cp P f (or_introl D))) (or_introl D)).
Qed.

(** ** S7 at [keep_opt]

    From CompCert to Lean: every [Smallstep.star step1] at the program of
    [keep_opt] from a state in [state_allowed] at [keep_opt_allowed] and
    [env_in] related to a Lean state, at a runtime with the calls of
    [lean_inc] ([IncIncludes]) and with CompCert's [lean_inc] within the
    reading of its contract, has the empty trace and is matched by Lean [Steps]
    with empty traces to a related state.  The runs include the calls of
    [lean_inc]. *)
Theorem keep_opt_star_match r cp (S : LState keep_opt r) S' t S'' :
  Box (LIncIncludes r) ->
  contract_sound external_functions_sem (string_of_lean L.BridgeEmitted_leanIncName)
    (signature_of_lean L.BridgeEmitted_leanIncSignature) inc_rule ->
  program_of_lean (LInput keep_opt) = OK cp ->
  state_allowed (Clight.globalenv cp) (keep_opt_allowed cp) env_in S' -> state_match keep_opt r S S' ->
  Smallstep.star step1 (Clight.globalenv cp) S' t S'' ->
  t = E0 /\ exists n L', Box (LSteps keep_opt r S (empty_traces keep_opt r n) L') /\ state_match keep_opt r L' S''.
Proof.
  intros Hi Hs P Z M H.
  exact (star_step1_match_of_calls keep_opt r cp (keep_opt_allowed cp) env_in S S' t S'' P (keep_opt_internal cp P)
    (function_entry1_env_in (Clight.globalenv cp)) (keep_opt_external r cp Hi Hs P) Z M H).
Qed.

(** ** From Lean to CompCert at a contracted external function

    The converse hypotheses of [contract_sound] and [runtime_admits]
    (External.v), as [nat_compare_admits] and [runtime_rule_only] are for
    the Nat comparisons; a call of a contract [R] may change the memory,
    so the hypothesis on CompCert's side gives the final memory. *)

(** The semantics [sem] of the external functions answers, at the name
    [name] and the signature [sg], on the whole contract [R]: for every
    call of [R] from a Lean memory related to the CompCert memory [m], it
    has a call with the empty trace and the CompCert reading of the Lean
    result, to a CompCert memory related to the Lean final memory. *)
Definition contract_admits (sem : String.string -> signature -> extcall_sem) name sg
    (R : L.List_inst1 LVal -> LMem -> LVal -> LMem -> SProp) : Prop :=
  forall ge vargs m (s : LMem) v s', mem_match s m -> Box (R (list_to_lean val_to_lean vargs) s v s') ->
    exists m', mem_match s' m' /\ sem name sg ge vargs m E0 (val_of_lean v) m'.

(** The runtime [r] has, at the Lean external function [ef], only calls
    of [R], with the empty trace. *)
Definition runtime_only (r : LRuntime) (ef : LExternalFunction)
    (R : L.List_inst1 LVal -> LMem -> LVal -> LMem -> SProp) : Prop :=
  forall args (s : LMem) E v s', Box (LExternalCall r ef args s E v s') ->
    Box (R args s v s') /\ E = LEmptyTrace r.

(** From Lean to CompCert at the external function [external n sg]:
    [external_call_compcert] holds at every runtime whose calls there are
    those of [R], when CompCert's semantics of the C function admits the
    contract and the trace relation relates the empty traces. *)
Theorem external_call_compcert_contract r ge tr n sg R :
  contract_admits external_functions_sem (string_of_lean n) (signature_of_lean sg) R ->
  runtime_only r (LExternalOf n sg) R -> tr (LEmptyTrace r) E0 ->
  external_call_compcert r ge tr (LExternalOf n sg).
Proof.
  intros Hc Hr Tr vargs s m E v s' Mm H.
  destruct (Hr _ _ _ _ _ H) as (R0 & ->).
  destruct (Hc ge vargs m s v s' Mm R0) as (m' & Mm' & X).
  exists E0, (val_of_lean v), m'.
  split; [cbn [ef_of_lean external_call]; exact X | split; [symmetry; apply val_to_of | exact (conj Tr Mm')]].
Qed.

(** From Lean to CompCert: [step1_lean_matched] at the [Callstate] of the
    external function [external n sg] with the contract [R], under the
    hypotheses of [external_call_compcert_contract]. *)
Corollary step1_lean_matched_contract p r cp n sg R tys ty cc vargs k m :
  contract_admits external_functions_sem (string_of_lean n) (signature_of_lean sg) R ->
  runtime_only r (LExternalOf n sg) R ->
  step1_lean_matched p r cp
    (Callstate (External (EF_external (string_of_lean n) (signature_of_lean sg)) tys ty cc) vargs k m).
Proof.
  intros Hc Hr. exact (step1_lean_matched_external p r cp (LExternalOf n sg) tys ty cc vargs k m
    (external_call_compcert_contract r _ _ n sg R Hc Hr (conj eq_refl eq_refl))).
Qed.

(** [inc_runtime] has only the calls of [inc_rule] at [inc_external]. *)
Example inc_runtime_only : runtime_only inc_runtime inc_external inc_rule.
Proof. intros args s [] v s' H. destruct (box_sand _ _ H) as [_ R]. exact (conj R eq_refl). Qed.

(** The premise of [star_step1_lean_of_calls] at [keep_opt_allowed]:
    [step1_lean_matched] at the [Callstate] of [lean_inc], when the
    runtime has only the calls of [inc_rule] at [inc_external]
    ([runtime_only]) and CompCert's [external_functions_sem] at
    [lean_inc] admits the contract ([contract_admits]). *)
Theorem keep_opt_lean_external r cp :
  runtime_only r inc_external inc_rule ->
  contract_admits external_functions_sem (string_of_lean L.BridgeEmitted_leanIncName)
    (signature_of_lean L.BridgeEmitted_leanIncSignature) inc_rule ->
  program_of_lean (LInput keep_opt) = OK cp ->
  forall ef tys ty cc vargs k m, keep_opt_allowed cp (External ef tys ty cc) ->
    step1_lean_matched keep_opt r cp (Callstate (External ef tys ty cc) vargs k m).
Proof.
  intros Hr Hc P ef tys ty cc vargs k m [D | (tys' & ty' & cc' & E)].
  - destruct (keep_opt_lookup cp P) as (g & G & _). rewrite G in D. discriminate D.
  - injection E as Ee Et Ety Ec. subst ef tys ty cc.
    exact (step1_lean_matched_contract keep_opt r cp L.BridgeEmitted_leanIncName L.BridgeEmitted_leanIncSignature
      inc_rule tys' ty' cc' vargs k m Hc Hr).
Qed.

(** From Lean to CompCert at [keep_opt]: every Lean [Steps] from a Lean
    state related to a state in [state_allowed] at [keep_opt_allowed] and
    [env_in], under the two hypotheses of [keep_opt_lean_external], has
    empty traces and is matched by [Smallstep.star step1] with the empty
    trace to a related state, under [StrictProp.Squash].  The runs
    include the calls of [lean_inc]. *)
Theorem keep_opt_star_lean r cp (L : LState keep_opt r) S Es L' :
  runtime_only r inc_external inc_rule ->
  contract_admits external_functions_sem (string_of_lean L.BridgeEmitted_leanIncName)
    (signature_of_lean L.BridgeEmitted_leanIncSignature) inc_rule ->
  program_of_lean (LInput keep_opt) = OK cp ->
  state_allowed (Clight.globalenv cp) (keep_opt_allowed cp) env_in S -> state_match keep_opt r L S ->
  Box (LSteps keep_opt r L Es L') ->
  Box (StrictProp.Squash ((exists n, Es = empty_traces keep_opt r n) /\
    exists S', Smallstep.star step1 (Clight.globalenv cp) S E0 S' /\ state_match keep_opt r L' S')).
Proof.
  intros Hr Hc P Z M H.
  exact (star_step1_lean_of_calls keep_opt r cp (keep_opt_allowed cp) env_in L S Es L' P (keep_opt_internal cp P)
    (function_entry1_env_in (Clight.globalenv cp)) (keep_opt_lean_external r cp Hr Hc P) Z M H).
Qed.

Print Assumptions Bridge.KeepOpt.checked_build_ok.
Print Assumptions Bridge.KeepOpt.checked_build_eq.
Print Assumptions Bridge.KeepOpt.checked_check.
Print Assumptions Bridge.KeepOpt.checked_program.
Print Assumptions Bridge.KeepOpt.checked_defmap.
Print Assumptions Bridge.KeepOpt.callstate_allowed.
Print Assumptions Bridge.KeepOpt.keep_opt_composite_env.
Print Assumptions Bridge.KeepOpt.keep_opt_program.
Print Assumptions Bridge.KeepOpt.inc_admits.
Print Assumptions Bridge.KeepOpt.inc_runtime_includes.
Print Assumptions Bridge.KeepOpt.keep_opt_lookup.
Print Assumptions Bridge.KeepOpt.keep_opt_internal.
Print Assumptions Bridge.KeepOpt.keep_opt_external.
Print Assumptions Bridge.KeepOpt.keep_opt_callstate_allowed.
Print Assumptions Bridge.KeepOpt.keep_opt_star_match.
Print Assumptions Bridge.KeepOpt.external_call_compcert_contract.
Print Assumptions Bridge.KeepOpt.step1_lean_matched_contract.
Print Assumptions Bridge.KeepOpt.inc_runtime_only.
Print Assumptions Bridge.KeepOpt.keep_opt_lean_external.
Print Assumptions Bridge.KeepOpt.keep_opt_star_lean.

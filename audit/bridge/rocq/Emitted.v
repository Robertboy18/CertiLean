(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** An emitted program (README.md, S7): the Clight program of the [toneOf]
    end-to-end certificate ([LeanCodegen/EndToEnd/ToneOf/Certificate.lean]),
    imported as the literal [BridgeEmitted.toneOfInput] of
    [audit/bridge/lean/Emitted.lean] (in Lean, [toneOfInput_eq] states that
    it is the input of [EndToEnd.ToneOf.checked]).  Besides its internal
    functions, the program declares the external functions of the runtime
    header; [tone] and [toneOf] call none of them.

    - [tone_of]: the checked program of the literal; its proof of the
      composite check comes from [addCompositeDefinitions_match] and the
      composite environment that CompCert computes ([tone_of_composite_env]).
    - [tone_of_program]: [program_of_lean] of its input succeeds.
    - [tone_of_allowed cp]: the functions that [prog_defmap cp] maps the
      identifiers of [tone] and [toneOf] to.
    - [tone_lookup], [tone_of_lookup]: these are internal functions, with
      bodies in [stmt_fragment] and in [stmt_calls] at [tone_of_allowed]
      and [env_in]; the one call, of [tone] in [toneOf], is a call of a
      global variable ([call_ok_of_defmap]).
    - [tone_of_star_match], [tone_of_star_lean]: S7 ([star_step1_match_of_calls],
      [star_step1_lean_of_calls]) at [tone_of], from every state in
      [state_allowed] at [tone_of_allowed]; [tone_of_callstate_allowed]: the
      call of [toneOf] from [Kstop] is such a state.

    The proofs reduce by lazy conversion ([reflexivity], [lazy]) and never
    evaluate the numerals of the program: the import's [Nat] is unary, and
    the [UInt64] constant [2 ^ 64 - 1] of an internal function is out of
    reach of [vm_compute], which evaluates every argument. *)

From Stdlib Require Import ZArith List.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Cop Clight Globalenvs Events.
From compcert Require Smallstep.
From Stdlib Require StrictProp.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Value Bridge.Memory Bridge.Program
  Bridge.EvalExpr Bridge.Offsets Bridge.Access Bridge.Scalar Bridge.Statement Bridge.Call Bridge.Layout.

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

(** * The checked program *)

Definition tone_of_input : L.LeanCodegen_CompCert_V318_Clight_ProgramInput := L.BridgeEmitted_toneOfInput.

(** CompCert's composite environment of the input's composite definitions. *)
Lemma tone_of_composite_env :
  exists ce, build_composite_env (list_of_lean composite_of_lean (LTypes tone_of_input)) = OK ce.
Proof.
  destruct (build_composite_env (list_of_lean composite_of_lean (LTypes tone_of_input))) as [ce|e] eqn:B;
    [exists ce; reflexivity|].
  exfalso. first
    [ match type of B with ?l = ?r => let l' := eval hnf in l in change (l' = r) in B end; discriminate B
    | lazy in B; discriminate B ].
Qed.

(** The Lean composite check succeeds ([addCompositeDefinitions_match]). *)
Lemma tone_of_build_ok : exists c, LBuild (LTypes tone_of_input) = L.Except_ok_inst3 _ _ c.
Proof.
  destruct tone_of_composite_env as [ce B].
  pose proof (addCompositeDefinitions_match (list_of_lean composite_of_lean (LTypes tone_of_input))
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (PTree.empty composite)
    composites_match_empty) as H.
  rewrite (list_to_of _ _ composite_to_of) in H. unfold build_composite_env in B. rewrite B in H.
  change (exists c, L.LeanCodegen_CompCert_V318_Concrete_addCompositeDefinitions
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (LTypes tone_of_input) =
    L.Except_ok_inst3 _ _ c).
  destruct (L.LeanCodegen_CompCert_V318_Concrete_addCompositeDefinitions
    L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (LTypes tone_of_input)) as [e|c];
    [exact (False_ind _ H) | exists c; reflexivity].
Qed.

Definition tone_of_composites : LComposites :=
  match LBuild (LTypes tone_of_input) with
  | L.Except_ok_inst3 _ _ c => c
  | L.Except_error_inst3 _ _ _ => L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty
  end.

Lemma tone_of_build_eq : LBuild (LTypes tone_of_input) = L.Except_ok_inst3 LLayoutError LComposites tone_of_composites.
Proof. unfold tone_of_composites. destruct tone_of_build_ok as [c E]. rewrite E. reflexivity. Qed.

Lemma tone_of_check : Lean.eq (LBuild (LTypes tone_of_input)) (L.Except_ok_inst3 LLayoutError LComposites tone_of_composites).
Proof. rewrite <- tone_of_build_eq. exact (Lean.eq_refl _). Qed.

Definition tone_of : L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram :=
  L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_mk tone_of_input tone_of_composites tone_of_check.

(** [program_of_lean] of the input succeeds. *)
Theorem tone_of_program : exists cp, program_of_lean (LInput tone_of) = OK cp.
Proof.
  destruct (program_of_lean (LInput tone_of)) as [cp|e] eqn:P; [exists cp; reflexivity|].
  exfalso. apply make_program_error in P. destruct tone_of_composite_env as [ce B].
  change (build_composite_env (list_of_lean composite_of_lean (LTypes tone_of_input)) = Error e) in P.
  rewrite B in P. discriminate P.
Qed.

(** The definitions of the program are those of the input. *)
Lemma tone_of_defmap cp : program_of_lean (LInput tone_of) = OK cp ->
  prog_defmap cp = PTree_Properties.of_list (list_of_lean entry_of_lean (Bridge.ImportStep.definitions tone_of_input)).
Proof.
  intros P. apply make_program_fields in P. destruct P as (_ & D & _).
  unfold AST.prog_defmap. change (PTree_Properties.of_list (Ctypes.prog_defs cp) =
    PTree_Properties.of_list (list_of_lean entry_of_lean (Bridge.ImportStep.definitions tone_of_input))).
  rewrite D. reflexivity.
Qed.

(** * The functions [tone] and [toneOf] *)

Definition tone_id : positive := 3167797807511286230900689906669830327595341443261457289664971883440032940190976568565788407580521490505712698759407565322581335648001179468201888558134173851444888579933143242981475184723198585187720238493830042802157746837199578690717582065295724950078098797361163795411171502314908307570907774976%positive.
Definition tone_of_id : positive := 13932122095207912972916293399535834651536340808459672203685737509001692626209759596843379543054600487267543595359800591764961819553959970391402274081405820387260578608308973665370949071075017457556201927811400019576368866200391297742449166072464665834697386988055684712233181670901472741637896288831659375689728%positive.

(** The functions that [prog_defmap cp] maps [tone_id] and [tone_of_id] to. *)
Definition tone_of_allowed (cp : Clight.program) (fd : fundef) : Prop :=
  (prog_defmap cp) ! tone_id = Some (Gfun fd) \/ (prog_defmap cp) ! tone_of_id = Some (Gfun fd).

(** A sufficient condition for [call_ok] at [env_in]: the function
    expression is a variable that is neither a parameter nor a variable of
    [f], whose type is accessed by reference (a function type), and every
    function that [prog_defmap cp] maps it to is in [A]. *)
Lemma call_ok_of_defmap (cp : Clight.program) (A : fundef -> Prop) f id ty :
  ~ In id (var_names (fn_params f ++ fn_vars f)) -> access_mode ty = By_reference ->
  (forall fd, (prog_defmap cp) ! id = Some (Gfun fd) -> A fd) ->
  call_ok (Clight.globalenv cp) A env_in f (Evar id ty).
Proof.
  intros Ni Am Pd e le m vf fd En Ev F.
  inversion Ev; subst.
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl; subst end.
  - exfalso. apply Ni, En. match goal with He : e ! id = Some _ |- _ => rewrite He end. discriminate.
  - match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => inversion Hd; subst end; cbn [typeof] in *; try congruence.
    apply Pd. apply (proj2 (Genv.find_def_symbol cp id (Gfun fd))).
    match goal with Hs : Genv.find_symbol _ id = Some ?l |- _ => exists l; split; [exact Hs|] end.
    apply Genv.find_funct_ptr_iff. rewrite <- Genv.find_funct_find_funct_ptr. exact F.
Qed.

Ltac fragment_trivial := repeat first [exact I | split | intro].

(** [tone] is an internal function whose body (a [Sswitch] on its
    parameter) is in [stmt_fragment] and calls nothing. *)
Lemma tone_lookup cp : program_of_lean (LInput tone_of) = OK cp ->
  exists f, (prog_defmap cp) ! tone_id = Some (Gfun (Internal f)) /\ stmt_fragment f (fn_body f) /\
    stmt_calls (Clight.globalenv cp) (tone_of_allowed cp) env_in f (fn_body f).
Proof.
  intros P. rewrite (tone_of_defmap cp P). eexists. split; [reflexivity|].
  split; [lazy; fragment_trivial | lazy -[Clight.globalenv tone_of_allowed env_in call_ok]; repeat first [exact I | split]].
Qed.

(** [toneOf] is an internal function whose body is in [stmt_fragment] and
    whose one call is of [tone]. *)
Lemma tone_of_lookup cp : program_of_lean (LInput tone_of) = OK cp ->
  exists f, (prog_defmap cp) ! tone_of_id = Some (Gfun (Internal f)) /\ stmt_fragment f (fn_body f) /\
    stmt_calls (Clight.globalenv cp) (tone_of_allowed cp) env_in f (fn_body f).
Proof.
  intros P. rewrite (tone_of_defmap cp P). eexists. split; [reflexivity|].
  split; [lazy; fragment_trivial|].
  lazy -[Clight.globalenv tone_of_allowed env_in call_ok]; repeat first [exact I | split].
  apply call_ok_of_defmap; [| reflexivity | intros fd D; left; exact D].
  lazy. intros H. repeat (destruct H as [H|H]; [discriminate H|]). exact H.
Qed.

(** The functions of [tone_of_allowed] are internal, with bodies in
    [stmt_fragment] and in [stmt_calls]. *)
Lemma tone_of_internal cp : program_of_lean (LInput tone_of) = OK cp ->
  forall f, tone_of_allowed cp (Internal f) ->
  stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) (tone_of_allowed cp) env_in f (fn_body f).
Proof.
  intros P f [D|D];
    [destruct (tone_lookup cp P) as (g & G & F1 & F2) | destruct (tone_of_lookup cp P) as (g & G & F1 & F2)];
    rewrite G in D; injection D as D; subst f; exact (conj F1 F2).
Qed.

Lemma tone_of_no_external cp : program_of_lean (LInput tone_of) = OK cp ->
  forall ef tys ty cc, ~ tone_of_allowed cp (External ef tys ty cc).
Proof.
  intros P ef tys ty cc [D|D];
    [destruct (tone_lookup cp P) as (g & G & _) | destruct (tone_of_lookup cp P) as (g & G & _)];
    rewrite G in D; discriminate D.
Qed.

(** The call of [toneOf] from [Kstop] is in [state_allowed]. *)
Lemma tone_of_callstate_allowed cp f vargs m : program_of_lean (LInput tone_of) = OK cp ->
  (prog_defmap cp) ! tone_of_id = Some (Gfun (Internal f)) ->
  state_allowed (Clight.globalenv cp) (tone_of_allowed cp) env_in (Callstate (Internal f) vargs Kstop m).
Proof.
  intros P D. destruct (tone_of_internal cp P f (or_intror D)) as [F _].
  cbn [state_allowed state_fragment state_calls cont_fragment cont_calls fundef_fragment].
  split; [split; [exact F | exact (fun _ => I)] | exact (conj (or_intror D) (fun _ => I))].
Qed.

(** * S7 at the emitted program *)

(** From CompCert to Lean: every [Smallstep.star step1] at the program of
    [tone_of] from a state in [state_allowed] at [tone_of_allowed] and
    [env_in] related to a Lean state has the empty trace and is matched by
    Lean [Steps] with empty traces to a related state. *)
Theorem tone_of_star_match r cp (S : LState tone_of r) S' t S'' :
  program_of_lean (LInput tone_of) = OK cp ->
  state_allowed (Clight.globalenv cp) (tone_of_allowed cp) env_in S' -> state_match tone_of r S S' ->
  Smallstep.star step1 (Clight.globalenv cp) S' t S'' ->
  t = E0 /\ exists n L', Box (LSteps tone_of r S (empty_traces tone_of r n) L') /\ state_match tone_of r L' S''.
Proof.
  intros P Z M H.
  exact (star_step1_match_of_calls tone_of r cp (tone_of_allowed cp) env_in S S' t S'' P (tone_of_internal cp P)
    (function_entry1_env_in (Clight.globalenv cp))
    (fun ef tys ty cc vargs k m A => False_ind _ (tone_of_no_external cp P ef tys ty cc A)) Z M H).
Qed.

(** From Lean to CompCert: every Lean [Steps] from a Lean state related to
    a state in [state_allowed] at [tone_of_allowed] and [env_in] has empty
    traces and is matched by [Smallstep.star step1] with the empty trace to
    a related state, under [StrictProp.Squash]. *)
Theorem tone_of_star_lean r cp (L : LState tone_of r) S Es L' :
  program_of_lean (LInput tone_of) = OK cp ->
  state_allowed (Clight.globalenv cp) (tone_of_allowed cp) env_in S -> state_match tone_of r L S ->
  Box (LSteps tone_of r L Es L') ->
  Box (StrictProp.Squash ((exists n, Es = empty_traces tone_of r n) /\
    exists S', Smallstep.star step1 (Clight.globalenv cp) S E0 S' /\ state_match tone_of r L' S')).
Proof.
  intros P Z M H.
  exact (star_step1_lean_of_calls tone_of r cp (tone_of_allowed cp) env_in L S Es L' P (tone_of_internal cp P)
    (function_entry1_env_in (Clight.globalenv cp))
    (fun ef tys ty cc vargs k m A => False_ind _ (tone_of_no_external cp P ef tys ty cc A)) Z M H).
Qed.

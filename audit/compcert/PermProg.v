(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The external functions of one assembly program

  PermAsm.v's [prog_efs p] lists the external functions of an x86-64 [Asm.program] [p]: those of
  its external definitions and of the builtin instructions of its internal functions. Every
  external function that a step of [Asm.semantics p] calls is one of them (PermAsm.v's
  [prog_efs_external] and [prog_efs_builtin]). For EVERY program [p]:
  - [asm_determinate_prog]: when every external function of [p] has [extcall_properties],
    [Asm.semantics p] is determinate. This is CompCert's [Asm.semantics_determinate] (x86/Asm.v),
    whose proof calls Events.v's [external_call_determ] and [external_call_trace_length] and so
    rests on the two axioms; here the proof calls [ec_determ] and [ec_trace_length] at [p]'s
    external functions only.
  - [ef_safe ef]: [ef] is not an [EF_external] or an [EF_inline_asm], and it is an [EF_builtin] or
    an [EF_runtime] only if [lookup_builtin_function] knows it. [ef_safe_ok]: every such [ef] meets
    both halves of [ext_ok] by proof (Events.v's lemmas and PermExt.v's [ext_zero_no_alloc] forms,
    [ext_zero_malloc] for [malloc]).
  - [ext_ok p]: every external function [ef] of [p] that is not [ef_safe] (an [EF_external], an
    [EF_inline_asm] or an unknown builtin) has Events.v's [extcall_properties] at [ef_sig ef] and
    PermExt.v's [ext_zero]. It is the per-program form of two premises, at those functions only:
    Events.v's [external_call_spec] (which holds at every [ef] by Events.v's axioms
    [external_functions_properties] and [inline_assembly_properties]) and PermExt.v's
    [extcall_zero_delta] (OPEN at CompCert's two families). [ext_ok_all]: then every external
    function of [p] has both ([ef_safe_ok] at the others).
  - [prog_safe_ok]: every program whose external functions are all [ef_safe] ([prog_safe p = true],
    a computation) has [ext_ok p]. [prog_efs_perm]: two programs whose definitions are a
    permutation of each other have the same external functions.
  - [ext_ok_of_over]: every program has [ext_ok p] under two per-family premises at
    CompCert's families, PermExt.v's [ext_props_over] and [ext_zero_over] at
    [external_functions_sem] and [inline_assembly_sem] (both OPEN there; at two other families
    they hold together, PermExt.v's [ext_props_satisfiable]): so [ext_ok] asks no more than they do,
    at the external functions of one program only.
  - [ext_ok_iff]: [ext_ok p] holds exactly when CompCert's two Parameters have both properties at
    the pairs of [p]: [external_functions_sem] at the (name, signature) pairs [prog_names p] of its
    [EF_external]s and unknown builtins, [inline_assembly_sem] at the (text, signature) pairs
    [prog_asms p] of its [EF_inline_asm]s. So [ext_ok p] is a premise about the two Parameters at
    finitely many named functions, computed from [p]. [ex2_pairs]: ONE PROGRAM, with an
    [EF_external], an unknown builtin and an inline assembly, whose pairs a computation gives.
  - NON-VACUITY [ex1_ok]: one concrete program [ex1] (an external [malloc], and [memcpy] and [free]
    as builtins of its main function) has [ext_ok ex1], by [prog_safe_ok] and a computation.
  An [EF_external] or [EF_inline_asm] function of [p] keeps [ext_ok p] OPEN: CompCert defines its
  semantics only by the Parameters [external_functions_sem] and [inline_assembly_sem].
  No axiom of Events.v is used. *)

From Stdlib Require Import Permutation.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Builtins Events.
From compcert Require Import Smallstep Asm.
Require Import Bridge.PermExt Bridge.PermAsm.

Local Ltac eqs :=
  match goal with
  | [ H1: ?a = ?b, H2: ?a = ?c |- _ ] => rewrite H1 in H2; inv H2; eqs
  | _ => idtac
  end.

(** [Asm.semantics p] is determinate when every external function of [p] has Events.v's
    properties (CompCert's [Asm.semantics_determinate], at [p]'s external functions only). *)
Lemma asm_determinate_prog (p : Asm.program) :
  (forall ef, In ef (prog_efs p) -> extcall_properties (external_call ef) (ef_sig ef)) ->
  determinate (Asm.semantics p).
Proof.
  intros PR; constructor; simpl; intros.
  - (* determ *)
    inv H; inv H0; eqs.
    + split. constructor. auto.
    + discriminate.
    + discriminate.
    + match goal with
      | A1 : eval_builtin_args _ _ _ _ _ ?v1, A2 : eval_builtin_args _ _ _ _ _ ?v2 |- _ =>
          assert (v1 = v2) by (eapply eval_builtin_args_determ; eauto); subst v1
      end.
      match goal with
      | X1 : external_call ?e ?g ?va ?mm ?ta _ _, X2 : external_call ?e ?g ?va ?mm ?tb _ _
        |- match_traces _ ?ta ?tb /\ _ =>
          assert (IN : In e (prog_efs p)) by (eapply prog_efs_builtin; eauto);
          exploit (ec_determ (PR e IN)); [eexact X1 | eexact X2 | intros [A B]]
      end.
      split. auto. intros. destruct B; auto. subst. auto.
    + match goal with
      | A1 : extcall_arguments _ _ _ ?v1, A2 : extcall_arguments _ _ _ ?v2 |- _ =>
          assert (v1 = v2) by (eapply extcall_arguments_determ; eauto); subst v1
      end.
      match goal with
      | X1 : external_call ?e ?g ?va ?mm ?ta _ _, X2 : external_call ?e ?g ?va ?mm ?tb _ _
        |- match_traces _ ?ta ?tb /\ _ =>
          assert (IN : In e (prog_efs p)) by (eapply prog_efs_external; eauto);
          exploit (ec_determ (PR e IN)); [eexact X1 | eexact X2 | intros [A B]]
      end.
      split. auto. intros. destruct B; auto. subst. auto.
  - (* trace length *)
    red; intros; inv H; simpl.
    + lia.
    + match goal with
      | X : external_call ?e _ _ _ _ _ _ |- _ =>
          assert (IN : In e (prog_efs p)) by (eapply prog_efs_builtin; eauto);
          eapply (ec_trace_length (PR e IN)); eexact X
      end.
    + match goal with
      | X : external_call ?e _ _ _ _ _ _ |- _ =>
          assert (IN : In e (prog_efs p)) by (eapply prog_efs_external; eauto);
          eapply (ec_trace_length (PR e IN)); eexact X
      end.
  - (* initial states *)
    inv H; inv H0. f_equal. congruence.
  - (* final no step *)
    assert (NOTNULL: forall b ofs, Vnullptr <> Vptr b ofs).
    { intros; unfold Vnullptr; destruct Archi.ptr64; congruence. }
    inv H. red; intros; red; intros. inv H; rewrite H0 in *; eelim NOTNULL; eauto.
  - (* final states *)
    inv H; inv H0. congruence.
Qed.

(** The external functions whose semantics CompCert defines by proof: all but [EF_external] and
    [EF_inline_asm], and [EF_builtin] and [EF_runtime] only at a builtin that
    [lookup_builtin_function] knows. *)
Definition ef_safe (ef : external_function) : bool :=
  match ef with
  | EF_external _ _ | EF_inline_asm _ _ _ => false
  | EF_builtin name sg | EF_runtime name sg =>
      match lookup_builtin_function name sg with Some _ => true | None => false end
  | _ => true
  end.

(** A known builtin has Events.v's properties and [ext_zero]. *)
Lemma builtin_safe_ok name sg :
  match lookup_builtin_function name sg with Some _ => true | None => false end = true ->
  extcall_properties (builtin_or_external_sem name sg) sg /\ ext_zero (builtin_or_external_sem name sg).
Proof.
  unfold builtin_or_external_sem.
  destruct (lookup_builtin_function name sg) as [bf|] eqn:L; intros S; [|discriminate S].
  pose proof (lookup_builtin_function_sig _ _ _ L) as E. subst sg.
  split; [apply known_builtin_ok | apply ext_zero_known].
Qed.

(** Every [ef_safe] external function has Events.v's properties at its signature and [ext_zero]. *)
Lemma ef_safe_ok ef :
  ef_safe ef = true -> extcall_properties (external_call ef) (ef_sig ef) /\ ext_zero (external_call ef).
Proof.
  destruct ef as [name sg|name sg|name sg|chunk|chunk| | |sz al|kind txt targs|kind txt targ
                  |txt sg clb|kind txt targs]; cbn [ef_safe external_call ef_sig].
  - intros S; discriminate S.
  - apply builtin_safe_ok.
  - apply builtin_safe_ok.
  - intros _; split; [apply volatile_load_ok | apply ext_zero_vload].
  - intros _; split; [apply volatile_store_ok | apply ext_zero_vstore].
  - intros _; split; [apply extcall_malloc_ok | apply ext_zero_malloc].
  - intros _; split; [apply extcall_free_ok | apply ext_zero_free].
  - intros _; split; [apply extcall_memcpy_ok | apply ext_zero_memcpy].
  - intros _; split; [apply extcall_annot_ok | apply ext_zero_annot].
  - intros _; split; [apply extcall_annot_val_ok | apply ext_zero_annot_val].
  - intros S; discriminate S.
  - intros _; split; [apply extcall_debug_ok | apply ext_zero_debug].
Qed.

(** Every external function of [p] that is not [ef_safe] has Events.v's properties at its signature
    and [ext_zero]. *)
Definition ext_ok (p : Asm.program) : Prop :=
  forall ef, In ef (prog_efs p) -> ef_safe ef = false ->
  extcall_properties (external_call ef) (ef_sig ef) /\ ext_zero (external_call ef).

(** Under [ext_ok p] every external function of [p] has Events.v's properties and [ext_zero]. *)
Lemma ext_ok_all p : ext_ok p -> forall ef, In ef (prog_efs p) ->
  extcall_properties (external_call ef) (ef_sig ef) /\ ext_zero (external_call ef).
Proof.
  intros H ef IN. destruct (ef_safe ef) eqn:S; [exact (ef_safe_ok ef S) | exact (H ef IN S)].
Qed.

(** Every external function of [p] is [ef_safe] (a computation). *)
Definition prog_safe (p : Asm.program) : bool := forallb ef_safe (prog_efs p).

(** EVERY PROGRAM whose external functions are all [ef_safe] has [ext_ok]. *)
Theorem prog_safe_ok p : prog_safe p = true -> ext_ok p.
Proof.
  unfold prog_safe. intros S ef IN U. rewrite (proj1 (forallb_forall _ _) S ef IN) in U. discriminate U.
Qed.

(** EVERY PROGRAM: [ext_ok p] from PermExt.v's per-family premises at CompCert's two families
    ([ext_props_over], Events.v's [extcall_properties] at every member, and [ext_zero_over]; both
    OPEN there), by PermExt.v's [external_call_props] and [extcall_zero_delta_of_over]. *)
Lemma ext_ok_of_over p :
  ext_props_over external_functions_sem inline_assembly_sem ->
  ext_zero_over external_functions_sem inline_assembly_sem -> ext_ok p.
Proof. intros P Z ef _ _. exact (conj (external_call_props P ef) (extcall_zero_delta_of_over Z ef)). Qed.

(** Two programs whose definitions are a permutation of each other have the same external
    functions. *)
Lemma prog_efs_perm (p q : Asm.program) :
  Permutation (prog_defs p) (prog_defs q) -> forall ef, In ef (prog_efs q) -> In ef (prog_efs p).
Proof.
  intros P ef IN. unfold prog_efs in *. apply in_flat_map in IN. destruct IN as (d & D & E).
  apply in_flat_map. exists d. split; [exact (Permutation_in _ (Permutation_sym P) D) | exact E].
Qed.

(** ** NON-VACUITY *)

(** A main function that calls [memcpy] and [free] as builtins. *)
Definition ex1_main : Asm.function :=
  {| fn_sig := signature_main;
     fn_code := Pbuiltin (EF_memcpy 8 8) nil (@BR_none preg) :: Pbuiltin EF_free nil (@BR_none preg) :: Pret :: nil |}.

(** One program: an external [malloc] and [ex1_main]. *)
Definition ex1 : Asm.program :=
  {| prog_defs := (1%positive, Gfun (External EF_malloc)) :: (2%positive, Gfun (Internal ex1_main)) :: nil;
     prog_public := 2%positive :: nil;
     prog_main := 2%positive |}.

(** ONE PROGRAM: [ex1] has [ext_ok], and its external functions are [malloc], [memcpy] and [free]. *)
Lemma ex1_ok : ext_ok ex1 /\ prog_efs ex1 = EF_malloc :: EF_memcpy 8 8 :: EF_free :: nil.
Proof. split; [apply prog_safe_ok |]; reflexivity. Qed.

(** ** The Parameters at named functions *)

(** The (name, signature) pairs at which [external_call ef] is CompCert's Parameter
    [external_functions_sem]: an [EF_external], and an [EF_builtin] or [EF_runtime] that
    [lookup_builtin_function] does not know. *)
Definition ef_names (ef : external_function) : list (string * signature) :=
  match ef with
  | EF_external name sg => (name, sg) :: nil
  | EF_builtin name sg | EF_runtime name sg =>
      match lookup_builtin_function name sg with Some _ => nil | None => (name, sg) :: nil end
  | _ => nil
  end.

(** The (text, signature) pair at which [external_call ef] is CompCert's Parameter
    [inline_assembly_sem]: an [EF_inline_asm]. *)
Definition ef_asms (ef : external_function) : list (string * signature) :=
  match ef with EF_inline_asm txt sg _ => (txt, sg) :: nil | _ => nil end.

(** The pairs of the external functions of [p]. *)
Definition prog_names (p : Asm.program) : list (string * signature) := flat_map ef_names (prog_efs p).
Definition prog_asms (p : Asm.program) : list (string * signature) := flat_map ef_asms (prog_efs p).

(** EVERY PROGRAM: [ext_ok p] holds exactly when CompCert's two Parameters have Events.v's
    properties and [ext_zero] at the pairs of [p]: [external_functions_sem] at [prog_names p] and
    [inline_assembly_sem] at [prog_asms p]. *)
Theorem ext_ok_iff p : ext_ok p <->
  (forall name sg, In (name, sg) (prog_names p) ->
     extcall_properties (external_functions_sem name sg) sg /\ ext_zero (external_functions_sem name sg)) /\
  (forall txt sg, In (txt, sg) (prog_asms p) ->
     extcall_properties (inline_assembly_sem txt sg) sg /\ ext_zero (inline_assembly_sem txt sg)).
Proof.
  unfold ext_ok, prog_names, prog_asms. split.
  - intros H. split.
    + intros name sg IN. apply in_flat_map in IN. destruct IN as (ef & E & N).
      destruct ef; cbn [ef_names] in N; try contradiction.
      * destruct N as [N|[]]. inv N. exact (H _ E eq_refl).
      * destruct (lookup_builtin_function name0 sg0) eqn:L; [contradiction|].
        destruct N as [N|[]]. inv N. pose proof (H _ E) as X.
        cbn [ef_safe external_call ef_sig] in X. unfold builtin_or_external_sem in X. rewrite L in X. exact (X eq_refl).
      * destruct (lookup_builtin_function name0 sg0) eqn:L; [contradiction|].
        destruct N as [N|[]]. inv N. pose proof (H _ E) as X.
        cbn [ef_safe external_call ef_sig] in X. unfold builtin_or_external_sem in X. rewrite L in X. exact (X eq_refl).
    + intros txt sg IN. apply in_flat_map in IN. destruct IN as (ef & E & N).
      destruct ef; cbn [ef_asms] in N; try contradiction.
      destruct N as [N|[]]. inv N. exact (H _ E eq_refl).
  - intros [N A] ef E S.
    destruct ef as [name sg|name sg|name sg|chunk|chunk| | |sz al|kind txt targs|kind txt targ
                    |txt sg clb|kind txt targs]; cbn [ef_safe] in S; try discriminate S;
      cbn [external_call ef_sig].
    + apply N. apply in_flat_map. exists (EF_external name sg). split; [exact E | left; reflexivity].
    + unfold builtin_or_external_sem. destruct (lookup_builtin_function name sg) eqn:L; [discriminate S|].
      apply N. apply in_flat_map. exists (EF_builtin name sg).
      split; [exact E | cbn [ef_names]; rewrite L; left; reflexivity].
    + unfold builtin_or_external_sem. destruct (lookup_builtin_function name sg) eqn:L; [discriminate S|].
      apply N. apply in_flat_map. exists (EF_runtime name sg).
      split; [exact E | cbn [ef_names]; rewrite L; left; reflexivity].
    + apply A. apply in_flat_map. exists (EF_inline_asm txt sg clb). split; [exact E | left; reflexivity].
Qed.

(** A main function with a builtin that [lookup_builtin_function] does not know and an inline
    assembly. *)
Definition ex2_main : Asm.function :=
  {| fn_sig := signature_main;
     fn_code := Pbuiltin (EF_builtin "g"%string signature_main) nil (@BR_none preg)
                :: Pbuiltin (EF_inline_asm "nop"%string signature_main nil) nil (@BR_none preg) :: Pret :: nil |}.

(** One program: an external function [f] and [ex2_main]. *)
Definition ex2 : Asm.program :=
  {| prog_defs := (1%positive, Gfun (External (EF_external "f"%string signature_main)))
                  :: (2%positive, Gfun (Internal ex2_main)) :: nil;
     prog_public := 2%positive :: nil;
     prog_main := 2%positive |}.

(** ONE PROGRAM: the pairs of [ex2], by a computation; so [ext_ok ex2] holds exactly when
    [external_functions_sem] has both properties at [f] and [g] and [inline_assembly_sem] at [nop]
    ([ext_ok_iff]). *)
Lemma ex2_pairs : prog_names ex2 = ("f"%string, signature_main) :: ("g"%string, signature_main) :: nil /\
  prog_asms ex2 = ("nop"%string, signature_main) :: nil.
Proof. split; vm_compute; reflexivity. Qed.

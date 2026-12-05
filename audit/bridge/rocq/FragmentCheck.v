(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** Boolean checks of the bridge fragments.

    The fragments of the bridge are [Prop]s: [s5_fragment] (Access.v) on
    expressions, [args_fragment] and [head_fragment] (Statement.v) on call
    arguments and on the statement at the head of a state,
    [step1_fragment], [stmt_fragment] and [fundef_fragment] (Layout.v) on
    states, statements and function definitions.  This file gives each a
    boolean that a program's Clight literal can be checked with by
    computation, and its soundness: the boolean [true] implies the
    [Prop].  [bridge_check] (BridgeCheck.v) computes [stmt_fragment_b] at
    the reachable functions of a program, by [lazy] (compose/ToneEntry.v:
    0.47 s for all of [bridge_check] at tone's entry program; [vm_compute]
    and [cbv] evaluate the whole converted program first, its unary Lean
    [Nat] values included, and did not finish in 400 s).

    - [cast_float_free_b], [bool_int_b], [neg_int_b], [binarith_word_b]
      and [s5_binop_b]: the conditions of [s5_fragment] and
      [head_fragment] on the classification of types ([cast_float_free],
      [binarith_word] of Scalar.v; [classify_bool] and [classify_neg]
      outside their float cases; the operators of [s5_fragment], pointer
      [Oadd] at every element type included: [add_pointer_b], and the
      comparisons at the pointer cases of [classify_cmp]:
      [compare_pointer_b]).
    - [s5_fragment_b], [args_fragment_b], [head_fragment_b]: the three
      fragments on expressions, call arguments and head statements.
    - [state_head_b f s]: [step1_fragment] at [State f s k e le m] for
      every [k], [e], [le] and [m] ([state_head_b_sound]).
    - [stmt_fragment_b], [labeled_fragment_b], [fundef_fragment_b]: the
      fragments of statements, labeled statements and function
      definitions ([stmt_fragment_b_sound], [fundef_fragment_b_sound]).

    Each boolean is [false] outside the cases it accepts, and each
    soundness proof goes by case analysis on the boolean's own match,
    closing each accepted case with [tauto] on the facts the boolean
    gives: a fragment widened with new cases or new alternatives keeps the
    proofs valid (the booleans then accept the old cases only). *)
From Stdlib Require Import Bool.
From compcert Require Import Coqlib Integers AST Ctypes Cop Clight.
Require Import Bridge.Scalar Bridge.Access Bridge.Statement Bridge.Layout.

(** * Conditions on the classification of types *)

(** [cast_float_free] as a boolean. *)
Definition cast_float_free_b (c : classify_cast_cases) : bool :=
  match c with
  | cast_case_s2f | cast_case_f2s
  | cast_case_i2f _ | cast_case_i2s _ | cast_case_f2i _ _ | cast_case_s2i _ _
  | cast_case_f2bool | cast_case_s2bool
  | cast_case_l2f _ | cast_case_l2s _ | cast_case_f2l _ | cast_case_s2l _ => false
  | _ => true
  end.

Lemma cast_float_free_b_sound c : cast_float_free_b c = true -> cast_float_free c.
Proof. destruct c; cbn; first [discriminate | intros; exact I]. Qed.

(** [classify_bool] outside its float cases. *)
Definition bool_int_b (c : classify_bool_cases) : bool :=
  match c with bool_case_f | bool_case_s => false | _ => true end.

Lemma bool_int_b_sound c : bool_int_b c = true -> c <> bool_case_f /\ c <> bool_case_s.
Proof. destruct c; cbn; first [discriminate | intros _; split; discriminate]. Qed.

(** [classify_neg] outside its float cases. *)
Definition neg_int_b (c : classify_neg_cases) : bool :=
  match c with neg_case_f | neg_case_s => false | _ => true end.

Lemma neg_int_b_sound c : neg_int_b c = true -> c <> neg_case_f /\ c <> neg_case_s.
Proof. destruct c; cbn; first [discriminate | intros _; split; discriminate]. Qed.

(** [binarith_word] as a boolean. *)
Definition binarith_word_b (c : binarith_cases) : bool :=
  match c with bin_case_i _ | bin_case_l _ => true | _ => false end.

Lemma binarith_word_b_sound c : binarith_word_b c = true -> binarith_word c.
Proof. destruct c; cbn; first [discriminate | intros; exact I]. Qed.

(** A pointer [Oadd]: [add_element] is defined at the operand types. *)
Definition add_pointer_b (t1 t2 : type) : bool :=
  match add_element t1 t2 with Some _ => true | None => false end.

Lemma add_pointer_b_sound t1 t2 : add_pointer_b t1 t2 = true -> add_element t1 t2 <> None.
Proof. unfold add_pointer_b. destruct (add_element t1 t2); [intros _; discriminate | discriminate]. Qed.

(** A pointer comparison: [op] is one of the six comparisons and
    [classify_cmp] selects one of its pointer cases. *)
Definition compare_pointer_b (op : binary_operation) (t1 t2 : type) : bool :=
  match word_comparison op, classify_cmp t1 t2 with
  | None, _ | _, cmp_default => false
  | Some _, _ => true
  end.

Lemma compare_pointer_b_sound op t1 t2 : compare_pointer_b op t1 t2 = true ->
  word_comparison op <> None /\ classify_cmp t1 t2 <> cmp_default.
Proof.
  unfold compare_pointer_b. destruct (word_comparison op), (classify_cmp t1 t2);
    first [discriminate | intros _; split; discriminate].
Qed.

(** The binary operators of [s5_fragment] at the operand types [t1] and
    [t2]. *)
Definition s5_binop_b (op : binary_operation) (t1 t2 : type) : bool :=
  word_operation op && binarith_word_b (classify_binarith t1 t2) ||
  word_division op && binarith_word_b (classify_binarith t1 t2) ||
  match op with Oshl | Oshr => true | Oadd => add_pointer_b t1 t2 | _ => false end ||
  bitwise_operation op && binarith_word_b (classify_binarith t1 t2) ||
  compare_pointer_b op t1 t2.

Lemma s5_binop_b_sound op t1 t2 : s5_binop_b op t1 t2 = true ->
  word_operation op = true /\ binarith_word (classify_binarith t1 t2) \/
  word_division op = true /\ binarith_word (classify_binarith t1 t2) \/
  op = Oshl \/ op = Oshr \/ bitwise_operation op = true /\ binarith_word (classify_binarith t1 t2) \/
  op = Oadd /\ add_element t1 t2 <> None \/
  word_comparison op <> None /\ classify_cmp t1 t2 <> cmp_default.
Proof.
  unfold s5_binop_b. intros H.
  repeat match type of H with
  | (_ || _) = true => apply orb_prop in H; destruct H as [H|H]
  end;
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_prop in H; destruct H
  | H : binarith_word_b _ = true |- _ => apply binarith_word_b_sound in H
  | H : compare_pointer_b _ _ _ = true |- _ => apply compare_pointer_b_sound in H
  end;
  try tauto.
  destruct op; first [discriminate | tauto | apply add_pointer_b_sound in H; tauto].
Qed.

(** The facts a conjunction of the booleans above gives. *)
Ltac fragment_b_facts :=
  repeat match goal with
  | H : (_ && _) = true |- _ => apply andb_prop in H; destruct H
  | H : cast_float_free_b _ = true |- _ => apply cast_float_free_b_sound in H
  | H : bool_int_b _ = true |- _ => apply bool_int_b_sound in H
  | H : neg_int_b _ = true |- _ => apply neg_int_b_sound in H
  | H : s5_binop_b _ _ _ = true |- _ => apply s5_binop_b_sound in H
  end.

(** * Expressions, arguments and head statements *)

(** [s5_fragment] (Access.v) as a boolean. *)
Fixpoint s5_fragment_b (a : expr) : bool :=
  match a with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Etempvar _ _ | Evar _ _ => true
  | Eunop Onotbool a1 _ => bool_int_b (classify_bool (typeof a1)) && s5_fragment_b a1
  | Eunop Oneg a1 _ => neg_int_b (classify_neg (typeof a1)) && s5_fragment_b a1
  | Eunop Onotint a1 _ => s5_fragment_b a1
  | Eunop _ _ _ => false
  | Ebinop op a1 a2 _ =>
      s5_binop_b op (typeof a1) (typeof a2) && s5_fragment_b a1 && s5_fragment_b a2
  | Ecast a1 t => cast_float_free_b (classify_cast (typeof a1) t) && s5_fragment_b a1
  | Ederef a1 _ | Efield a1 _ _ => s5_fragment_b a1
  | Eaddrof a1 _ =>
      match a1 with
      | Ederef a2 _ | Efield a2 _ _ => s5_fragment_b a2
      | _ => true
      end
  | Esizeof _ _ | Ealignof _ _ => true
  end.

Fixpoint s5_fragment_b_sound (a : expr) : s5_fragment_b a = true -> s5_fragment a.
Proof.
  intros H. destruct a; cbn [s5_fragment_b] in H; try discriminate H;
    repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
    try discriminate H; cbn [s5_fragment]; fragment_b_facts;
    repeat match goal with H : s5_fragment_b _ = true |- _ => apply s5_fragment_b_sound in H end;
    tauto.
Qed.

(** [args_fragment] (Statement.v) as a boolean. *)
Fixpoint args_fragment_b (al : list expr) (tl : list type) : bool :=
  match al, tl with
  | nil, nil => true
  | a :: al', t :: tl' => s5_fragment_b a && cast_float_free_b (classify_cast (typeof a) t) && args_fragment_b al' tl'
  | _, _ => false
  end.

Lemma args_fragment_b_sound al : forall tl, args_fragment_b al tl = true -> args_fragment al tl.
Proof.
  induction al as [|a al IH]; intros [|t tl] H; cbn [args_fragment_b] in H; try discriminate H;
    cbn [args_fragment]; fragment_b_facts;
    repeat match goal with
    | H : s5_fragment_b _ = true |- _ => apply s5_fragment_b_sound in H
    | H : args_fragment_b _ _ = true |- _ => apply IH in H
    end;
    tauto.
Qed.

(** [head_fragment] (Statement.v) as a boolean. *)
Definition head_fragment_b (f : function) (st : statement) : bool :=
  match st with
  | Sskip | Ssequence _ _ | Sloop _ _ | Sbreak | Scontinue | Sreturn None | Slabel _ _ | Sgoto _ => true
  | Sset _ a => s5_fragment_b a
  | Sassign a1 a2 =>
      s5_fragment_b a1 && s5_fragment_b a2 && cast_float_free_b (classify_cast (typeof a2) (typeof a1))
  | Sifthenelse a _ _ => s5_fragment_b a && bool_int_b (classify_bool (typeof a))
  | Sreturn (Some a) => s5_fragment_b a && cast_float_free_b (classify_cast (typeof a) (fn_return f))
  | _ => false
  end.

Lemma head_fragment_b_sound f st : head_fragment_b f st = true -> head_fragment f st.
Proof.
  intros H. destruct st; cbn [head_fragment_b] in H; try discriminate H;
    repeat match type of H with context [match ?x with _ => _ end] => destruct x end;
    try discriminate H; cbn [head_fragment]; fragment_b_facts;
    repeat match goal with H : s5_fragment_b _ = true |- _ => apply s5_fragment_b_sound in H end;
    tauto.
Qed.

(** * States, statements and function definitions *)

(** [step1_fragment] at a [State] of [f] at the statement [s] (it reads
    only [f] and [s]). *)
Definition state_head_b (f : function) (s : statement) : bool :=
  match s with
  | Scall _ a al =>
      s5_fragment_b a &&
      match classify_fun (typeof a) with
      | fun_case_f tyargs _ _ => args_fragment_b al tyargs
      | fun_default => false
      end
  | Sswitch a _ => s5_fragment_b a
  | st => head_fragment_b f st
  end.

Lemma state_head_b_sound f s : state_head_b f s = true -> forall k e le m, step1_fragment (State f s k e le m).
Proof.
  intros H k e le m. destruct s; cbn [state_head_b] in H; cbn [step1_fragment];
    try (apply head_fragment_b_sound; exact H);
    fragment_b_facts;
    repeat match goal with Hm : context [match ?x with _ => _ end] |- _ => destruct x end;
    try discriminate;
    repeat match goal with
    | H : s5_fragment_b _ = true |- _ => apply s5_fragment_b_sound in H
    | H : args_fragment_b _ _ = true |- _ => apply args_fragment_b_sound in H
    end;
    tauto.
Qed.

(** [stmt_fragment] and [labeled_fragment] (Layout.v) as booleans. *)
Fixpoint stmt_fragment_b (f : function) (s : statement) : bool :=
  state_head_b f s &&
  match s with
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => stmt_fragment_b f s1 && stmt_fragment_b f s2
  | Slabel _ s1 => stmt_fragment_b f s1
  | Sswitch _ sl => labeled_fragment_b f sl
  | _ => true
  end
with labeled_fragment_b (f : function) (sl : labeled_statements) : bool :=
  match sl with
  | LSnil => true
  | LScons _ s sl1 => stmt_fragment_b f s && labeled_fragment_b f sl1
  end.

Fixpoint stmt_fragment_b_sound f s {struct s} : stmt_fragment_b f s = true -> stmt_fragment f s
with labeled_fragment_b_sound f sl {struct sl} : labeled_fragment_b f sl = true -> labeled_fragment f sl.
Proof.
  - intros H. destruct s; cbn [stmt_fragment_b] in H; apply andb_prop in H; destruct H as [Hh H];
      pose proof (state_head_b_sound _ _ Hh) as Hs; cbn [stmt_fragment]; split; try exact Hs; fragment_b_facts;
      repeat match goal with
      | H : stmt_fragment_b _ _ = true |- _ => apply stmt_fragment_b_sound in H
      | H : labeled_fragment_b _ _ = true |- _ => apply labeled_fragment_b_sound in H
      end;
      tauto.
  - intros H. destruct sl; cbn [labeled_fragment_b] in H; cbn [labeled_fragment]; [exact I|].
    fragment_b_facts.
    repeat match goal with
    | H : stmt_fragment_b _ _ = true |- _ => apply stmt_fragment_b_sound in H
    | H : labeled_fragment_b _ _ = true |- _ => apply labeled_fragment_b_sound in H
    end.
    tauto.
Qed.

(** [fundef_fragment] (Layout.v) as a boolean. *)
Definition fundef_fragment_b (fd : fundef) : bool :=
  match fd with Internal f => stmt_fragment_b f (fn_body f) | External _ _ _ _ => true end.

Lemma fundef_fragment_b_sound fd : fundef_fragment_b fd = true -> fundef_fragment fd.
Proof. destruct fd as [f|]; cbn; [apply stmt_fragment_b_sound | intros; exact I]. Qed.

Check s5_fragment_b_sound.
Check head_fragment_b_sound.
Check stmt_fragment_b_sound.
Check fundef_fragment_b_sound.
Print Assumptions stmt_fragment_b_sound.
Print Assumptions fundef_fragment_b_sound.

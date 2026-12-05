(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * [Sskip] and the grouping of sequences keep the behaviour (C4 class "skip/sequence")

    [FrontendCompare.norm_list s] lists the statements of [s] with every [Sskip] removed and
    every [Ssequence] flattened, each statement normalized inside; [norm_function f]
    replaces the body of [f] by [build_seq (norm_list (fn_body f))].  [match_prog p tp]
    ([Temps.match_by sk_fundef]): [tp] has the definitions of [p] in the same order under
    the same names, the same variables, external functions, public names, main and
    composite environment, and each internal function [f] of [p] and [tf] of [tp] have
    [norm_function f = norm_function tf] (the same return type, calling convention,
    parameters, local variables and temporaries, and the same body after the
    normalization).

    [skip_sim]: for all programs [p] and [tp] with [match_prog p tp], a forward simulation
    from [Clight.semantics1 p] to [Clight.semantics1 tp] (external calls by [Temps.ext_match]).  It
    stutters: a step of [Ssequence], of [Sskip] before a statement, or of [Sbreak] or
    [Scontinue] past a statement is matched by no step ([measure] decreases), and before
    each other step the target takes its own such steps ([admin_star]).  Related states
    have the same memory, local variables and temporaries and the same [key]: the
    statements still to run, normalized, with the statements after a [break] or
    [continue] dropped.  [match_norm] and [match_norm_rev]: [match_prog p (norm_prog p)]
    and [match_prog (norm_prog p) p] for every [p], where [norm_prog] applies
    [norm_function] to every internal function.

    [check_norm p tp := Temps.check_prog (norm_prog p) (norm_prog tp)] checks both classes
    (temporaries and skip/sequence) together.  [check_norm_sim], for all programs: if
    [check_norm p tp = true], a forward simulation from [p] to [tp], composed of [skip_sim]
    to [norm_prog p], [Temps.check_sim] to [norm_prog tp] and [skip_sim] back to [tp].  Only
    CompCert 3.18's dual-licensed Clight, Cop, Ctypes and common/ definitions are used. *)

From compcert Require Import Coqlib Maps Errors Integers AST Values Memory Globalenvs
  Smallstep Linking Ctypes Cop Clight.
From compcert Require Events.
From Frontend Require FrontendCompare Temps.
Import ListNotations.

Local Notation norm_list := FrontendCompare.norm_list.
Local Notation norm_lseq := FrontendCompare.norm_lseq.
Local Notation build_seq := FrontendCompare.build_seq.
Local Notation norm_seq := FrontendCompare.norm_seq.
Local Notation norm_function := FrontendCompare.norm_function.
Local Notation E0 := Events.E0.

(** * The normalization is idempotent *)

Lemma build_cons : forall x y l, build_seq (x :: y :: l) = Ssequence x (build_seq (y :: l)).
Proof. reflexivity. Qed.

Lemma norm_build : forall l, norm_list (build_seq l) = flat_map norm_list l.
Proof.
  induction l as [|x l IH]; [reflexivity|].
  destruct l as [|y l].
  - simpl. rewrite app_nil_r. reflexivity.
  - rewrite build_cons.
    change (norm_list (Ssequence x (build_seq (y :: l))))
      with (norm_list x ++ norm_list (build_seq (y :: l))).
    rewrite IH. reflexivity.
Qed.

(** An element of a normal list is its own normal list. *)
Definition atom (x : statement) : Prop := norm_list x = [x].

Lemma flat_atom : forall l, Forall atom l -> flat_map norm_list l = l.
Proof.
  induction 1 as [|x l A _ IH]; [reflexivity|].
  simpl. unfold atom in A. rewrite A, IH. reflexivity.
Qed.

Lemma norm_atom :
  (forall s, Forall atom (norm_list s)) /\ (forall ls, norm_lseq (norm_lseq ls) = norm_lseq ls).
Proof.
  apply (Temps.stmt_ls_ind (fun s => Forall atom (norm_list s))
                           (fun ls => norm_lseq (norm_lseq ls) = norm_lseq ls));
    intros; cbn [FrontendCompare.norm_list FrontendCompare.norm_lseq];
    try solve [repeat constructor].
  - apply Forall_app; split; assumption.
  - constructor; [|constructor]. unfold atom; cbn [FrontendCompare.norm_list].
    rewrite !norm_build, !flat_atom by assumption. reflexivity.
  - constructor; [|constructor]. unfold atom; cbn [FrontendCompare.norm_list].
    rewrite !norm_build, !flat_atom by assumption. reflexivity.
  - constructor; [|constructor]. unfold atom; cbn [FrontendCompare.norm_list].
    match goal with H : norm_lseq (norm_lseq _) = _ |- _ => rewrite H end. reflexivity.
  - constructor; [|constructor]. unfold atom; cbn [FrontendCompare.norm_list].
    rewrite norm_build, flat_atom by assumption. reflexivity.
  - rewrite norm_build, flat_atom by assumption.
    match goal with H : norm_lseq (norm_lseq _) = _ |- _ => rewrite H end. reflexivity.
Qed.

Lemma norm_idem : forall s, norm_list (norm_seq s) = norm_list s.
Proof.
  intros s. unfold FrontendCompare.norm_seq. rewrite norm_build. apply flat_atom, norm_atom.
Qed.

Lemma seq_eq : forall a b, norm_seq a = norm_seq b -> norm_list a = norm_list b.
Proof. intros a b E. rewrite <- (norm_idem a), <- (norm_idem b), E. reflexivity. Qed.

Lemma norm_seq_idem : forall s, norm_seq (norm_seq s) = norm_seq s.
Proof.
  intros s. change (build_seq (norm_list (norm_seq s)) = norm_seq s). rewrite norm_idem.
  reflexivity.
Qed.

Lemma norm_function_idem : forall f, norm_function (norm_function f) = norm_function f.
Proof.
  intros f. unfold FrontendCompare.norm_function at 1. cbn [fn_return fn_callconv fn_params
  fn_vars fn_temps fn_body FrontendCompare.norm_function]. rewrite norm_seq_idem. reflexivity.
Qed.

(** The fields of two functions with the same normal form. *)
Lemma nf_fields : forall f tf, norm_function f = norm_function tf ->
  fn_return tf = fn_return f /\ fn_callconv tf = fn_callconv f /\ fn_params tf = fn_params f /\
  fn_vars tf = fn_vars f /\ fn_temps tf = fn_temps f /\ norm_list (fn_body tf) = norm_list (fn_body f).
Proof.
  intros [r c ps vs ts b] [r' c' ps' vs' ts' b'] E.
  unfold FrontendCompare.norm_function in E; cbn in E.
  injection E as E1 E2 E3 E4 E5 E6; subst; cbn.
  repeat split. symmetry. apply seq_eq. exact E6.
Qed.

(** [switch]: the selected cases of the normalized cases are the normalized selected cases. *)

Lemma select_default_norm : forall sl,
  select_switch_default (norm_lseq sl) = norm_lseq (select_switch_default sl).
Proof. induction sl as [|[c|] s sl IH]; simpl; auto. Qed.

Lemma select_case_norm : forall n sl,
  select_switch_case n (norm_lseq sl) = option_map norm_lseq (select_switch_case n sl).
Proof. induction sl as [|[c|] s sl IH]; simpl; auto. destruct (zeq c n); simpl; auto. Qed.

Lemma select_norm : forall n sl, select_switch n (norm_lseq sl) = norm_lseq (select_switch n sl).
Proof.
  intros n sl. unfold select_switch. rewrite select_case_norm, select_default_norm.
  destruct (select_switch_case n sl); reflexivity.
Qed.

Lemma seq_of_norm : forall sl,
  norm_list (seq_of_labeled_statement (norm_lseq sl)) = norm_list (seq_of_labeled_statement sl).
Proof.
  induction sl as [|c s sl IH]; [reflexivity|].
  cbn [FrontendCompare.norm_lseq seq_of_labeled_statement FrontendCompare.norm_list].
  rewrite norm_build, flat_atom by apply norm_atom. rewrite IH. reflexivity.
Qed.

Lemma switch_eq : forall n sl sl', norm_lseq sl = norm_lseq sl' ->
  norm_list (seq_of_labeled_statement (select_switch n sl)) =
  norm_list (seq_of_labeled_statement (select_switch n sl')).
Proof.
  intros n sl sl' E.
  rewrite <- (seq_of_norm (select_switch n sl)), <- (seq_of_norm (select_switch n sl')),
    <- !select_norm, E. reflexivity.
Qed.

(** * The normal form of a continuation

    [nk k] normalizes every statement in [k]; [push] drops the statements after a [break] or
    [continue] ([strip]), which never run. [key s k] is the normal form of the state's
    statement [s] followed by [k]. *)

Fixpoint strip (k : cont) : cont := match k with Kseq _ k => strip k | _ => k end.

Definition push (x : statement) (k : cont) : cont :=
  match x with Sbreak | Scontinue => Kseq x (strip k) | _ => Kseq x k end.

Definition pushl (l : list statement) (k : cont) : cont := fold_right push k l.

Fixpoint nk (k : cont) : cont :=
  match k with
  | Kstop => Kstop
  | Kseq s k => pushl (norm_list s) (nk k)
  | Kloop1 s1 s2 k => Kloop1 (norm_seq s1) (norm_seq s2) (nk k)
  | Kloop2 s1 s2 k => Kloop2 (norm_seq s1) (norm_seq s2) (nk k)
  | Kswitch k => Kswitch (nk k)
  | Kcall o f e le k => Kcall o (norm_function f) e le (nk k)
  end.

Definition key (s : statement) (k : cont) : cont := pushl (norm_list s) (nk k).

Lemma strip_strip : forall k, strip (strip k) = strip k.
Proof. induction k; simpl; auto. Qed.

Lemma strip_push : forall x k, strip (push x k) = strip k.
Proof. intros [] k; simpl; auto using strip_strip. Qed.

Lemma strip_pushl : forall l k, strip (pushl l k) = strip k.
Proof. induction l as [|x l IH]; intros k; simpl; [reflexivity|]. rewrite strip_push. auto. Qed.

Lemma pushl_app : forall l1 l2 k, pushl (l1 ++ l2) k = pushl l1 (pushl l2 k).
Proof. intros. unfold pushl. apply fold_right_app. Qed.

Lemma call_strip : forall k, call_cont (strip k) = call_cont k.
Proof. induction k; simpl; auto. Qed.

Lemma call_pushl : forall l k, call_cont (pushl l k) = call_cont k.
Proof.
  induction l as [|x l IH]; intros k; simpl; [reflexivity|].
  destruct x; simpl; rewrite ?call_strip; auto.
Qed.

Lemma nk_call : forall k, nk (call_cont k) = call_cont (nk k).
Proof. induction k; simpl; auto. rewrite call_pushl. auto. Qed.

Lemma call_is_call : forall k, is_call_cont (call_cont k).
Proof. induction k; simpl; auto. Qed.

Lemma nk_strip : forall k, nk (strip k) = strip (nk k).
Proof. induction k; simpl; auto. rewrite strip_pushl. auto. Qed.

Lemma nk_push : forall x k, nk (push x k) = pushl (norm_list x) (nk k).
Proof.
  intros [] k; try reflexivity; cbn [push nk FrontendCompare.norm_list pushl fold_right];
    rewrite nk_strip, strip_strip; reflexivity.
Qed.

Lemma nk_pushl : forall l k, nk (pushl l k) = pushl (flat_map norm_list l) (nk k).
Proof.
  induction l as [|x l IH]; intros k; [reflexivity|].
  change (nk (push x (pushl l k)) = pushl (norm_list x ++ flat_map norm_list l) (nk k)).
  rewrite nk_push, IH, pushl_app. reflexivity.
Qed.

Lemma key_seq : forall s1 s2 k, key s1 (Kseq s2 k) = key (Ssequence s1 s2) k.
Proof. intros. unfold key. simpl. rewrite pushl_app. reflexivity. Qed.

Lemma key_brk : forall x s k, x = Sbreak \/ x = Scontinue -> key x (Kseq s k) = key x k.
Proof. intros x s k [-> | ->]; unfold key; simpl; rewrite strip_pushl; reflexivity. Qed.

(** * [goto]: the label search sees only the normal form

    [flk lbl s k] is the [key] of the state that [find_label] finds; [fll] searches a normal
    list. [fl_norm]: [flk lbl s k = fll lbl (norm_list s) k], and [fll] depends on [k] only
    through [nk k]. *)

Definition orelse {A} (o1 o2 : option A) : option A :=
  match o1 with Some x => Some x | None => o2 end.

Definition flk (lbl : label) (s : statement) (k : cont) : option cont :=
  option_map (fun r => key (fst r) (snd r)) (find_label lbl s k).

Definition flk_ls (lbl : label) (ls : labeled_statements) (k : cont) : option cont :=
  option_map (fun r => key (fst r) (snd r)) (find_label_ls lbl ls k).

Fixpoint fll (lbl : label) (l : list statement) (k : cont) : option cont :=
  match l with
  | [] => None
  | x :: rest => orelse (flk lbl x (pushl rest k)) (fll lbl rest k)
  end.

Section LABEL.
Variable lbl : label.

Lemma flk_seq : forall s1 s2 k,
  flk lbl (Ssequence s1 s2) k = orelse (flk lbl s1 (Kseq s2 k)) (flk lbl s2 k).
Proof. intros. unfold flk; simpl. destruct (find_label lbl s1 (Kseq s2 k)); reflexivity. Qed.

Lemma flk_ite : forall a s1 s2 k,
  flk lbl (Sifthenelse a s1 s2) k = orelse (flk lbl s1 k) (flk lbl s2 k).
Proof. intros. unfold flk; simpl. destruct (find_label lbl s1 k); reflexivity. Qed.

Lemma flk_loop : forall s1 s2 k, flk lbl (Sloop s1 s2) k =
  orelse (flk lbl s1 (Kloop1 s1 s2 k)) (flk lbl s2 (Kloop2 s1 s2 k)).
Proof. intros. unfold flk; simpl. destruct (find_label lbl s1 (Kloop1 s1 s2 k)); reflexivity. Qed.

Lemma flk_switch : forall a ls k, flk lbl (Sswitch a ls) k = flk_ls lbl ls (Kswitch k).
Proof. reflexivity. Qed.

Lemma flk_label : forall l s k, flk lbl (Slabel l s) k =
  if ident_eq lbl l then Some (key s k) else flk lbl s k.
Proof. intros. unfold flk; simpl. destruct (ident_eq lbl l); reflexivity. Qed.

Lemma flk_cons : forall c s ls k, flk_ls lbl (LScons c s ls) k =
  orelse (flk lbl s (Kseq (seq_of_labeled_statement ls) k)) (flk_ls lbl ls k).
Proof.
  intros. unfold flk, flk_ls; simpl.
  destruct (find_label lbl s (Kseq (seq_of_labeled_statement ls) k)); reflexivity.
Qed.

Lemma flk_nk :
  (forall s k k', nk k = nk k' -> flk lbl s k = flk lbl s k') /\
  (forall ls k k', nk k = nk k' -> flk_ls lbl ls k = flk_ls lbl ls k').
Proof.
  apply (Temps.stmt_ls_ind (fun s => forall k k', nk k = nk k' -> flk lbl s k = flk lbl s k')
           (fun ls => forall k k', nk k = nk k' -> flk_ls lbl ls k = flk_ls lbl ls k'));
    intros; try reflexivity.
  - rewrite !flk_seq. f_equal; auto. apply H. simpl. congruence.
  - rewrite !flk_ite. f_equal; auto.
  - rewrite !flk_loop. f_equal; [apply H | apply H0]; simpl; congruence.
  - rewrite !flk_switch. apply H. simpl. congruence.
  - rewrite !flk_label. destruct (ident_eq lbl l); auto. unfold key. rewrite H0. reflexivity.
  - rewrite !flk_cons. f_equal; auto. apply H. simpl. congruence.
Qed.

Lemma orelse_none : forall {A} (o : option A), orelse o None = o.
Proof. intros A []; reflexivity. Qed.

Lemma orelse_assoc : forall {A} (a b c : option A), orelse (orelse a b) c = orelse a (orelse b c).
Proof. intros A [] b c; reflexivity. Qed.

Lemma fll_app : forall l1 l2 k, fll lbl (l1 ++ l2) k = orelse (fll lbl l1 (pushl l2 k)) (fll lbl l2 k).
Proof.
  induction l1 as [|x l1 IH]; intros l2 k; [reflexivity|].
  simpl. rewrite pushl_app, IH, orelse_assoc. reflexivity.
Qed.

Lemma fll_nk : forall l k k', nk k = nk k' -> fll lbl l k = fll lbl l k'.
Proof.
  induction l as [|x l IH]; intros k k' E; [reflexivity|].
  simpl. f_equal; [|auto]. apply (proj1 flk_nk). rewrite !nk_pushl, E. reflexivity.
Qed.

Lemma fll_one : forall x k, fll lbl [x] k = flk lbl x k.
Proof. intros. simpl. apply orelse_none. Qed.

Lemma fll_build : forall l k, flk lbl (build_seq l) k = fll lbl l k.
Proof.
  induction l as [|x l IH]; intros k; [reflexivity|].
  destruct l as [|y l].
  - rewrite fll_one. reflexivity.
  - rewrite build_cons, flk_seq, IH.
    change (fll lbl (x :: y :: l) k)
      with (orelse (flk lbl x (pushl (y :: l) k)) (fll lbl (y :: l) k)).
    f_equal. apply (proj1 flk_nk).
    change (pushl (norm_list (build_seq (y :: l))) (nk k) = nk (pushl (y :: l) k)).
    rewrite norm_build, nk_pushl. reflexivity.
Qed.

Lemma fl_norm :
  (forall s k, flk lbl s k = fll lbl (norm_list s) k) /\
  (forall ls k, flk_ls lbl ls k = flk_ls lbl (norm_lseq ls) k).
Proof.
  apply (Temps.stmt_ls_ind (fun s => forall k, flk lbl s k = fll lbl (norm_list s) k)
           (fun ls => forall k, flk_ls lbl ls k = flk_ls lbl (norm_lseq ls) k));
    intros; try reflexivity;
    cbn [FrontendCompare.norm_list FrontendCompare.norm_lseq]; rewrite ?fll_one.
  - rewrite flk_seq, fll_app, H, H0. f_equal. apply fll_nk.
    cbn [nk]. rewrite nk_pushl, flat_atom by apply norm_atom. reflexivity.
  - rewrite !flk_ite, !fll_build, H, H0. reflexivity.
  - rewrite !flk_loop, !fll_build, H, H0. f_equal; apply fll_nk; cbn [nk];
      change (build_seq (norm_list s)) with (norm_seq s);
      change (build_seq (norm_list s0)) with (norm_seq s0);
      rewrite !norm_seq_idem; reflexivity.
  - rewrite !flk_switch. apply H.
  - rewrite !flk_label. destruct (ident_eq lbl l).
    + unfold key. change (build_seq (norm_list s)) with (norm_seq s). rewrite norm_idem.
      reflexivity.
    + rewrite fll_build. apply H.
  - rewrite !flk_cons, fll_build, H, H0. f_equal. apply fll_nk. cbn [nk].
    rewrite seq_of_norm. reflexivity.
Qed.

Lemma find_label_sk : forall b b' k k' s1 k1,
  norm_list b = norm_list b' -> nk k = nk k' -> find_label lbl b k = Some (s1, k1) ->
  exists s2 k2, find_label lbl b' k' = Some (s2, k2) /\ key s1 k1 = key s2 k2.
Proof.
  intros b b' k k' s1 k1 B K F.
  assert (E : flk lbl b k = flk lbl b' k').
  { rewrite (proj1 fl_norm b k), (proj1 fl_norm b' k'), B. apply fll_nk. exact K. }
  unfold flk in E. rewrite F in E.
  destruct (find_label lbl b' k') as [[s2 k2]|]; simpl in E; [|discriminate].
  injection E as E. eauto.
Qed.

End LABEL.

(** * The steps that the target need not match *)

Definition noseq (k : cont) : Prop := match k with Kseq _ _ => False | _ => True end.

(** [settled s k]: no step of [Ssequence], of [Sskip] before a statement, or of [Sbreak] or
    [Scontinue] past a statement applies to [s] in [k]. *)
Definition settled (s : statement) (k : cont) : Prop :=
  match s with
  | Ssequence _ _ => False
  | Sskip | Sbreak | Scontinue => noseq k
  | _ => True
  end.

(** The first element of [norm_list s] when [s] is settled and not [Sskip]. *)
Definition head_of (s : statement) : statement :=
  match s with
  | Sifthenelse a s1 s2 => Sifthenelse a (norm_seq s1) (norm_seq s2)
  | Sloop s1 s2 => Sloop (norm_seq s1) (norm_seq s2)
  | Sswitch a ls => Sswitch a (norm_lseq ls)
  | Slabel l s => Slabel l (norm_seq s)
  | _ => s
  end.

Local Open Scope nat_scope.

Fixpoint ssize (s : statement) : nat :=
  match s with Ssequence a b => S (S (ssize a + ssize b)) | _ => 1 end.

Fixpoint ksize (k : cont) : nat :=
  match k with Kseq s k => S (ssize s + ksize k) | _ => O end.

(** It decreases on every step that the target does not match. *)
Definition measure (S : state) : nat :=
  match S with State _ s k _ _ _ => ssize s + ksize k | _ => O end.

Lemma ssize_pos : forall s, 1 <= ssize s.
Proof. destruct s; simpl; lia. Qed.

Lemma key_eq : forall s s' k k', norm_list s = norm_list s' -> nk k = nk k' -> key s k = key s' k'.
Proof. intros. unfold key. congruence. Qed.

(** From every state, in any global environment, the steps of [Ssequence], [Sskip] before a
    statement and [Sbreak] or [Scontinue] past a statement reach a settled state with the
    same [key]. *)
Lemma admin_star : forall g n f s k e le m, ssize s + ksize k <= n ->
  exists s0 k0, star step1 g (State f s k e le m) E0 (State f s0 k0 e le m) /\
    settled s0 k0 /\ key s0 k0 = key s k.
Proof.
  intros g n; induction n as [|n IH]; intros f s k e le m N.
  { pose proof (ssize_pos s). lia. }
  assert (STOP : settled s k -> exists s0 k0,
    star step1 g (State f s k e le m) E0 (State f s0 k0 e le m) /\ settled s0 k0 /\
      key s0 k0 = key s k).
  { intros ST. exists s, k. split; [apply star_refl | split; [exact ST | reflexivity]]. }
  destruct s as [| | | | |s1 s2| | | | | | | |]; try (apply STOP; exact I).
  - destruct k as [|s2 k| | | |]; try (apply STOP; exact I).
    destruct (IH f s2 k e le m) as (s0 & k0 & A & B & C); [cbn [ssize ksize] in N; lia|].
    exists s0, k0. split; [eapply star_left; [apply step_skip_seq | exact A | reflexivity]|].
    split; [exact B|]. rewrite C. reflexivity.
  - destruct (IH f s1 (Kseq s2 k) e le m) as (s0 & k0 & A & B & C);
      [cbn [ssize ksize] in N |- *; lia|].
    exists s0, k0. split; [eapply star_left; [apply step_seq | exact A | reflexivity]|].
    split; [exact B|]. rewrite C. apply key_seq.
  - destruct k as [|s2 k| | | |]; try (apply STOP; exact I).
    destruct (IH f Sbreak k e le m) as (s0 & k0 & A & B & C); [cbn [ssize ksize] in N |- *; lia|].
    exists s0, k0. split; [eapply star_left; [apply step_break_seq | exact A | reflexivity]|].
    split; [exact B|]. rewrite C. symmetry. apply key_brk. auto.
  - destruct k as [|s2 k| | | |]; try (apply STOP; exact I).
    destruct (IH f Scontinue k e le m) as (s0 & k0 & A & B & C);
      [cbn [ssize ksize] in N |- *; lia|].
    exists s0, k0. split; [eapply star_left; [apply step_continue_seq | exact A | reflexivity]|].
    split; [exact B|]. rewrite C. symmetry. apply key_brk. auto.
Qed.

Lemma key_settled : forall s k, settled s k ->
  (s = Sskip /\ key s k = nk k /\ noseq (nk k)) \/ key s k = Kseq (head_of s) (nk k).
Proof.
  intros s k ST. destruct s; cbn [settled] in ST; try contradiction; try (right; reflexivity).
  - left. split; [reflexivity | split; [reflexivity|]]. destruct k; cbn in ST |- *; tauto.
  - right. destruct k; cbn [noseq] in ST; try contradiction; reflexivity.
  - right. destruct k; cbn [noseq] in ST; try contradiction; reflexivity.
Qed.

(** Two settled states with the same [key] have the same head statement up to the
    normalization and the same normalized continuation. *)
Lemma key_match : forall s k s' k', settled s k -> settled s' k' -> key s k = key s' k' ->
  head_of s = head_of s' /\ nk k = nk k'.
Proof.
  intros s k s' k' A B K.
  destruct (key_settled s k A) as [(S1 & K1 & N1) | K1];
  destruct (key_settled s' k' B) as [(S2 & K2 & N2) | K2]; rewrite K1, K2 in K.
  - subst. split; [reflexivity | exact K].
  - rewrite K in N1. cbn [noseq] in N1. contradiction.
  - rewrite <- K in N2. cbn [noseq] in N2. contradiction.
  - injection K as D E. split; assumption.
Qed.

(** A step of the target from a settled state with the right head, preceded by the target's
    own unmatched steps. *)
Lemma lift : forall g f' s k s' k' e le m t (P : state -> Prop),
  key s k = key s' k' -> settled s k ->
  (forall s0 k0, settled s0 k0 -> head_of s = head_of s0 -> nk k = nk k0 ->
     exists R, step1 g (State f' s0 k0 e le m) t R /\ P R) ->
  exists R, plus step1 g (State f' s' k' e le m) t R /\ P R.
Proof.
  intros g f' s k s' k' e le m t P K ST H.
  destruct (admin_star g _ f' s' k' e le m (le_n _)) as (s0 & k0 & A & B & C).
  destruct (key_match s k s0 k0 ST B (eq_trans K (eq_sym C))) as [D E].
  destruct (H s0 k0 B D E) as (R & F & G).
  exists R. split; [eapply star_plus_trans; [exact A | apply plus_one; exact F | reflexivity] | exact G].
Qed.

Lemma call_noseq : forall k, is_call_cont k -> noseq k.
Proof. destruct k; simpl; tauto. Qed.

Lemma call_nk : forall k k', is_call_cont k -> nk k = nk k' -> noseq k' -> is_call_cont k'.
Proof.
  intros k k' A E B. destruct k; cbn [is_call_cont] in A; try contradiction;
    destruct k'; cbn [noseq nk is_call_cont] in *; try contradiction; try discriminate; exact I.
Qed.

(** * The simulation *)

Inductive sk_fundef : fundef -> fundef -> Prop :=
  | sk_internal : forall f tf, norm_function f = norm_function tf ->
      sk_fundef (Internal f) (Internal tf)
  | sk_external : forall ef targs tres cc,
      sk_fundef (External ef targs tres cc) (External ef targs tres cc).

Definition match_prog : program -> program -> Prop := Temps.match_by sk_fundef.

Lemma rn_id : forall a, Temps.rn (fun x => x) a = a.
Proof. induction a; cbn [Temps.rn]; congruence. Qed.

Lemma map_rn_id : forall al, map (Temps.rn (fun x => x)) al = al.
Proof. induction al as [|a al IH]; cbn [map]; [reflexivity|]. rewrite rn_id, IH. reflexivity. Qed.

Inductive match_states : state -> state -> Prop :=
  | ms_state : forall f f' s k s' k' e le m,
      norm_function f = norm_function f' -> key s k = key s' k' ->
      match_states (State f s k e le m) (State f' s' k' e le m)
  | ms_call : forall fd fd' args k k' m,
      sk_fundef fd fd' -> nk k = nk k' -> is_call_cont k -> is_call_cont k' ->
      match_states (Callstate fd args k m) (Callstate fd' args k' m)
  | ms_return : forall v k k' m,
      nk k = nk k' -> is_call_cont k -> is_call_cont k' ->
      match_states (Returnstate v k m) (Returnstate v k' m).

Ltac shape :=
  match goal with
  | D : head_of _ = head_of ?s0 |- _ =>
      destruct s0; cbn [head_of] in D; try discriminate; try (injection D; intros); subst
  end.

Ltac kshape :=
  match goal with
  | E : nk _ = nk ?k0, ST : settled _ ?k0 |- _ =>
      destruct k0; cbn [settled noseq] in ST; try contradiction; cbn [nk] in E;
      try discriminate; injection E; intros; subst
  end.

Section SIM.

Variables p tp : program.
Hypothesis TR : match_prog p tp.

Let ge := globalenv p.
Let tge : genv := Build_genv (Genv.globalenv tp) (genv_cenv ge).

Lemma type_of_fundef_sk : forall fd tfd, sk_fundef fd tfd -> type_of_fundef tfd = type_of_fundef fd.
Proof.
  intros fd tfd H; destruct H as [f tf N|]; simpl; auto.
  destruct (nf_fields _ _ N) as (R & C & P & _). unfold type_of_function. congruence.
Qed.

Lemma eval_expr_tr : forall e le m a v, eval_expr ge e le m a v -> eval_expr tge e le m a v.
Proof.
  intros e le m a v H. rewrite <- (rn_id a).
  exact (Temps.eval_expr_rn _ _ _ TR _ _ _ _ _ (fun _ => eq_refl) _ _ H).
Qed.

Lemma eval_lvalue_tr : forall e le m a b ofs bf,
  eval_lvalue ge e le m a b ofs bf -> eval_lvalue tge e le m a b ofs bf.
Proof.
  intros e le m a b ofs bf H. rewrite <- (rn_id a).
  exact (Temps.eval_lvalue_rn _ _ _ TR _ _ _ _ _ (fun _ => eq_refl) _ _ _ _ H).
Qed.

Lemma eval_exprlist_tr : forall e le m al tys vs,
  eval_exprlist ge e le m al tys vs -> eval_exprlist tge e le m al tys vs.
Proof.
  intros e le m al tys vs H. rewrite <- (map_rn_id al).
  exact (Temps.eval_exprlist_rn _ _ _ TR _ _ _ _ _ (fun _ => eq_refl) _ _ _ H).
Qed.

Lemma function_entry_sk : forall f tf vargs m e le m',
  norm_function f = norm_function tf -> function_entry1 ge f vargs m e le m' ->
  function_entry1 tge tf vargs m e le m'.
Proof.
  intros f tf vargs m e le m' N H. destruct (nf_fields _ _ N) as (_ & _ & P & V & T & _).
  inv H. econstructor; rewrite ?P, ?V, ?T;
    eauto using (Temps.alloc_variables_tr p tp), (Temps.bind_parameters_tr p tp).
Qed.

Lemma goto_sim : forall f f' lbl k k0 e le m s1 k1,
  norm_function f = norm_function f' -> nk k = nk k0 ->
  find_label lbl (fn_body f) (call_cont k) = Some (s1, k1) ->
  exists R, step1 tge (State f' (Sgoto lbl) k0 e le m) E0 R /\ match_states (State f s1 k1 e le m) R.
Proof.
  intros f f' lbl k k0 e le m s1 k1 N E F.
  destruct (nf_fields _ _ N) as (_ & _ & _ & _ & _ & B).
  destruct (find_label_sk lbl (fn_body f) (fn_body f') (call_cont k) (call_cont k0) s1 k1)
    as (s2 & k2 & F' & G); [congruence | rewrite !nk_call; congruence | exact F |].
  exists (State f' s2 k2 e le m). split; [apply step_goto; exact F' | constructor; assumption].
Qed.

Lemma kcall_inj : forall o f e le k o' f' e' le' k', Kcall o f e le k = Kcall o' f' e' le' k' ->
  o = o' /\ f = f' /\ e = e' /\ le = le' /\ k = k'.
Proof. intros. injection H. auto. Qed.

Ltac stay := constructor; [assumption | apply key_eq; [reflexivity | assumption]].

Lemma step_sim : forall S1 t S2, step1 ge S1 t S2 -> forall R1, match_states S1 R1 ->
  (exists R2, plus step1 tge R1 t R2 /\ match_states S2 R2) \/
  (measure S2 < measure S1 /\ t = E0 /\ match_states S2 R1)%nat.
Proof.
  induction 1; intros R1 MS; inv MS;
    try match goal with H : ?x = Sskip \/ ?x = _ |- _ => destruct H; subst end.
  - (* assign *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_assign; eauto using eval_expr_tr, eval_lvalue_tr | stay].
  - (* set *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_set; eauto using eval_expr_tr | stay].
  - (* call *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape].
    exploit (Temps.functions_translated _ _ _ TR); eauto. intros (tfd & A & B).
    pose proof (type_of_fundef_sk _ _ B) as TB.
    eexists; split.
    + eapply step_call; eauto using eval_expr_tr, eval_exprlist_tr. rewrite TB. eassumption.
    + constructor; [exact B | cbn [nk]; congruence | exact I | exact I].
  - (* builtin *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split.
    + eapply step_builtin; eauto using eval_exprlist_tr.
      eapply (Temps.ext_match _ _ _ _ _ (proj1 TR)); eassumption.
    + stay.
  - (* seq *)
    right. split; [cbn [measure ssize ksize]; lia | split; [reflexivity|]].
    constructor; [assumption|]. rewrite key_seq. assumption.
  - (* skip_seq *)
    right. split; [cbn [measure ssize ksize]; lia | split; [reflexivity|]].
    constructor; [assumption|]. match goal with K : key _ _ = _ |- _ => exact K end.
  - (* continue_seq *)
    right. split; [cbn [measure ssize ksize]; lia | split; [reflexivity|]].
    constructor; [assumption|].
    match goal with K : key _ (Kseq _ _) = _ |- _ => rewrite key_brk in K by auto; exact K end.
  - (* break_seq *)
    right. split; [cbn [measure ssize ksize]; lia | split; [reflexivity|]].
    constructor; [assumption|].
    match goal with K : key _ (Kseq _ _) = _ |- _ => rewrite key_brk in K by auto; exact K end.
  - (* ifthenelse *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_ifthenelse; eauto using eval_expr_tr|].
    constructor; [assumption|]. destruct b; apply key_eq; auto using seq_eq.
  - (* loop *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_loop|].
    constructor; [assumption | apply key_eq; [auto using seq_eq | cbn [nk]; congruence]].
  - (* skip_loop1 *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_skip_or_continue_loop1; auto|].
    constructor; [assumption | apply key_eq; [auto using seq_eq | cbn [nk]; congruence]].
  - (* continue_loop1 *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_skip_or_continue_loop1; auto|].
    constructor; [assumption | apply key_eq; [auto using seq_eq | cbn [nk]; congruence]].
  - (* break_loop1 *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_break_loop1 | stay].
  - (* skip_loop2 *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_skip_loop2|].
    constructor; [assumption | apply key_eq; [|assumption]].
    cbn [FrontendCompare.norm_list]. unfold FrontendCompare.norm_seq in *. congruence.
  - (* break_loop2 *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_break_loop2 | stay].
  - (* return_0 *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_return_0; eassumption|].
    constructor; [rewrite !nk_call; congruence | apply call_is_call | apply call_is_call].
  - (* return_1 *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape].
    match goal with N : norm_function _ = norm_function _ |- _ =>
      destruct (nf_fields _ _ N) as (Rt & _) end.
    eexists; split; [eapply step_return_1; eauto using eval_expr_tr; rewrite Rt; eassumption|].
    constructor; [rewrite !nk_call; congruence | apply call_is_call | apply call_is_call].
  - (* skip_call *)
    left; eapply lift; [eassumption | apply call_noseq; assumption |
      intros s0 k0 ST D E; shape].
    assert (C : is_call_cont k0) by (eapply call_nk; [eassumption | eassumption | exact ST]).
    eexists; split; [eapply step_skip_call; [exact C | eassumption]|].
    constructor; assumption.
  - (* switch *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_switch; eauto using eval_expr_tr|].
    constructor; [assumption | apply key_eq; [apply switch_eq; assumption | cbn [nk]; congruence]].
  - (* skip_switch *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_skip_break_switch; auto | stay].
  - (* break_switch *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_skip_break_switch; auto | stay].
  - (* continue_switch *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape; kshape].
    eexists; split; [eapply step_continue_switch | stay].
  - (* label *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eexists; split; [eapply step_label|].
    constructor; [assumption | apply key_eq; [auto using seq_eq | assumption]].
  - (* goto *)
    left; eapply lift; [eassumption | exact I | intros s0 k0 ST D E; shape].
    eapply goto_sim; eassumption.
  - (* internal function *)
    match goal with H : sk_fundef (Internal _) _ |- _ => inv H end.
    left. eexists; split; [apply plus_one; eapply step_internal_function;
      eapply function_entry_sk; eassumption|].
    match goal with N : norm_function _ = norm_function _ |- _ =>
      destruct (nf_fields _ _ N) as (_ & _ & _ & _ & _ & B) end.
    constructor; [assumption | apply key_eq; [symmetry; exact B | assumption]].
  - (* external function *)
    match goal with H : sk_fundef (External _ _ _ _) _ |- _ => inv H end.
    left. eexists; split; [apply plus_one; eapply step_external_function|].
    + eapply (Temps.ext_match _ _ _ _ _ (proj1 TR)); eassumption.
    + constructor; assumption.
  - (* returnstate *)
    match goal with
    | E : nk (Kcall _ _ _ _ _) = nk ?k', C : is_call_cont ?k' |- _ =>
        destruct k'; cbn [is_call_cont] in C; try contradiction; cbn [nk] in E;
        try discriminate; apply kcall_inj in E; destruct E as (? & ? & ? & ? & ?); subst
    end.
    left. eexists; split; [apply plus_one; apply step_returnstate|].
    constructor; [assumption | apply key_eq; [reflexivity | assumption]].
Qed.

Lemma initial_states_sim : forall S, initial_state p S ->
  exists R, initial_state tp R /\ match_states S R.
Proof.
  intros S H. destruct (Temps.initial_tr _ _ _ TR type_of_fundef_sk S H)
    as (fd & tfd & m0 & -> & B & C).
  exists (Callstate tfd nil Kstop m0); split; [exact C|].
  constructor; [exact B | reflexivity | exact I | exact I].
Qed.

Lemma final_states_sim : forall S R r, match_states S R -> final_state S r -> final_state R r.
Proof.
  intros S R r M F; inv F; inv M.
  match goal with
  | E : nk Kstop = nk ?k, C : is_call_cont ?k |- _ =>
      destruct k; cbn [is_call_cont] in C; try contradiction; cbn [nk] in E; try discriminate
  end.
  constructor.
Qed.

(** For all programs [p] and [tp] with [match_prog p tp]: a forward simulation. *)
Theorem skip_sim : forward_simulation (semantics1 p) (semantics1 tp).
Proof.
  apply forward_simulation_star with (match_states := match_states) (measure := measure).
  - intros id. exact (proj1 (proj2 (Temps.senv_preserved _ _ _ TR)) id).
  - exact initial_states_sim.
  - exact final_states_sim.
  - intros S1 t S1' H R1 M.
    destruct (step_sim _ _ _ H _ M) as [(R2 & A & B) | C]; [left | right; exact C].
    exists R2; split; [|exact B].
    change (plus step1 (globalenv tp) R1 t R2). rewrite (Temps.tge_eq _ _ _ TR). exact A.
Qed.

End SIM.

(** * The instance: [norm_prog p] normalizes every internal function of [p] *)

Definition norm_fundef (fd : fundef) : fundef :=
  match fd with
  | Internal f => Internal (norm_function f)
  | External ef targs tres cc => External ef targs tres cc
  end.

Definition norm_prog (p : program) : program := {|
  Ctypes.prog_defs := AST.prog_defs (AST.transform_program norm_fundef (program_of_program p));
  Ctypes.prog_public := Ctypes.prog_public p;
  Ctypes.prog_main := Ctypes.prog_main p;
  Ctypes.prog_types := Ctypes.prog_types p;
  Ctypes.prog_comp_env := Ctypes.prog_comp_env p;
  Ctypes.prog_comp_env_eq := Ctypes.prog_comp_env_eq p |}.

Lemma defs_norm : forall (ctx : AST.program fundef type) l,
  list_forall2 (match_ident_globdef (fun _ f tf => sk_fundef f tf) (@eq type) ctx)
    l (map (transform_program_globdef norm_fundef) l) /\
  list_forall2 (match_ident_globdef (fun _ f tf => sk_fundef f tf) (@eq type) ctx)
    (map (transform_program_globdef norm_fundef) l) l.
Proof.
  intros ctx. induction l as [|[id [[f|ef targs tres cc]|v]] l IH]; cbn; [split; constructor|..];
    destruct IH as [IH1 IH2]; split; constructor; auto; split; try reflexivity; cbn.
  all: first [eapply match_globdef_fun; [apply linkorder_refl|]; constructor;
                rewrite ?norm_function_idem; reflexivity
             | apply match_globdef_var; destruct v; constructor; reflexivity].
Qed.

Lemma match_norm : forall p, match_prog p (norm_prog p).
Proof.
  intros p. split; [|reflexivity]. split; [|split; reflexivity]. apply defs_norm.
Qed.

Lemma match_norm_rev : forall p, match_prog (norm_prog p) p.
Proof.
  intros p. split; [|reflexivity]. split; [|split; reflexivity]. apply defs_norm.
Qed.

(** * The check, and its soundness for all programs

    [check_norm p tp]: [Temps.check_prog] on the normalized programs.  If it holds, a
    forward simulation from [p] to [tp]: [skip_sim] to [norm_prog p], [Temps.check_sim] to
    [norm_prog tp], [skip_sim] back to [tp]. *)

Definition check_norm (p tp : program) : bool := Temps.check_prog (norm_prog p) (norm_prog tp).

Theorem check_norm_sim : forall p tp, check_norm p tp = true ->
  forward_simulation (semantics1 p) (semantics1 tp).
Proof.
  intros p tp H.
  eapply compose_forward_simulations; [exact (skip_sim p (norm_prog p) (match_norm p))|].
  eapply compose_forward_simulations; [exact (Temps.check_sim _ _ H)|].
  exact (skip_sim (norm_prog tp) tp (match_norm_rev tp)).
Qed.

Print Assumptions check_norm_sim.

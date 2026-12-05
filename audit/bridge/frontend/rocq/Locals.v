(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * Renamed local variables (C4 class "local-name", ../README.md): the same behaviour, for
    every program

    [names f]: the declared parameters and local variables of [f], in order.  For a family
    [sg] of renamings, one per function, [rf sg f] renames the declared names of [f] by
    [sg f] and every [Evar x] of its body with [x] among them ([rid]; the other [Evar]s,
    which name globals, are kept); [rfd], [rk] and [rst] do the same on function
    definitions, continuations (each [Kcall] frame with its own function) and states, and
    [renv] moves the local environment to the renamed names.  [okf sg ge f]: the renamed
    names of [f] are distinct and are not symbols of [ge].

    [locals_sim]: for every program [p] and [tp] whose definitions are [p]'s with each
    internal function [f] replaced by [rf sg f] (same names, variables, external functions,
    public list, main and composite table; [match_loc]) and every internal function of [p]
    passing [okf], a forward simulation of [Clight.semantics1 p] by [Clight.semantics1 tp], in
    lock step with the states [rst S] (external calls by [Temps.ext_match]).  The memories are equal; at
    a return the target frees the same blocks in another order ([blocks_loc], [free_list_perm]:
    [Mem.free_list] gives the same memory for any permutation, by [free_comm]).
    [check_locals_sim]: if the boolean [check_locals m p tp] holds, a forward simulation from
    [p] to [tp]; it composes [locals_sim] (with the renaming [loc_map] read off the declared
    names of the functions of the same global name) with [Tags.check_tags_sim], so composite
    tags, temporaries, [Sskip] and the grouping of sequences may differ as well. *)

From Stdlib Require Classical_Prop FunctionalExtensionality.
From Stdlib Require Import Permutation.
From compcert Require Import Coqlib Maps Errors Integers AST Values Memory Globalenvs Ctypes Cop.
From compcert Require Import Smallstep Linking.
From compcert Require Clight.
From Bridge Require ClightEq.
From Frontend Require FrontendCompare Temps Skip Tags.
Import ListNotations.

(** * Freeing in any order *)

Lemma mem_eq (m1 m2 : mem) : Mem.mem_contents m1 = Mem.mem_contents m2 ->
  Mem.mem_access m1 = Mem.mem_access m2 -> Mem.nextblock m1 = Mem.nextblock m2 -> m1 = m2.
Proof.
  destruct m1, m2; cbn; intros; subst. f_equal; apply Classical_Prop.proof_irrelevance.
Qed.

Lemma free_comm m b1 l1 h1 b2 l2 h2 m1 m2 :
  Mem.free m b1 l1 h1 = Some m1 -> Mem.free m1 b2 l2 h2 = Some m2 ->
  exists m1', Mem.free m b2 l2 h2 = Some m1' /\ Mem.free m1' b1 l1 h1 = Some m2.
Proof.
  intros F1 F2.
  assert (P2 : Mem.range_perm m b2 l2 h2 Cur Freeable).
  { intros ofs R. eapply Mem.perm_free_3; [exact F1|]. eapply Mem.free_range_perm; eauto. }
  destruct (Mem.range_perm_free _ _ _ _ P2) as [m1' F1']. exists m1'. split; [exact F1'|].
  assert (P1 : Mem.range_perm m1' b1 l1 h1 Cur Freeable).
  { intros ofs R. eapply Mem.perm_free_1; [exact F1'| |eapply Mem.free_range_perm; eauto].
    destruct (peq b1 b2) as [<-|N]; [|left; exact N].
    destruct (zlt ofs l2) as [|A]; [right; left; assumption|].
    destruct (zle h2 ofs) as [|B]; [right; right; assumption|].
    exfalso. eapply Mem.perm_free_2; [exact F1|exact R|]. eapply Mem.free_range_perm; [exact F2|]. lia. }
  destruct (Mem.range_perm_free _ _ _ _ P1) as [m2' F2']. rewrite F2'. f_equal.
  apply Mem.free_result in F1, F2, F1', F2'. subst.
  apply mem_eq; cbn; try reflexivity.
  unfold PMap.set; cbn. f_equal. apply PTree.extensionality. intros i.
  rewrite !PTree.gsspec. unfold PMap.get. cbn.
  destruct (peq i b1), (peq i b2); subst; rewrite ?PTree.gsspec;
    repeat match goal with |- context [peq ?a ?b] => destruct (peq a b); try contradiction end;
    try reflexivity; f_equal; apply FunctionalExtensionality.functional_extensionality_dep; intros o;
    apply FunctionalExtensionality.functional_extensionality_dep; intros k; cbn; rewrite ?PTree.gsspec;
    repeat match goal with |- context [peq ?a ?b] => destruct (peq a b); try contradiction end;
    destruct (zle l1 o && zlt o h1), (zle l2 o && zlt o h2); reflexivity.
Qed.

Lemma free_list_perm l l' : Permutation l l' ->
  forall m m', Mem.free_list m l = Some m' -> Mem.free_list m l' = Some m'.
Proof.
  induction 1 as [|x l l' P IH|y x l|l l' l'' P1 IH1 P2 IH2]; intros m0 m' E; cbn [Mem.free_list] in *; auto.
  - destruct x as [[b lo] hi]. cbn [Mem.free_list] in *.
    destruct (Mem.free m0 b lo hi); [apply IH|]; auto.
  - destruct y as [[b1 lo1] hi1], x as [[b2 lo2] hi2]. cbn [Mem.free_list] in *.
    destruct (Mem.free m0 b2 lo2 hi2) as [m1|] eqn:F1; [|discriminate].
    destruct (Mem.free m1 b1 lo1 hi1) as [m2|] eqn:F2; [|discriminate].
    destruct (free_comm _ _ _ _ _ _ _ _ _ F1 F2) as (m1' & A & B). rewrite A, B. exact E.
Qed.


(** * The renaming of the local variables *)

Section RV.
Import Clight.
Variables (L : list ident) (s : ident -> ident).

Definition rid (x : ident) : ident := if in_dec peq x L then s x else x.

Fixpoint rx (a : expr) : expr :=
  match a with
  | Evar x ty => Evar (rid x) ty
  | Ederef a ty => Ederef (rx a) ty
  | Eaddrof a ty => Eaddrof (rx a) ty
  | Eunop op a ty => Eunop op (rx a) ty
  | Ebinop op a1 a2 ty => Ebinop op (rx a1) (rx a2) ty
  | Ecast a ty => Ecast (rx a) ty
  | Efield a f ty => Efield (rx a) f ty
  | _ => a
  end.

Lemma typeof_rx a : typeof (rx a) = typeof a.
Proof. destruct a; reflexivity. Qed.

Fixpoint rs (st : statement) : statement :=
  match st with
  | Sassign a1 a2 => Sassign (rx a1) (rx a2)
  | Sset x a => Sset x (rx a)
  | Scall o a al => Scall o (rx a) (map rx al)
  | Sbuiltin o ef tys al => Sbuiltin o ef tys (map rx al)
  | Ssequence s1 s2 => Ssequence (rs s1) (rs s2)
  | Sifthenelse a s1 s2 => Sifthenelse (rx a) (rs s1) (rs s2)
  | Sloop s1 s2 => Sloop (rs s1) (rs s2)
  | Sreturn o => Sreturn (option_map rx o)
  | Sswitch a ls => Sswitch (rx a) (rls ls)
  | Slabel l st => Slabel l (rs st)
  | _ => st
  end
with rls (ls : labeled_statements) : labeled_statements :=
  match ls with
  | LSnil => LSnil
  | LScons c st ls => LScons c (rs st) (rls ls)
  end.

Definition rv (xt : ident * type) : ident * type := (s (fst xt), snd xt).

Definition renv (e : env) : env :=
  fold_right (fun x acc => match e ! x with Some v => PTree.set (s x) v acc | None => acc end)
    (PTree.empty _) L.

Definition dom (e : env) : Prop := forall x, In x L <-> e ! x <> None.

Lemma renv_none e y : ~ In y (map s L) -> (renv e) ! y = None.
Proof.
  unfold renv. induction L as [|a l IH]; cbn; intros N; [apply PTree.gempty|].
  destruct (e ! a); [rewrite PTree.gso by (intros ->; apply N; left; reflexivity)|]; apply IH; tauto.
Qed.

End RV.

Lemma inj_norepet (s : ident -> ident) L x y :
  list_norepet (map s L) -> In x L -> In y L -> s x = s y -> x = y.
Proof.
  induction L as [|a L IH]; cbn; [tauto|]. intros N X Y E. inv N.
  destruct X as [<-|X], Y as [<-|Y]; auto.
  - rewrite E in H1. elim H1. apply in_map. exact Y.
  - rewrite <- E in H1. elim H1. apply in_map. exact X.
Qed.

Lemma renv_get L s e x : list_norepet (map s L) -> In x L -> (renv L s e) ! (s x) = e ! x.
Proof.
  intros N. revert x. induction L as [|a l IH]; cbn; [tauto|]. inv N. intros x [->|X].
  - destruct (e ! x); [apply PTree.gss|]. apply renv_none. exact H1.
  - assert (D : s x <> s a) by (intros E; elim H1; rewrite <- E; apply in_map; exact X).
    destruct (e ! a); [rewrite PTree.gso by exact D|]; apply IH; auto.
Qed.

Section EXPR.
Import Clight.
Variables ge tge : genv.
Hypothesis SYM : forall x, Genv.find_symbol tge x = Genv.find_symbol ge x.
Hypothesis CE : genv_cenv tge = genv_cenv ge.
Variables (L : list ident) (s : ident -> ident) (e : env) (le : temp_env) (m : mem).
Hypothesis D : dom L e.
Hypothesis N : list_norepet (map s L).
Hypothesis G : forall y, In y (map s L) -> Genv.find_symbol ge y = None.

Lemma eval_loc :
  (forall a v, eval_expr ge e le m a v -> eval_expr tge (renv L s e) le m (rx L s a) v) /\
  (forall a b ofs bf, eval_lvalue ge e le m a b ofs bf ->
                      eval_lvalue tge (renv L s e) le m (rx L s a) b ofs bf).
Proof.
  apply eval_expr_lvalue_ind; intros; cbn [rx].
  - apply eval_Econst_int.
  - apply eval_Econst_float.
  - apply eval_Econst_single.
  - apply eval_Econst_long.
  - apply eval_Etempvar. assumption.
  - apply eval_Eaddrof. assumption.
  - eapply eval_Eunop. eassumption. rewrite typeof_rx. assumption.
  - eapply eval_Ebinop. eassumption. eassumption. rewrite !typeof_rx, CE. assumption.
  - eapply eval_Ecast. eassumption. rewrite typeof_rx. assumption.
  - rewrite <- CE. apply eval_Esizeof.
  - rewrite <- CE. apply eval_Ealignof.
  - eapply eval_Elvalue. eassumption. rewrite typeof_rx. assumption.
  - assert (X : In id L) by (apply D; congruence).
    unfold rid. destruct (in_dec peq id L) as [_|]; [|contradiction].
    apply eval_Evar_local. rewrite renv_get; assumption.
  - assert (X : ~ In id L) by (intros X; apply D in X; contradiction).
    unfold rid. destruct (in_dec peq id L) as [|_]; [contradiction|].
    apply eval_Evar_global. apply renv_none. intros Y. apply G in Y. congruence.
    rewrite SYM. assumption.
  - apply eval_Ederef. assumption.
  - eapply eval_Efield_struct. eassumption. rewrite typeof_rx. eassumption.
    rewrite CE. eassumption. rewrite CE. assumption.
  - eapply eval_Efield_union. eassumption. rewrite typeof_rx. eassumption.
    rewrite CE. eassumption. rewrite CE. assumption.
Qed.

Lemma eval_exprlist_loc al tys vs :
  eval_exprlist ge e le m al tys vs -> eval_exprlist tge (renv L s e) le m (map (rx L s) al) tys vs.
Proof.
  induction 1; cbn [map]; econstructor; try eassumption.
  - apply (proj1 eval_loc); eassumption.
  - rewrite typeof_rx. eassumption.
Qed.

End EXPR.

(** * Function entry and exit *)

Section ENTRY.
Import Clight.
Variables ge tge : genv.
Hypothesis CE : genv_cenv tge = genv_cenv ge.
Variable s : ident -> ident.

Definition rel (D : list ident) (e e' : env) : Prop :=
  (forall x, In x D -> e' ! (s x) = e ! x) /\ (forall y, ~ In y (map s D) -> e' ! y = None) /\
  dom D e.

Lemma alloc_loc e0 m vars e1 m1 : alloc_variables ge e0 m vars e1 m1 ->
  forall D e0', rel D e0 e0' -> list_norepet (map s (D ++ var_names vars)) ->
  exists e1', alloc_variables tge e0' m (map (rv s) vars) e1' m1 /\
              rel (D ++ var_names vars) e1 e1'.
Proof.
  induction 1 as [e0 m|e0 m id ty vars m1 b1 m2 e2 A AL IH]; intros D e0' R NR.
  - exists e0'. split; [constructor|]. rewrite app_nil_r. exact R.
  - destruct R as (R1 & R2 & R3).
    assert (NX : ~ In (s id) (map s D)).
    { rewrite map_app in NR. apply list_norepet_app in NR as (_ & N2 & DJ).
      intros Y. apply (DJ (s id) (s id)); [exact Y|left; reflexivity|reflexivity]. }
    assert (R' : rel (D ++ [id]) (PTree.set id (b1, ty) e0) (PTree.set (s id) (b1, ty) e0')).
    { split; [|split].
      - intros x X. apply in_app_or in X as [X|[<-|[]]]; [|rewrite !PTree.gss; reflexivity].
        assert (E : x <> id) by (intros ->; elim NX; apply in_map; exact X).
        rewrite !PTree.gso; [apply R1; exact X|exact E|].
        intros F. elim NX. rewrite <- F. apply in_map. exact X.
      - intros y Y. rewrite map_app in Y. cbn in Y.
        rewrite PTree.gso by (intros ->; apply Y; apply in_or_app; right; left; reflexivity).
        apply R2. intros Z; apply Y, in_or_app; left; exact Z.
      - intros x. rewrite in_app_iff, PTree.gsspec. cbn. destruct (peq x id) as [->|E].
        + split; [discriminate|tauto].
        + specialize (R3 x). split; [intros [X|[X|[]]]; [apply R3; exact X|congruence]|].
          intros X. left. apply R3. exact X. }
    destruct (IH (D ++ [id]) _ R') as (e1' & AL' & R'').
    { rewrite <- app_assoc. exact NR. }
    exists e1'. split.
    + cbn [map rv fst snd]. econstructor; [rewrite CE; exact A|exact AL'].
    + rewrite <- app_assoc in R''. exact R''.
Qed.

Lemma rel_renv L e e' : list_norepet (map s L) -> rel L e e' -> e' = renv L s e.
Proof.
  intros N (R1 & R2 & _). apply PTree.extensionality. intros y.
  destruct (in_dec peq y (map s L)) as [Y|Y].
  - apply in_map_iff in Y as (x & <- & X). rewrite renv_get by assumption. apply R1. exact X.
  - rewrite R2, renv_none by exact Y. reflexivity.
Qed.

Lemma bind_loc L e e' m ps vs m' : bind_parameters ge e m ps vs m' -> dom L e ->
  (forall x, In x L -> e' ! (s x) = e ! x) -> bind_parameters tge e' m (map (rv s) ps) vs m'.
Proof.
  intros B DM R. induction B; cbn [map rv fst snd]; econstructor.
  - rewrite R; [eassumption|]. apply DM. cbn [fst]. congruence.
  - rewrite CE. eassumption.
  - apply IHB.
Qed.

Lemma nodup_fst {A B : Type} (l : list (A * B)) : list_norepet (map fst l) -> NoDup l.
Proof.
  induction l as [|[a b] l IH]; cbn; intros N; constructor; inv N; [|auto].
  intros X. apply H1. exact (in_map fst _ _ X).
Qed.

(** [elt H]: from [H : In (x, v) (PTree.elements m)] to [H : m ! x = Some v]. *)
Ltac elt H :=
  apply (PTree_Properties.of_list_norepet _ _ _ (PTree.elements_keys_norepet _)) in H;
  rewrite PTree_Properties.of_list_elements in H.

Lemma blocks_loc L e : dom L e -> list_norepet (map s L) ->
  Permutation (blocks_of_env ge e) (blocks_of_env tge (renv L s e)).
Proof.
  intros DM N. unfold blocks_of_env.
  replace (map (block_of_binding tge) (PTree.elements (renv L s e)))
    with (map (block_of_binding ge) (PTree.elements (renv L s e)))
    by (apply map_ext; intros [x [b ty]]; unfold block_of_binding; cbn; rewrite CE; reflexivity).
  set (ren := fun xv : ident * (block * type) => (s (fst xv), snd xv)).
  replace (map (block_of_binding ge) (PTree.elements e))
    with (map (block_of_binding ge) (map ren (PTree.elements e)))
    by (rewrite map_map; apply map_ext; intros [x [b ty]]; reflexivity).
  apply Permutation_map. apply NoDup_Permutation.
  - apply nodup_fst. rewrite map_map. cbn.
    rewrite <- (map_map fst s). apply list_map_norepet; [apply PTree.elements_keys_norepet|].
    intros x y X Y E F. apply E. apply in_map_iff in X as ([x' v] & <- & X), Y as ([y' w] & <- & Y).
    elt X; elt Y. eapply inj_norepet; [exact N| | |exact F];
      apply DM; cbn; congruence.
  - apply nodup_fst. apply PTree.elements_keys_norepet.
  - intros [y v]. rewrite in_map_iff. split.
    + intros ([x w] & E & X). inv E. elt X.
      apply PTree.elements_correct. rewrite renv_get; [exact X|exact N|]. apply DM. congruence.
    + intros Y. elt Y.
      destruct (in_dec peq y (map s L)) as [Z|Z]; [|rewrite renv_none in Y by exact Z; discriminate].
      apply in_map_iff in Z as (x & <- & X). rewrite renv_get in Y by assumption.
      exists (x, v). split; [reflexivity|]. apply PTree.elements_correct. exact Y.
Qed.

End ENTRY.

(** * Functions, continuations and states *)

Section ST.
Import Clight.
Variable sg : function -> ident -> ident.

Definition names (f : function) : list ident := var_names (fn_params f) ++ var_names (fn_vars f).

Definition rsf (f : function) : statement -> statement := rs (names f) (sg f).

Definition rf (f : function) : function :=
  mkfunction (fn_return f) (fn_callconv f) (map (rv (sg f)) (fn_params f))
    (map (rv (sg f)) (fn_vars f)) (fn_temps f) (rsf f (fn_body f)).

Definition rfd (fd : fundef) : fundef :=
  match fd with
  | Internal f => Internal (rf f)
  | External _ _ _ _ => fd
  end.

Fixpoint rk (c : statement -> statement) (k : cont) : cont :=
  match k with
  | Kstop => Kstop
  | Kseq st k => Kseq (c st) (rk c k)
  | Kloop1 s1 s2 k => Kloop1 (c s1) (c s2) (rk c k)
  | Kloop2 s1 s2 k => Kloop2 (c s1) (c s2) (rk c k)
  | Kswitch k => Kswitch (rk c k)
  | Kcall o f e le k => Kcall o (rf f) (renv (names f) (sg f) e) le (rk (rsf f) k)
  end.

Definition rst (S : state) : state :=
  match S with
  | State f st k e le m => State (rf f) (rsf f st) (rk (rsf f) k) (renv (names f) (sg f) e) le m
  | Callstate fd args k m => Callstate (rfd fd) args (rk (fun st => st) k) m
  | Returnstate v k m => Returnstate v (rk (fun st => st) k) m
  end.

Lemma call_cont_rk c c' k : call_cont (rk c k) = rk c' (call_cont k).
Proof. induction k; cbn; auto. Qed.

Lemma is_call_rk c k : is_call_cont k -> is_call_cont (rk c k).
Proof. destruct k; cbn; auto. Qed.

Lemma rk_call c c' k : is_call_cont k -> rk c k = rk c' k.
Proof. destruct k; cbn; tauto. Qed.

Section L.
Variables (L : list ident) (s : ident -> ident).

Lemma seq_of_rls ls : seq_of_labeled_statement (rls L s ls) = rs L s (seq_of_labeled_statement ls).
Proof. induction ls; simpl; congruence. Qed.

Lemma select_rls n ls : select_switch n (rls L s ls) = rls L s (select_switch n ls).
Proof.
  assert (D : forall ls, select_switch_default (rls L s ls) = rls L s (select_switch_default ls)).
  { induction ls0 as [|[c|] st ls0 IH]; cbn; auto. }
  assert (C : forall ls, select_switch_case n (rls L s ls) =
                         option_map (rls L s) (select_switch_case n ls)).
  { induction ls0 as [|[c|] st ls0 IH]; cbn; auto. destruct zeq; auto. }
  unfold select_switch. rewrite C. destruct (select_switch_case n ls); cbn; auto.
Qed.

Lemma find_label_rs lbl :
  (forall st k, find_label lbl (rs L s st) (rk (rs L s) k) =
     option_map (fun sk => (rs L s (fst sk), rk (rs L s) (snd sk))) (find_label lbl st k)) /\
  (forall ls k, find_label_ls lbl (rls L s ls) (rk (rs L s) k) =
     option_map (fun sk => (rs L s (fst sk), rk (rs L s) (snd sk))) (find_label_ls lbl ls k)).
Proof.
  apply Frontend.Temps.stmt_ls_ind; intros; cbn [rs rls find_label find_label_ls]; auto.
  - change (Kseq (rs L s s1) (rk (rs L s) k)) with (rk (rs L s) (Kseq s1 k)). rewrite H.
    destruct (find_label lbl s0 (Kseq s1 k)); cbn; auto.
  - rewrite H. destruct (find_label lbl s0 k); cbn; auto.
  - change (Kloop1 (rs L s s0) (rs L s s1) (rk (rs L s) k)) with (rk (rs L s) (Kloop1 s0 s1 k)).
    change (Kloop2 (rs L s s0) (rs L s s1) (rk (rs L s) k)) with (rk (rs L s) (Kloop2 s0 s1 k)).
    rewrite H, H0. destruct (find_label lbl s0 (Kloop1 s0 s1 k)); cbn; auto.
  - change (Kswitch (rk (rs L s) k)) with (rk (rs L s) (Kswitch k)). apply H.
  - destruct ident_eq; auto.
  - rewrite seq_of_rls. change (Kseq (rs L s (seq_of_labeled_statement l)) (rk (rs L s) k))
      with (rk (rs L s) (Kseq (seq_of_labeled_statement l) k)). rewrite H.
    destruct (find_label lbl s0 (Kseq (seq_of_labeled_statement l) k)); cbn; auto.
Qed.

End L.

Lemma params_rv s l : type_of_params (map (rv s) l) = type_of_params l.
Proof. unfold type_of_params. rewrite map_map. reflexivity. Qed.

Lemma type_of_rfd fd : type_of_fundef (rfd fd) = type_of_fundef fd.
Proof. destruct fd; cbn; [unfold type_of_function; cbn; rewrite params_rv|]; reflexivity. Qed.

Lemma names_rv s l : var_names (map (rv s) l) = map s (var_names l).
Proof. unfold var_names. rewrite !map_map. reflexivity. Qed.

Lemma names_rf f : names (rf f) = map (sg f) (names f).
Proof. unfold names, rf. cbn. rewrite !names_rv, map_app. reflexivity. Qed.

(** The invariant of the source states: every frame's function passes [okf] and its local
    environment has exactly the declared names. *)

Variable ge : genv.

Definition okf (f : function) : Prop :=
  list_norepet (map (sg f) (names f)) /\
  forall y, In y (map (sg f) (names f)) -> Genv.find_symbol ge y = None.

Fixpoint invk (k : cont) : Prop :=
  match k with
  | Kstop => True
  | Kseq _ k | Kloop1 _ _ k | Kloop2 _ _ k | Kswitch k => invk k
  | Kcall _ f e _ k => okf f /\ dom (names f) e /\ invk k
  end.

Definition inv (S : state) : Prop :=
  match S with
  | State f _ k e _ _ => okf f /\ dom (names f) e /\ invk k
  | Callstate fd _ k _ => match fd with Internal f => okf f | External _ _ _ _ => True end /\
                          is_call_cont k /\ invk k
  | Returnstate _ k _ => is_call_cont k /\ invk k
  end.

Lemma invk_call k : invk k -> invk (call_cont k).
Proof. induction k; cbn; tauto. Qed.

Lemma find_label_inv lbl :
  (forall st k st' k', find_label lbl st k = Some (st', k') -> invk k -> invk k') /\
  (forall ls k st' k', find_label_ls lbl ls k = Some (st', k') -> invk k -> invk k').
Proof.
  apply Frontend.Temps.stmt_ls_ind; intros; cbn [find_label find_label_ls] in *; try discriminate.
  - destruct (find_label lbl s (Kseq s0 k)) as [[a b]|] eqn:E.
    + inv H1. eapply H; [exact E|exact H2].
    + eapply H0; eauto.
  - destruct (find_label lbl s k) as [[a b]|] eqn:E.
    + inv H1. eapply H; eauto.
    + eapply H0; eauto.
  - destruct (find_label lbl s (Kloop1 s s0 k)) as [[a b]|] eqn:E.
    + inv H1. eapply H; [exact E|exact H2].
    + eapply H0; [eassumption|exact H2].
  - eapply H; [eassumption|exact H1].
  - destruct ident_eq. inv H0. assumption. eapply H; eauto.
  - destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) k)) as [[a b]|] eqn:E.
    + inv H1. eapply H; [exact E|exact H2].
    + eapply H0; eauto.
Qed.

End ST.

(** * The simulation *)

Definition match_loc (sg : Clight.function -> ident -> ident) (p tp : Clight.program) : Prop :=
  match_program (fun _ f tf => tf = rfd sg f) eq (program_of_program p) (program_of_program tp) /\
  prog_comp_env tp = prog_comp_env p.

Section SIM.
Import Clight.
Variable sg : function -> ident -> ident.
Variables p tp : program.
Hypothesis TR : match_loc sg p tp.

Let ge := globalenv p.
Let tge := globalenv tp.

Hypothesis OK : forall id f, In (id, Gfun (Internal f)) (prog_defs p) -> okf sg ge f.

Let SYM : forall x, Genv.find_symbol tge x = Genv.find_symbol ge x.
Proof. exact (Genv.find_symbol_match (proj1 TR)). Qed.

Let CE : genv_cenv tge = genv_cenv ge.
Proof. exact (proj2 TR). Qed.

Let funct : forall v fd, Genv.find_funct ge v = Some fd -> Genv.find_funct tge v = Some (rfd sg fd).
Proof.
  intros v fd H. destruct (Genv.find_funct_match (proj1 TR) _ H) as (cu & tfd & A & B & _).
  subst. exact A.
Qed.

Let okfd : forall v fd, Genv.find_funct ge v = Some fd ->
  match fd with Internal f => okf sg ge f | External _ _ _ _ => True end.
Proof.
  intros v [f|] H; [|exact I]. apply Genv.find_funct_inversion in H as (id & H). eapply OK. exact H.
Qed.

Ltac ev := match goal with
  | DM : dom _ _, N : list_norepet _, G : forall y, In y _ -> Genv.find_symbol _ y = None |- _ =>
    first [ apply (proj1 (eval_loc _ _ SYM CE _ _ _ _ _ DM N G)); eassumption
          | apply (proj2 (eval_loc _ _ SYM CE _ _ _ _ _ DM N G)); eassumption
          | apply (eval_exprlist_loc _ _ SYM CE _ _ _ _ _ DM N G); eassumption ] end.

Ltac ext := eapply (Temps.ext_match _ _ _ _ _ (proj1 TR)); eassumption.

Ltac fr := match goal with DM : dom _ _, N : list_norepet _ |- _ =>
  apply (free_list_perm _ _ (blocks_loc _ _ CE _ _ _ DM N)); assumption end.

Lemma step_loc S tr S' : step1 ge S tr S' -> inv sg ge S ->
  step1 tge (rst sg S) tr (rst sg S') /\ inv sg ge S'.
Proof.
  intros STEP INV. destruct STEP; cbn [rst rk rsf rs rls option_map] in *.
  - split; [|exact INV]. destruct INV as ((N & G) & DM & IK).
    eapply step_assign; try ev. rewrite !typeof_rx. eassumption.
    rewrite typeof_rx, CE. eassumption.
  - split; [|exact INV]. destruct INV as ((N & G) & DM & IK). apply step_set. ev.
  - split; [|split; [eapply okfd; eassumption|split; [exact Logic.I|exact INV]]].
    destruct INV as ((N & G) & DM & IK). eapply step_call; try ev.
    + rewrite typeof_rx. eassumption.
    + apply funct. eassumption.
    + rewrite type_of_rfd. eassumption.
  - split; [|exact INV]. destruct INV as ((N & G) & DM & IK). eapply step_builtin; try ev. ext.
  - split; [apply step_seq|exact INV].
  - split; [apply step_skip_seq|exact INV].
  - split; [apply step_continue_seq|exact INV].
  - split; [apply step_break_seq|exact INV].
  - split; [|destruct b; exact INV]. destruct INV as ((N & G) & DM & IK).
    replace (rsf sg f (if b then s1 else s2))
      with (if b then rsf sg f s1 else rsf sg f s2) by (destruct b; auto).
    eapply step_ifthenelse; try ev. rewrite typeof_rx. eassumption.
  - split; [apply step_loop|exact INV].
  - split; [apply step_skip_or_continue_loop1; destruct H; subst; auto|exact INV].
  - split; [apply step_break_loop1|exact INV].
  - split; [apply step_skip_loop2|exact INV].
  - split; [apply step_break_loop2|exact INV].
  - destruct INV as ((N & G) & DM & IK). split; [|split; [apply Skip.call_is_call|apply invk_call; exact IK]].
    rewrite <- (call_cont_rk sg (rsf sg f) (fun st => st) k). apply step_return_0. fr.
  - destruct INV as ((N & G) & DM & IK). split; [|split; [apply Skip.call_is_call|apply invk_call; exact IK]].
    rewrite <- (call_cont_rk sg (rsf sg f) (fun st => st) k). eapply step_return_1; try ev.
    + cbn [rf fn_return]. rewrite typeof_rx. eassumption.
    + fr.
  - destruct INV as ((N & G) & DM & IK). split; [|split; [exact H|exact IK]].
    rewrite (rk_call sg (fun st => st) (rsf sg f) k H). apply step_skip_call. apply is_call_rk. exact H.
    fr.
  - split; [|exact INV]. destruct INV as ((N & G) & DM & IK).
    unfold rsf. rewrite <- seq_of_rls, <- select_rls. eapply step_switch; try ev.
    rewrite typeof_rx. assumption.
  - split; [apply step_skip_break_switch; destruct H; subst; auto|exact INV].
  - split; [apply step_continue_switch|exact INV].
  - split; [apply step_label|exact INV].
  - destruct INV as (OKf & DM & IK). split.
    + apply step_goto. cbn [rf fn_body]. unfold rsf.
      rewrite (call_cont_rk sg _ (rs (names f) (sg f))), (proj1 (find_label_rs _ _ _ lbl)), H.
      reflexivity.
    + split; [exact OKf|split; [exact DM|]]. eapply (proj1 (find_label_inv _ _ lbl)); [exact H|].
      apply invk_call. exact IK.
  - destruct INV as ((N & G) & CC & IK). destruct H as [mA NR AL BP LE].
    assert (R0 : rel (sg f) [] empty_env empty_env).
    { split; [intros x []|split; [intros; apply PTree.gempty|]].
      intros x. rewrite PTree.gempty. cbn. split; [tauto|intros X; apply X; reflexivity]. }
    assert (NV : var_names (fn_params f ++ fn_vars f) = names f)
      by (unfold names, var_names; apply map_app).
    destruct (alloc_loc ge tge CE (sg f) _ _ _ _ _ AL [] empty_env R0) as (e1' & AL' & R1).
    { cbn. rewrite NV. exact N. }
    cbn [app] in R1. rewrite NV in R1. pose proof (rel_renv _ _ _ _ N R1) as E1. subst e1'.
    destruct R1 as (R1 & R2 & DM). split; [|split; [split; assumption|split; assumption]].
    rewrite (rk_call sg (fun st => st) (rsf sg f) k CC). apply step_internal_function.
    econstructor; cbn [rf fn_params fn_vars fn_temps].
    + rewrite !names_rv, <- map_app. exact N.
    + rewrite <- map_app. exact AL'.
    + eapply bind_loc; [exact CE|exact BP|exact DM|exact R1].
    + exact LE.
  - split; [apply step_external_function; ext|exact (proj2 INV)].
  - split; [apply step_returnstate|exact (proj2 INV)].
Qed.

Theorem locals_sim : forward_simulation (semantics1 p) (semantics1 tp).
Proof.
  apply forward_simulation_step with
    (match_states := fun S S' => S' = rst sg S /\ inv sg ge S).
  - intros id. exact (proj1 (proj2 (Genv.senv_match (proj1 TR))) id).
  - intros S H. inv H. exists (Callstate (rfd sg f) nil Kstop m0). split.
    + destruct (Genv.find_funct_ptr_match (proj1 TR) _ H2) as (cu & tf & A & B & _). subst.
      econstructor.
      * apply (Genv.init_mem_match (proj1 TR)). assumption.
      * rewrite (Genv.find_symbol_match (proj1 TR)).
        replace (prog_main tp) with (prog_main p)
          by (symmetry; exact (match_program_main (proj1 TR))).
        eassumption.
      * exact A.
      * rewrite type_of_rfd. assumption.
    + split; [reflexivity|]. split; [|split; exact I].
      destruct f as [f|]; [|exact I]. apply Genv.find_funct_ptr_inversion in H2 as (id & H2).
      eapply OK. exact H2.
  - intros S S' r [M _] H. subst. inv H. constructor.
  - intros S tr S1 H S' [M INV]. subst. destruct (step_loc _ _ _ H INV) as [A B].
    exists (rst sg S1). split; [exact A|split; [reflexivity|exact B]].
Qed.

End SIM.


(** * The check, and its soundness for all programs

    [loc_map p tp f]: for the first internal function of [p] equal to [f] ([function_b]), the
    renaming that sends the [k]-th declared name of [f] (parameters, then local variables) to
    the [k]-th one of the internal function of [tp] with the same global name, the identity
    elsewhere.  [check_locals m p tp]: every internal function [f] of [p] passes [okf_b] for
    it (the renamed names are distinct and are not global names of [p]), and
    [Tags.check_tags m] holds from [relocal (loc_map p tp) p] to [tp].
    [check_locals_sim]: [locals_sim] composed with [Tags.check_tags_sim]. *)

Definition lk (l : list (ident * ident)) (x : ident) : ident :=
  match Tags.look l x with Some y => y | None => x end.

Definition fun_of (g : globdef Clight.fundef type) : option Clight.function :=
  match g with Gfun (Internal f) => Some f | _ => None end.

Definition loc_map (p tp : Clight.program) (f : Clight.function) : ident -> ident :=
  match find (fun d => match fun_of (snd d) with
                       | Some g => FrontendCompare.function_b g f
                       | None => false
                       end) (prog_defs p) with
  | Some (id, _) =>
      match find (fun d => Pos.eqb (fst d) id) (prog_defs tp) with
      | Some (_, Gfun (Internal g)) => lk (combine (names f) (names g))
      | _ => fun x => x
      end
  | None => fun x => x
  end.

Definition okf_b (sg : Clight.function -> ident -> ident) (p : Clight.program) (f : Clight.function) :
  bool :=
  proj_sumbool (list_norepet_dec peq (map (sg f) (names f))) &&
  forallb (fun y => negb (ClightEq.in_b y (map fst (prog_defs p)))) (map (sg f) (names f)).

Definition relocal (sg : Clight.function -> ident -> ident) (p : Clight.program) : Clight.program := {|
  prog_defs := map (fun d => (fst d, match snd d with
                                     | Gfun fd => Gfun (rfd sg fd)
                                     | Gvar v => Gvar v
                                     end)) (prog_defs p);
  prog_public := prog_public p;
  prog_main := prog_main p;
  prog_types := prog_types p;
  prog_comp_env := prog_comp_env p;
  prog_comp_env_eq := prog_comp_env_eq p |}.

Definition check_locals (m : list (ident * ident)) (p tp : Clight.program) : bool :=
  let sg := loc_map p tp in
  forallb (fun d => match fun_of (snd d) with Some f => okf_b sg p f | None => true end)
    (prog_defs p) &&
  Tags.check_tags m (relocal sg p) tp.

Lemma match_relocal sg p : match_loc sg p (relocal sg p).
Proof.
  split; [|reflexivity]. split; [|split; reflexivity]. cbn.
  induction (prog_defs p) as [|[id g] l IH]; constructor; [|exact IH].
  split; [reflexivity|]. cbn. destruct g as [fd|[i init ro vo]].
  - eapply match_globdef_fun; [apply linkorder_refl|reflexivity].
  - apply match_globdef_var. constructor. reflexivity.
Qed.

Lemma okf_b_sound sg p f : okf_b sg p f = true -> okf sg (Clight.globalenv p) f.
Proof.
  unfold okf_b. intros H. apply andb_prop in H as [N G].
  destruct (list_norepet_dec peq (map (sg f) (names f))) as [N'|]; [|discriminate].
  split; [exact N'|]. rewrite forallb_forall in G. intros y Y.
  specialize (G y Y). destruct (Genv.find_symbol _ y) as [b|] eqn:E; [|reflexivity].
  apply Genv.find_symbol_inversion in E. unfold ClightEq.in_b in G.
  destruct (existsb (Pos.eqb y) (map fst (prog_defs p))) eqn:X; [discriminate|].
  exfalso. assert (Z : existsb (Pos.eqb y) (map fst (prog_defs p)) = true).
  { apply existsb_exists. exists y. split; [exact E|apply Pos.eqb_refl]. }
  congruence.
Qed.

Theorem check_locals_sim : forall m p tp, check_locals m p tp = true ->
  forward_simulation (Clight.semantics1 p) (Clight.semantics1 tp).
Proof.
  intros m p tp H. unfold check_locals in H. apply andb_prop in H as [O T].
  eapply compose_forward_simulations; [|exact (Tags.check_tags_sim _ _ _ T)].
  apply (locals_sim (loc_map p tp) p _ (match_relocal _ p)).
  intros id f I. rewrite forallb_forall in O. specialize (O _ I). cbn in O.
  apply okf_b_sound. exact O.
Qed.

Print Assumptions check_locals_sim.

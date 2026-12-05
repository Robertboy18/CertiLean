(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/AccIter.v: computing copies of CompCert's
   iterations whose termination proofs are opaque, and their equations with CompCert's own.
   PrimIter.iterate (lib/Iteration.v:158) runs PrimIter.iter, a Fixpoint structural on its proof
   [Acc Plt x], at Coqlib's Plt_wf (Coqlib.v:182, Qed); WfIter.iterate (Iteration.v:62) runs
   iterate_rec, structural on [Acc ord a], at its well_founded argument, which Postorder.postorder
   (lib/Postorder.v:322) fills with lt_state_wf (Qed); UnionFind.UF's repr (UnionFind.v:175) is
   [Fix] at the record field [mwf]. At an opaque proof no Fixpoint reduces, so vm_compute stops at
   each call. Each copy below is the same text at Stdlib's [Acc_intro_generator 40] on top of the
   same proof (2^40 - 1 lazy Acc_intro layers: the loop computes while it takes fewer steps), and
   each equation holds because the iteration's value does not depend on the Acc proof.
   CountedLoop.up (Iteration.v:351-358) likewise runs up_rec, a
   Fixpoint structural on [Acc (Zwf_up hi) lo], at Stdlib's Zwf_up_well_founded (Qed); ValueDomain's
   inval_after and inval_before (backend/ValueDomain.v:3657, :3666) are CountedLoop.up, and
   ablock_store and ablock_storebytes (:3669, :3682) call them, so ValueAnalysis's transfer of every
   store reaches the opaque proof (measure/CountedLoopC.v shows the VM stop there).
   These are lemmas about CompCert's global constants for every argument, not about one row. *)
From Stdlib Require Import PArith ZArith Zwf Lia List FunctionalExtensionality.
From compcert Require Import Coqlib Maps Iteration Postorder.
From compcert Require AST ValueDomain.

(** * PrimIter, for Kildall (backend/Kildall.v:287, 1237), Debugvar and Unusedglob (backend/Unusedglob.v:107) *)

Lemma primiter_iter_irrel (A B : Type) (step : A -> B + A) :
  forall x s (a1 a2 : Acc Plt x), PrimIter.iter A B step x s a1 = PrimIter.iter A B step x s a2.
Proof.
  intro x; induction x as [x IH] using (well_founded_ind Plt_wf).
  intros s [H1] [H2]. cbn [PrimIter.iter].
  destruct (peq x xH) as [E|E]; [reflexivity|].
  destruct (step s) as [b|s']; [reflexivity|].
  apply IH. apply Ppred_Plt; exact E.
Qed.

Definition primiter_iterate_c (A B : Type) (step : A -> B + A) (s : A) : option B :=
  PrimIter.iter A B step PrimIter.num_iterations s
    (@Acc_intro_generator positive Plt 40 Plt_wf PrimIter.num_iterations).

Lemma primiter_iterate_c_eq (A B : Type) (step : A -> B + A) (s : A) :
  PrimIter.iterate A B step s = primiter_iterate_c A B step s.
Proof. unfold PrimIter.iterate, primiter_iterate_c. apply primiter_iter_irrel. Qed.

(** The same as an equation of functions at each [A] and [B] (FunctionalExtensionality's
    [functional_extensionality], a trusted assumption, compose/trusted-assumptions.txt), so that
    [rewrite] replaces CompCert's constant inside a term, under binders. *)
Lemma primiter_iterate_eq (A B : Type) : PrimIter.iterate A B = primiter_iterate_c A B.
Proof.
  apply functional_extensionality; intro step. apply functional_extensionality; intro s.
  apply primiter_iterate_c_eq.
Qed.

(** * WfIter, for Postorder and Renumber (backend/Renumber.v:68) *)

Definition postorder_c (g : PTree.t (list positive)) (root : positive) : PTree.t positive :=
  WfIter.iterate _ _ Postorder.transition Postorder.lt_state
    (@Acc_intro_generator _ Postorder.lt_state 40 Postorder.lt_state_wf)
    Postorder.transition_decreases (Postorder.init_state g root).

Lemma postorder_c_eq (g : PTree.t (list positive)) (root : positive) :
  Postorder.postorder g root = postorder_c g root.
Proof.
  unfold Postorder.postorder, postorder_c, WfIter.iterate.
  generalize (Postorder.init_state g root) as s0. intro s0.
  generalize (Postorder.lt_state_wf s0) (@Acc_intro_generator _ Postorder.lt_state 40 Postorder.lt_state_wf s0).
  induction s0 as [s IH] using (well_founded_ind Postorder.lt_state_wf).
  intros [H1] [H2]. cbn [WfIter.iterate_rec].
  destruct (WfIter.step_info _ _ Postorder.transition Postorder.lt_state Postorder.transition_decreases s)
    as [[b P]|[s' P Q]]; [reflexivity|].
  apply IH; exact Q.
Qed.

Lemma postorder_eq : Postorder.postorder = postorder_c.
Proof.
  apply functional_extensionality; intro g. apply functional_extensionality; intro root.
  apply postorder_c_eq.
Qed.

(** * Fix at a well-founded relation, the form of UnionFind.UF's [repr] (lib/UnionFind.v:175),
    for Tunneling. [Fix] at any proof of well-foundedness equals [Fix] at the generator on top of
    it, when the body [F] reads its recursive argument only through its values ([F_ext]; for
    [repr], [F_repr] at UnionFind.v:168 does). Tunneling's [U] is [UnionFind.UF(PTree)], and
    UnionFind.v:137 seals [UF] by the module type [UNIONFIND] ([Parameter repr], :49), so the
    lemma applies to an unsealed copy of [UF], not to [Tunneling.U.repr] itself. *)
Lemma fix_generator_eq (A : Type) (R : A -> A -> Prop) (wf : well_founded R) (P : A -> Type)
    (F : forall x, (forall y, R y x -> P y) -> P x)
    (F_ext : forall x (f g : forall y, R y x -> P y), (forall y p, f y p = g y p) -> F x f = F x g)
    (n : nat) (x : A) :
  Fix wf P F x = Fix (@Acc_intro_generator A R n wf) P F x.
Proof.
  unfold Fix. generalize (wf x) (@Acc_intro_generator A R n wf x).
  induction x as [x IH] using (well_founded_ind wf).
  intros [H1] [H2]. cbn [Fix_F]. apply F_ext. intros y p. apply IH; exact p.
Qed.

(** * CountedLoop.up, for ValueDomain's inval_after and inval_before (backend/ValueDomain.v:3657,
    :3666; ValueAnalysis's transfer of Istore, EF_vstore and EF_memcpy, and romem_for's
    store_init_data, through ablock_store and ablock_storebytes). The copy is up's own text,
    [up_rec f lo hi a] (Iteration.v:358), at [Acc_intro_generator 40] on top of the same proof. *)

Lemma countedloop_up_rec_irrel {A : Type} (f : Z -> A -> A) (hi : Z) :
  forall lo a (a1 a2 : Acc (Zwf_up hi) lo), CountedLoop.up_rec f lo hi a a1 = CountedLoop.up_rec f lo hi a a2.
Proof.
  intro lo; induction lo as [lo IH] using (well_founded_ind (Zwf_up_well_founded hi)).
  intros a a1 a2. destruct a1, a2; simpl. destruct (zlt lo hi); auto. apply IH. red; lia.
Qed.

Definition countedloop_up_c {A : Type} (f : Z -> A -> A) (lo hi : Z) (a : A) : A :=
  CountedLoop.up_rec f lo hi a (@Acc_intro_generator Z (Zwf_up hi) 40 (Zwf_up_well_founded hi) lo).

Lemma countedloop_up_c_eq {A : Type} (f : Z -> A -> A) (lo hi : Z) (a : A) :
  CountedLoop.up f lo hi a = countedloop_up_c f lo hi a.
Proof. unfold CountedLoop.up, countedloop_up_c. apply countedloop_up_rec_irrel. Qed.

(** The same as an equation of functions at each [A] (functional extensionality), for [rewrite]
    under binders, as [primiter_iterate_eq]. *)
Lemma countedloop_up_eq (A : Type) : @CountedLoop.up A = @countedloop_up_c A.
Proof.
  apply functional_extensionality; intro f. apply functional_extensionality; intro lo.
  apply functional_extensionality; intro hi. apply functional_extensionality; intro a.
  apply countedloop_up_c_eq.
Qed.

(** * The copies compute (vm_compute); CompCert's constants, rewritten by the equations, too. *)

Definition count_to_10 (n : nat) : nat + nat := if Nat.leb 10 n then inl n else inr (S n).

Example primiter_iterate_c_computes : primiter_iterate_c nat nat count_to_10 0%nat = Some 10%nat.
Proof. vm_compute. reflexivity. Qed.

Example primiter_iterate_at_10 : PrimIter.iterate nat nat count_to_10 0%nat = Some 10%nat.
Proof. rewrite primiter_iterate_eq. vm_compute. reflexivity. Qed.

Definition graph3 : PTree.t (list positive) :=
  PTree.set 1%positive (2%positive :: 3%positive :: nil)
    (PTree.set 2%positive (3%positive :: nil) (PTree.set 3%positive nil (PTree.empty _))).

Example postorder_c_computes :
  match (postorder_c graph3 1%positive) ! 1%positive, (postorder_c graph3 1%positive) ! 3%positive with
  | Some _, Some _ => True | _, _ => False end.
Proof. vm_compute. exact I. Qed.

Example postorder_at_graph3 :
  match (Postorder.postorder graph3 1%positive) ! 1%positive with Some _ => True | None => False end.
Proof. rewrite postorder_eq. vm_compute. exact I. Qed.

Example countedloop_up_c_computes :
  countedloop_up_c (fun i c => i :: c) 0%Z 3%Z (@nil Z) = 2%Z :: 1%Z :: 0%Z :: nil.
Proof. vm_compute. reflexivity. Qed.

Example countedloop_up_at_3 :
  CountedLoop.up (fun i c => i :: c) 0%Z 3%Z (@nil Z) = 2%Z :: 1%Z :: 0%Z :: nil.
Proof. rewrite countedloop_up_eq. vm_compute. reflexivity. Qed.

(** ValueDomain's inval_after at a closed range: the entry at offset 1 is removed. *)
Example inval_after_at_8 :
  ZTree.get 1%Z (ValueDomain.inval_after 0%Z 8%Z
    (ZTree.set 1%Z (ValueDomain.ACval AST.Mint32 ValueDomain.Vbot) (ZTree.empty _))) = None.
Proof. unfold ValueDomain.inval_after. rewrite countedloop_up_eq. vm_compute. reflexivity. Qed.

Print Assumptions primiter_iterate_eq.
Print Assumptions postorder_eq.
Print Assumptions fix_generator_eq.
Print Assumptions primiter_iterate_at_10.
Print Assumptions postorder_at_graph3.
Print Assumptions countedloop_up_eq.
Print Assumptions countedloop_up_at_3.
Print Assumptions inval_after_at_8.

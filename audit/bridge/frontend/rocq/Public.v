(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * C4, the builtins and the one-sided declarations: the public symbols

  CompCert's [forward_simulation L1 L2] (common/Smallstep.v:582, [fsim_public_preserved])
  asks that [L1] and [L2] have the same public symbols, and a Clight program's public symbols
  are its public names that it defines ([Genv.public_symbol], common/Globalenvs.v:175).  The
  export of ccomp defines and makes public the 36 builtins and the external functions that
  its C declares; ours defines and makes public the lean.h functions of the emitter.  So:

  - [pub_b p id]: [id] is a public name of [p] and [p] defines it; [pub_b_spec]: it is
    [Genv.public_symbol (Genv.globalenv p) id], for every program;
  - [pub_diff p tp]: the identifiers defined by [p] or [tp] whose [pub_b] differ;
  - [pub_diff_no_sim]: for every [p], [tp] and semantics [L] with
    [forward_simulation (semantics1 tp) L], if [pub_diff p tp] is not empty then there is no
    [forward_simulation (semantics1 p) L].

  With [tp] the export renamed by the renaming of c4 ([E_all] of c4.sh) and [L] the export
  seen through it ([Globals.tags_globals_sim]), or with [tp] the export itself and
  [L := Asm.semantics] of its compilation (CompCert's correctness for it), a non-empty
  [pub_diff] says that the program of ours has no forward simulation by the export, nor by
  ccomp's assembly, whatever is proved about the rest.  The c4 line PUBSYM evaluates
  [pub_diff] from ours to [E_all]. *)

From compcert Require Import Coqlib Maps AST Globalenvs Smallstep Ctypes Clight.

Definition pub_b (p : program) (id : ident) : bool :=
  existsb (Pos.eqb id) (prog_public p) && existsb (fun d => Pos.eqb id (fst d)) (prog_defs p).

Lemma existsb_eqb_in x l : existsb (Pos.eqb x) l = true <-> In x l.
Proof.
  rewrite existsb_exists. split.
  - intros (y & I & E). apply Pos.eqb_eq in E. subst. exact I.
  - intros I. exists x. split; [exact I | apply Pos.eqb_refl].
Qed.

Lemma pub_b_spec (p : program) id : Genv.public_symbol (Genv.globalenv p) id = pub_b p id.
Proof.
  unfold Genv.public_symbol, pub_b.
  destruct (Genv.find_symbol (Genv.globalenv p) id) as [b|] eqn:F.
  - apply Genv.find_symbol_inversion in F.
    assert (D : existsb (fun d => Pos.eqb id (fst d)) (prog_defs p) = true).
    { apply existsb_exists. unfold prog_defs_names in F. simpl in F. apply in_map_iff in F.
      destruct F as ([x g] & E & I). exists (x, g). simpl in *. subst. split; [exact I | apply Pos.eqb_refl]. }
    rewrite D, andb_true_r, Genv.globalenv_public. simpl.
    destruct (in_dec ident_eq id (prog_public p)) as [I|N]; simpl; symmetry.
    + apply existsb_eqb_in. exact I.
    + destruct (existsb (Pos.eqb id) (prog_public p)) eqn:E; auto. apply existsb_eqb_in in E. contradiction.
  - destruct (existsb (fun d => Pos.eqb id (fst d)) (prog_defs p)) eqn:D; [|rewrite andb_false_r; reflexivity].
    apply existsb_exists in D. destruct D as ([x g] & I & E). simpl in E. apply Pos.eqb_eq in E. subst x.
    destruct (Genv.find_symbol_exists (program_of_program p) id g I) as (b & B). congruence.
Qed.

Definition pub_diff (p tp : program) : list ident :=
  filter (fun id => negb (Bool.eqb (pub_b p id) (pub_b tp id)))
    (map fst (prog_defs p) ++ map fst (prog_defs tp)).

Theorem pub_diff_no_sim p tp L :
  pub_diff p tp <> nil ->
  forward_simulation (semantics1 tp) L -> ~ forward_simulation (semantics1 p) L.
Proof.
  intros N T S. apply N.
  destruct T as [i1 o1 m1 T]. destruct S as [i2 o2 m2 S].
  assert (EQ : forall id, pub_b p id = pub_b tp id).
  { intros id. rewrite <- !pub_b_spec.
    transitivity (Senv.public_symbol (symbolenv L) id).
    - exact (eq_sym (fsim_public_preserved S id)).
    - exact (fsim_public_preserved T id). }
  unfold pub_diff.
  induction (map fst (prog_defs p) ++ map fst (prog_defs tp)) as [|x l IH]; simpl; auto.
  rewrite EQ, Bool.eqb_reflx. simpl. exact IH.
Qed.

Print Assumptions pub_diff_no_sim.

(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** (B1) [lit : N -> Lean.Nat]: the term that rocq-lean-import writes for a Lean [Nat] literal, as a function of the
    literal's value, with its theorems. For every [n : N]:

    - [lit n] reduces (by [cbv -[double]], and by the kernel's lazy conversion under the strategies below) to
      the plugin's own term for [n]:
      [Nat_succ (... (Nat_succ Nat_zero))] ([n] times) when [n < 5000], else the binary chain of [double]s of
      [nat_int_binary]: [2m] as [double t] and [2m+1] as [Nat_succ (double t)], with [t] the binary chain of [m],
      down to [Nat_zero] (the import's src/lean.ml, [max_nat_int], [nat_int_binary] and [nat_int]);
    - [lit_Nat_of_N]: [lit n] is Lean.v's [Nat_of_N n] (the unary Nat of [n]), so [lit] is a bijection from [N] onto
      the imported [Nat] ([N_of_Nat_lit], [lit_N_of_Nat], [lit_inj]);
    - the base lemmas of the binary twin's recursor equations: [lit_zero], [lit_succ], [lit_double],
      [lit_succ_double], and the iota at [lit] of any [Nat] eliminator given with its equations
      ([elim_lit_zero], [elim_lit_succ], [elim_lit_succ_cases], [elim_lit_succ_nd]; the import's [Nat_recl] and
      [Nat_casesOn] are such eliminators), with Lean.v's [Nat_rect] as the instances [Nat_rect_lit_zero],
      [Nat_rect_lit_succ] and [Nat_rect_lit_succ_dep].

    Covers every [n]; no axiom, no [vm_compute], no [native_compute]. *)
From LeanImport Require Import Lean.
From Stdlib Require Import PArith NArith Lia.

(** The binary chain of a positive, least significant bit outermost (the plugin's [construct_nat]: [xH] is the bit
    list [1], so its term is [Nat_succ (double Nat_zero)]). *)
Fixpoint lit_pos (p : positive) : Nat :=
  match p with
  | xH => Nat_succ (double Nat_zero)
  | xO q => double (lit_pos q)
  | xI q => Nat_succ (double (lit_pos q))
  end.

Definition lit_bin (n : N) : Nat :=
  match n with
  | N0 => Nat_zero
  | Npos p => lit_pos p
  end.

(** The plugin's [nat_int]: unary below [max_nat_int] = 5000, binary from 5000 on. *)
Definition lit (n : N) : Nat :=
  if (n <? 5000)%N then Nat_of_N n else lit_bin n.

(** Conversion against an imported literal unfolds [lit] before [double] (whose unfolding is unary). *)
#[global] Strategy expand [lit lit_bin lit_pos].

(** And it unfolds every other constant before [double]: the kernel converts a definition's body with its type
    right side first on a tie of levels, so [lit d] (stuck on the level-0 [N.ltb] of its test) against an even
    imported literal ([double t], level 0 by default) unfolded the unary [double] and overflowed the stack at
    2^32; at level 1000 the same conversions take 0.002-0.006 s.
    This changes the conversion order of Lean.v's [double] in every file that
    requires this one. *)
#[global] Strategy 1000 [double].

Lemma nat_of_Nat_double (x : Nat) : Logic.eq (nat_of_Nat (double x)) (2 * nat_of_Nat x)%nat.
Proof. induction x as [|x IH]; cbn [double nat_of_Nat]; [reflexivity|rewrite IH; lia]. Qed.

Lemma nat_of_Nat_lit_pos (p : positive) : Logic.eq (nat_of_Nat (lit_pos p)) (Pos.to_nat p).
Proof.
  induction p as [q IH|q IH|].
  - cbn [lit_pos nat_of_Nat]; rewrite nat_of_Nat_double, IH, Pos2Nat.inj_xI; reflexivity.
  - cbn [lit_pos]; rewrite nat_of_Nat_double, IH, Pos2Nat.inj_xO; reflexivity.
  - reflexivity.
Qed.

Lemma nat_of_Nat_lit (n : N) : Logic.eq (nat_of_Nat (lit n)) (N.to_nat n).
Proof.
  unfold lit; destruct (n <? 5000)%N.
  - unfold Nat_of_N; apply nat2Natid.
  - destruct n as [|p]; [reflexivity|apply nat_of_Nat_lit_pos].
Qed.

Lemma nat_of_Nat_inj (x y : Nat) : Logic.eq (nat_of_Nat x) (nat_of_Nat y) -> Logic.eq x y.
Proof. intro H; rewrite <- (Nat2natid x), <- (Nat2natid y), H; reflexivity. Qed.

(** The theorem: [lit n] is the unary [Nat] of [n], for every [n]. *)
Theorem lit_Nat_of_N (n : N) : Logic.eq (lit n) (Nat_of_N n).
Proof. apply nat_of_Nat_inj; rewrite nat_of_Nat_lit; unfold Nat_of_N; rewrite nat2Natid; reflexivity. Qed.

Corollary N_of_Nat_lit (n : N) : Logic.eq (N_of_Nat (lit n)) n.
Proof. unfold N_of_Nat; rewrite nat_of_Nat_lit; apply N2Nat.id. Qed.

Corollary lit_N_of_Nat (x : Nat) : Logic.eq (lit (N_of_Nat x)) x.
Proof. apply nat_of_Nat_inj; rewrite nat_of_Nat_lit; unfold N_of_Nat; apply Nat2N.id. Qed.

Corollary lit_inj (a b : N) : Logic.eq (lit a) (lit b) -> Logic.eq a b.
Proof. intro H; rewrite <- (N_of_Nat_lit a), H; apply N_of_Nat_lit. Qed.

(** The base lemmas (the twin's [N] side against the imported [Nat] side). *)
Lemma lit_zero : Logic.eq (lit 0%N) Nat_zero.
Proof. reflexivity. Qed.

Lemma lit_succ (n : N) : Logic.eq (lit (N.succ n)) (Nat_succ (lit n)).
Proof. apply nat_of_Nat_inj; cbn [nat_of_Nat]; rewrite !nat_of_Nat_lit; apply N2Nat.inj_succ. Qed.

Lemma lit_double (n : N) : Logic.eq (lit (N.double n)) (double (lit n)).
Proof. apply nat_of_Nat_inj; rewrite nat_of_Nat_double, !nat_of_Nat_lit, N2Nat.inj_double; reflexivity. Qed.

Lemma lit_succ_double (n : N) : Logic.eq (lit (N.succ_double n)) (Nat_succ (double (lit n))).
Proof.
  apply nat_of_Nat_inj; cbn [nat_of_Nat]; rewrite nat_of_Nat_double, !nat_of_Nat_lit, N2Nat.inj_succ_double;
    reflexivity.
Qed.

(** The iota at [lit] of ANY eliminator [R] of [Nat] that is given with its equations, for every motive in [Type]:
    Lean.v's [Nat_rect] (below), the import's [Nat_recl] (Lean's
    [Nat.rec], [fun x => Nat_recl P z s x]) and [Nat_casesOn] (Lean's [Nat.casesOn], [fun x => Nat_casesOn P x z c])
    satisfy them by [reflexivity]. For a dependent motive the step's value is transported along [lit_succ] (the two
    sides have the types [P (lit (N.succ n))] and [P (Nat_succ (lit n))], which are not convertible for a variable
    [n]). *)
Lemma elim_lit_zero (P : Nat -> Type) (R : forall x, P x) (z : P Nat_zero) (Hz : Logic.eq (R Nat_zero) z) :
  Logic.eq (R (lit 0%N)) z.
Proof. exact Hz. Qed.

Lemma elim_succ_transport (P : Nat -> Type) (R : forall x, P x) (c : forall m, P (Nat_succ m))
    (Hc : forall m, Logic.eq (R (Nat_succ m)) (c m)) (x m : Nat) (e : Logic.eq (Nat_succ x) m) :
  Logic.eq (R m) (Logic.eq_rect (Nat_succ x) P (c x) m e).
Proof. destruct e; apply Hc. Qed.

(** [Nat.rec]-like: [R (Nat_succ m) = s m (R m)]. *)
Corollary elim_lit_succ (P : Nat -> Type) (R : forall x, P x) (s : forall m, P m -> P (Nat_succ m))
    (Hs : forall m, Logic.eq (R (Nat_succ m)) (s m (R m))) (n : N) :
  Logic.eq (R (lit (N.succ n)))
    (Logic.eq_rect (Nat_succ (lit n)) P (s (lit n) (R (lit n))) (lit (N.succ n)) (Logic.eq_sym (lit_succ n))).
Proof.
  exact (elim_succ_transport P R (fun m => s m (R m)) Hs (lit n) (lit (N.succ n)) (Logic.eq_sym (lit_succ n))).
Qed.

(** [Nat.casesOn]-like: [R (Nat_succ m) = c m]. *)
Corollary elim_lit_succ_cases (P : Nat -> Type) (R : forall x, P x) (c : forall m, P (Nat_succ m))
    (Hc : forall m, Logic.eq (R (Nat_succ m)) (c m)) (n : N) :
  Logic.eq (R (lit (N.succ n)))
    (Logic.eq_rect (Nat_succ (lit n)) P (c (lit n)) (lit (N.succ n)) (Logic.eq_sym (lit_succ n))).
Proof. exact (elim_succ_transport P R c Hc (lit n) (lit (N.succ n)) (Logic.eq_sym (lit_succ n))). Qed.

(** For a non-dependent motive the transport disappears. *)
Corollary elim_lit_succ_nd (A : Type) (R : Nat -> A) (s : Nat -> A -> A)
    (Hs : forall m, Logic.eq (R (Nat_succ m)) (s m (R m))) (n : N) :
  Logic.eq (R (lit (N.succ n))) (s (lit n) (R (lit n))).
Proof. rewrite lit_succ; apply Hs. Qed.

(** Lean.v's [Nat_rect]: the instances. *)
Corollary Nat_rect_lit_zero (P : Nat -> Type) (z : P Nat_zero) (s : forall m, P m -> P (Nat_succ m)) :
  Logic.eq (Nat_rect P z s (lit 0%N)) z.
Proof. exact (elim_lit_zero P (Nat_rect P z s) z Logic.eq_refl). Qed.

Corollary Nat_rect_lit_succ (A : Type) (z : A) (s : Nat -> A -> A) (n : N) :
  Logic.eq (Nat_rect (fun _ => A) z s (lit (N.succ n))) (s (lit n) (Nat_rect (fun _ => A) z s (lit n))).
Proof. exact (elim_lit_succ_nd A (Nat_rect (fun _ => A) z s) s (fun m => Logic.eq_refl) n). Qed.

Corollary Nat_rect_lit_succ_dep (P : Nat -> Type) (z : P Nat_zero) (s : forall m, P m -> P (Nat_succ m)) (n : N) :
  Logic.eq (Nat_rect P z s (lit (N.succ n)))
    (Logic.eq_rect (Nat_succ (lit n)) P (s (lit n) (Nat_rect P z s (lit n))) (lit (N.succ n))
       (Logic.eq_sym (lit_succ n))).
Proof. exact (elim_lit_succ P (Nat_rect P z s) s (fun m => Logic.eq_refl) n). Qed.

(** From [Logic.eq] to Lean.v's [eq] (SProp), for the return to [h]'s statement. *)
Lemma lean_eq_of_eq {A : Type} (a b : A) : Logic.eq a b -> Lean.eq a b.
Proof. intro H; destruct H; exact (Lean.eq_refl a). Qed.

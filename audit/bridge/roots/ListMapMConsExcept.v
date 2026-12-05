(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(* The lemma ListMapMConsExcept: Lean core's List.mapM_cons at the monad Except E (all universe levels 0),
   without its LawfulMonad argument: List.mapM f (a :: l) = do let b <- f a; let bs <- List.mapM f l; pure (b :: bs).
   Lean's proof of List.mapM_cons uses the LawfulMonad instance, whose structure LawfulMonad@3 (and LawfulFunctor@3,
   LawfulApplicative@3) the import declares with a flag outside compose/trusted-assumptions.txt (ST-S).  This
   proof generalizes the accumulator of List.mapM.loop (structural induction on the list): loop f l acc =
   (loop f l []) >>= fun bs => pure (List.reverseAux acc bs), by cases on the Except values, so it names no
   LawfulMonad instance.  A use of List.mapM_cons at Except E (the mapM_cons rule of a copy of lerefl.py) is printed as this
   lemma applied to E, the element types, a, l and f.  Lean's Type (Sort 1) is taken from the domain of List_inst1,
   as in ListFoldlEqFoldlM.v.

   Scope: for every E, A, B, a, l and f (all arguments quantified).  It registers nothing: it is the
   dependency of RenderMapMRender.v and LowerExternalMemOfMapM.v, loaded before them in their
   "@alone" groups of lists.sh's $flagged. *)
Definition ListMapMConsExcept : ltac:(lazymatch type of List_inst1 with forall _ : ?S, _ => exact (forall (E A B : S) (a : A) (l : @List_inst1 A) (f : forall (x : A), @Except_inst3 E B),
  @LeanImport.Lean.eq (@Except_inst3 E (@List_inst1 B))
    (@List_mapM_inst7 (@Except_inst3 E) (@Except_instMonad_inst3 E) A B f (@List_cons_inst1 A a l))
    (@Bind_bind_inst3 (@Except_inst3 E) (@Monad_toBind_inst3 (@Except_inst3 E) (@Except_instMonad_inst3 E)) B (@List_inst1 B) (f a)
       (fun (b : B) => @Bind_bind_inst3 (@Except_inst3 E) (@Monad_toBind_inst3 (@Except_inst3 E) (@Except_instMonad_inst3 E)) (@List_inst1 B) (@List_inst1 B)
          (@List_mapM_inst7 (@Except_inst3 E) (@Except_instMonad_inst3 E) A B f l)
          (fun (bs : @List_inst1 B) => @Pure_pure_inst3 (@Except_inst3 E) (@Applicative_toPure_inst3 (@Except_inst3 E) (@Monad_toApplicative_inst3 (@Except_inst3 E) (@Except_instMonad_inst3 E))) (@List_inst1 B) (@List_cons_inst1 B b bs))))) end).
Proof.
  intros E A B a l f.
  assert (tr : forall (x y z : @Except_inst3 E (@List_inst1 B)), LeanImport.Lean.eq x y -> LeanImport.Lean.eq y z -> LeanImport.Lean.eq x z).
  { intros x y z p q. destruct q. exact p. }
  assert (sy : forall (x y : @Except_inst3 E (@List_inst1 B)), LeanImport.Lean.eq x y -> LeanImport.Lean.eq y x).
  { intros x y p. destruct p. constructor. }
  assert (cg : forall (g : @Except_inst3 E (@List_inst1 B) -> @Except_inst3 E (@List_inst1 B)) (x y : @Except_inst3 E (@List_inst1 B)),
      LeanImport.Lean.eq x y -> LeanImport.Lean.eq (g x) (g y)).
  { intros g x y p. destruct p. constructor. }
  pose (bd := fun (y : @Except_inst3 E (@List_inst1 B)) (k : @List_inst1 B -> @Except_inst3 E (@List_inst1 B)) =>
    @Bind_bind_inst3 (@Except_inst3 E) (@Monad_toBind_inst3 (@Except_inst3 E) (@Except_instMonad_inst3 E)) (@List_inst1 B) (@List_inst1 B) y k).
  pose (pu := fun (bs : @List_inst1 B) =>
    @Pure_pure_inst3 (@Except_inst3 E) (@Applicative_toPure_inst3 (@Except_inst3 E) (@Monad_toApplicative_inst3 (@Except_inst3 E) (@Except_instMonad_inst3 E))) (@List_inst1 B) bs).
  pose (lp := fun (l0 : @List_inst1 A) (acc : @List_inst1 B) => @List_mapM_loop_inst7 (@Except_inst3 E) (@Except_instMonad_inst3 E) A B f l0 acc).
  assert (H : forall (b : B) (acc : @List_inst1 B) (y : @Except_inst3 E (@List_inst1 B)),
      LeanImport.Lean.eq (bd (bd y (fun bs => pu (@List_reverseAux_inst1 B (@List_cons_inst1 B b (@List_nil_inst1 B)) bs))) (fun bs => pu (@List_reverseAux_inst1 B acc bs)))
        (bd y (fun bs => pu (@List_reverseAux_inst1 B (@List_cons_inst1 B b acc) bs)))).
  { intros b acc y. destruct y as [e|bs]; constructor. }
  assert (G : forall (l0 : @List_inst1 A) (acc : @List_inst1 B),
      LeanImport.Lean.eq (lp l0 acc) (bd (lp l0 (@List_nil_inst1 B)) (fun bs => pu (@List_reverseAux_inst1 B acc bs)))).
  { fix IH 1. intros l0 acc. destruct l0 as [|x xs].
    - constructor.
    - change (LeanImport.Lean.eq
        (@Bind_bind_inst3 (@Except_inst3 E) (@Monad_toBind_inst3 (@Except_inst3 E) (@Except_instMonad_inst3 E)) B (@List_inst1 B) (f x)
           (fun (b : B) => lp xs (@List_cons_inst1 B b acc)))
        (bd (@Bind_bind_inst3 (@Except_inst3 E) (@Monad_toBind_inst3 (@Except_inst3 E) (@Except_instMonad_inst3 E)) B (@List_inst1 B) (f x)
           (fun (b : B) => lp xs (@List_cons_inst1 B b (@List_nil_inst1 B)))) (fun bs => pu (@List_reverseAux_inst1 B acc bs)))).
      destruct (f x) as [e|b].
      + constructor.
      + exact (tr _ _ _ (IH xs (@List_cons_inst1 B b acc))
          (sy _ _ (tr _ _ _ (cg (fun y => bd y (fun bs => pu (@List_reverseAux_inst1 B acc bs))) _ _ (IH xs (@List_cons_inst1 B b (@List_nil_inst1 B))))
            (H b acc (lp xs (@List_nil_inst1 B)))))). }
  change (LeanImport.Lean.eq
    (@Bind_bind_inst3 (@Except_inst3 E) (@Monad_toBind_inst3 (@Except_inst3 E) (@Except_instMonad_inst3 E)) B (@List_inst1 B) (f a)
       (fun (b : B) => lp l (@List_cons_inst1 B b (@List_nil_inst1 B))))
    (@Bind_bind_inst3 (@Except_inst3 E) (@Monad_toBind_inst3 (@Except_inst3 E) (@Except_instMonad_inst3 E)) B (@List_inst1 B) (f a)
       (fun (b : B) => bd (lp l (@List_nil_inst1 B)) (fun bs => pu (@List_cons_inst1 B b bs))))).
  destruct (f a) as [e|b].
  - constructor.
  - exact (G l (@List_cons_inst1 B b (@List_nil_inst1 B))).
Qed.

(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Decisions on Clight syntax as booleans

    [dec_b d] is a decision [d] of the equality of a type as a boolean, and [dec_b_ok] says that
    it is [true] only at equal arguments.  [unop_eq], [binop_eq] and [member_eq] decide the
    equality of CompCert 3.18's unary operators, binary operators and composite members.  The
    decisions are [Defined], so [vm_compute] evaluates them.  [in_b x l] decides membership of
    an identifier in a list ([in_b_iff]).  [init_data_list_aligned_b o il] decides
    CompCert's [Genv.init_data_list_aligned o il], the alignment premise of
    [Genv.init_mem_exists] ([init_data_list_aligned_b_sound], with [init_data_alignment_pos]:
    every alignment is positive, so none is [0]), and [globals_init_b defs] both premises of
    [Genv.init_mem_exists] at every global variable ([init_mem_of_globals_init_b]).

    This is the one copy of these helpers.  audit/compcert/HelperSetters.v uses the equality
    decisions in the setter check [setters_ok] (its [stmt_beq], [fn_beq] and composite layout
    checks), and audit/bridge/frontend/rocq/FrontendCompare.v in C4's booleans ([type_b],
    [composite_b] and the others), whose soundness Temps.v, Cenv.v, Globals.v and Tags.v prove
    with [dec_b_ok]; BridgeCheck.v, EntryCheck.v, Temps.v and Locals.v use [in_b]; Initial.v,
    BridgeCheck.v, EntryCheck.v, EmptyByteCompose.v and the front end's TransportCheck.v
    ([init_ok_b]) the initializer check.  compose/run.sh compiles it early
    in its first loop, into the directory the front end maps to [Bridge]. *)

From compcert Require Import Coqlib AST Ctypes Cop Globalenvs.

Definition dec_b {A: Type} (d: forall x y: A, {x = y} + {x <> y}) (x y: A) : bool :=
  if d x y then true else false.

Lemma dec_b_ok: forall (A: Type) (d: forall x y: A, {x = y} + {x <> y}) x y,
  dec_b d x y = true -> x = y.
Proof. intros A d x y. unfold dec_b. destruct (d x y); [auto | intros E'; discriminate E']. Qed.

Definition unop_eq: forall (x y: unary_operation), {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition binop_eq: forall (x y: binary_operation), {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition member_eq: forall (x y: member), {x = y} + {x <> y}.
Proof. decide equality; auto using ident_eq, type_eq, intsize_eq, signedness_eq, attr_eq, zeq, bool_dec. Defined.

Definition in_b (x : ident) (l : list ident) : bool := existsb (Pos.eqb x) l.

Lemma in_b_iff x l : in_b x l = true <-> In x l.
Proof.
  unfold in_b. rewrite existsb_exists. split.
  - intros (y & Iy & E). apply Pos.eqb_eq in E. subst y. exact Iy.
  - intros I. exists x. split; [exact I | apply Pos.eqb_refl].
Qed.

Fixpoint init_data_list_aligned_b (p : Z) (il : list init_data) : bool :=
  match il with
  | nil => true
  | i :: il => Z.eqb (Z.modulo p (Genv.init_data_alignment i)) 0%Z &&
      init_data_list_aligned_b (p + init_data_size i)%Z il
  end.

Lemma init_data_alignment_pos i : (0 < Genv.init_data_alignment i)%Z.
Proof.
  destruct i; cbn [Genv.init_data_alignment]; try (unfold Archi.align_int64); try (unfold Archi.align_float64);
    try (destruct Archi.ptr64); lia.
Qed.

Lemma init_data_list_aligned_b_sound p il :
  init_data_list_aligned_b p il = true -> Genv.init_data_list_aligned p il.
Proof.
  revert p. induction il as [|i il IH]; intros p H.
  - exact I.
  - cbn [init_data_list_aligned_b] in H. apply andb_prop in H. destruct H as [H1 H2].
    cbn [Genv.init_data_list_aligned]. split.
    + apply (proj1 (Z.mod_divide p _ (Z.neq_sym _ _ (Z.lt_neq _ _ (init_data_alignment_pos i))))).
      apply Z.eqb_eq. exact H1.
    + apply IH. exact H2.
Qed.

(** [globals_init_b defs] checks the two premises of [Genv.init_mem_exists] at every global
    variable of [defs]: its initializer is aligned from offset [0] ([init_data_list_aligned_b])
    and every [Init_addrof] in it names an identifier of [map fst defs] ([init_data_symbols_b]).
    [init_mem_of_globals_init_b]: [Genv.init_mem] succeeds at every program whose definitions
    pass the check. *)
Definition init_data_symbols_b (ids : list ident) (il : list init_data) : bool :=
  forallb (fun i => match i with Init_addrof x _ => existsb (Pos.eqb x) ids | _ => true end) il.

Definition globals_init_b {F V : Type} (defs : list (ident * globdef F V)) : bool :=
  forallb (fun d => match snd d with
    | Gvar v => init_data_list_aligned_b 0%Z (gvar_init v) && init_data_symbols_b (map fst defs) (gvar_init v)
    | Gfun _ => true
    end) defs.

Lemma init_data_symbols_b_sound ids il x o :
  init_data_symbols_b ids il = true -> In (Init_addrof x o) il -> In x ids.
Proof.
  intros H Io. unfold init_data_symbols_b in H. rewrite forallb_forall in H.
  specialize (H _ Io). cbv beta iota in H. apply existsb_exists in H. destruct H as (y & Iy & E).
  apply Pos.eqb_eq in E. rewrite <- E in Iy. exact Iy.
Qed.

(** Soundness of [globals_init_b]: [Genv.init_mem] succeeds at every
    program whose definitions pass the check. *)
Theorem init_mem_of_globals_init_b {F V : Type} (p : AST.program F V) :
  globals_init_b (AST.prog_defs p) = true -> exists m, Genv.init_mem p = Some m.
Proof.
  intros H. apply Genv.init_mem_exists. intros id v I0.
  unfold globals_init_b in H. rewrite forallb_forall in H. pose proof (H _ I0) as Hv. cbn [snd] in Hv.
  apply andb_prop in Hv. destruct Hv as [Ha Hs]. split.
  - exact (init_data_list_aligned_b_sound 0%Z _ Ha).
  - intros x o Io. pose proof (init_data_symbols_b_sound _ _ x o Hs Io) as Ix.
    apply in_map_iff in Ix. destruct Ix as ([y g] & Ey & Ig). cbn [fst] in Ey. subst y.
    eapply Genv.find_symbol_exists. exact Ig.
Qed.

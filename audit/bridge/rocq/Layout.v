(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** The composite environment of a checked program and the one of its
    CompCert image (README.md, S5 plan, steps 1-5).

    - [composite_agree], [composites_match]: a Lean composite and a
      CompCert [composite] agree on kind, members, attribute, size and
      alignment; two environments agree when they define the same
      identifiers with agreeing composites.
    - [sizeOf_match], [alignOf_match]: the model's [sizeOf] and [alignOf]
      (Layout.lean) are CompCert's [sizeof] and [alignof] at agreeing
      environments; [fieldOffsetFrom_match] and [unionFieldOffset_match]
      do the same for [field_offset_rec] and [union_field_offset] (Ctypes.v),
      bit-fields included.
    - [compositeOfDefinition_match], [addCompositeDefinitions_match]: each
      composite the model builds agrees with the one [composite_of_def]
      builds; [composites_match_of_program] gives [composites_match]
      between the field [composites] of a checked program and
      [prog_comp_env] of its image.
    - [fields_match_of_composites], [fields_match_of_program]: the
      hypothesis [fields_match] of EvalExpr.v holds at every global
      environment whose composite environment agrees, so at
      [Clight.globalenv] of the image of every checked program, and
      [sizes_agree_of_composites], [sizes_agree_of_program] for the
      hypothesis [sizes_agree] of Access.v (sizes and alignments, every type).
    - [decl_sizes_agree_of_composites], [local_sizes_agree_of_composites]
      and their corollaries [decl_sizes_agree_of_program] and
      [local_sizes_agree_of_program]: the hypotheses [decl_sizes_agree]
      and [local_sizes_agree] of Statement.v hold at every declaration
      list and every local environment, structures and unions included,
      under the same agreement, so at [Clight.globalenv] of the image of
      every checked program.
    - The by-copy assignment: [alignOfBlockCopy_match] under the same
      agreement; [assign_copy], CompCert's [assign_loc_copy] as a
      function ([assign_copy_sound], [assign_copy_of_assign_loc]);
      [assign_copy_match]: on related states, [assignLocation] at a type
      whose access mode is [By_copy] is [assign_copy]; and, with
      [assign_agree_of_mem_match] of Access.v, the hypothesis
      [assign_agree] of Statement.v and Call.v at every type
      ([assign_agree_of_composites], [assign_agree_of_program]).
    - [step_fragment_of_program]: at [Clight.globalenv] of the image,
      [step_fragment] at related states follows from [head_state].
    - The step theorems of Statement.v and Call.v that take
      [symbols_match], [fields_match], [sizes_agree], [funct_agree], [decl_sizes_agree],
      [local_sizes_agree] or [assign_agree], with these discharged at
      [Clight.globalenv cp] ([step_match_of_program] and the next twelve).
    - S6 (README.md): [step1_fragment], the CompCert states covered at
      [step1]; [step1_match_of_program] maps each [step1] from such a
      state to a silent Lean [Step] at [FunctionEntry1], and
      [step1_lean_of_program] maps each Lean [Step] at [FunctionEntry1]
      from a related state to a silent [step1] ([control_stuck]: the Lean
      [break], [continue] and [returning] states with no control step do
      not step).
    - S7 (README.md): [step1_fragment_reachable]: if the body of every
      internal function of [cp] is in [stmt_fragment], every state that
      [star step1] reaches from an initial state of [cp] is in
      [step1_fragment] or is the [Callstate] of an external function
      (through the invariant [state_fragment]); [stmt_fragment_set_return]
      is an instance of [stmt_fragment], and [return_zero_program] one of
      the hypothesis, with an initial state.  [star_step1_match_of_program]
      maps each [star step1] from a state of [state_internal] (no external
      function) related to a Lean state to Lean [Steps] at [FunctionEntry1]
      with empty traces, when every function of [cp] is internal with a
      body in [stmt_fragment]; [star_step1_lean_of_program] maps Lean
      [Steps] from such a state to [star step1], under
      [StrictProp.Squash]. *)
From Stdlib Require Import ZArith Lia.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Cop Clight Globalenvs Events.
From compcert Require Smallstep.
From Stdlib Require StrictProp.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Value Bridge.Memory Bridge.Program
  Bridge.EvalExpr Bridge.Offsets Bridge.Access Bridge.Scalar Bridge.Statement Bridge.Call.

Module L := Bridge.ImportStep.

Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LComposites := L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment.
Local Abbreviation LComposite := L.LeanCodegen_CompCert_V318_Concrete_Composite.
Local Abbreviation LBitfield := L.LeanCodegen_CompCert_V318_Concrete_Bitfield.
Local Abbreviation LLayoutError := L.LeanCodegen_CompCert_V318_Concrete_LayoutError.
Local Abbreviation LLayout := (L.Except_inst3 LLayoutError (L.Prod_inst3 L.Int LBitfield)).
Local Abbreviation IAdd a b :=
  (L.HAdd_hAdd_inst7 L.Int L.Int L.Int (L.instHAdd_inst1 L.Int L.Int_instAdd) a b).
Local Abbreviation ISub a b :=
  (L.HSub_hSub_inst7 L.Int L.Int L.Int (L.instHSub_inst1 L.Int L.Int_instSub) a b).
Local Abbreviation IMul a b :=
  (L.HMul_hMul_inst7 L.Int L.Int L.Int (L.instHMul_inst1 L.Int L.Int_instMul) a b).
Local Abbreviation IDiv a b :=
  (L.HDiv_hDiv_inst7 L.Int L.Int L.Int (L.instHDiv_inst1 L.Int L.Int_instDiv) a b).
Local Abbreviation NDiv a b :=
  (L.HDiv_hDiv_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHDiv_inst1 Lean.Nat L.Nat_instDiv) a b).
Local Abbreviation LIntZero :=
  (L.OfNat_ofNat_inst1 L.Int Lean.Nat_zero (L.instOfNat Lean.Nat_zero)).
Local Abbreviation decide := (L.Decidable_decide _).

(** * Integer arithmetic *)

(** Lean's [Int] division, [Int.ediv], is [Z.div] at a positive divisor. *)
Lemma Z_of_lean_ediv_pos (a b : L.Int) : (0 < Z_of_lean b)%Z ->
  Z_of_lean (IDiv a b) = (Z_of_lean a / Z_of_lean b)%Z.
Proof.
  destruct b as [[|k]|k]; cbn [Z_of_lean]; intros hb; [rewrite N_of_Nat_zero in hb; lia | | lia].
  assert (hk : Lean.N_of_Nat (Lean.Nat_succ k) <> 0%N) by (rewrite N_of_Nat_succ; lia).
  destruct a as [m|m].
  - change (Z_of_lean (L.Int_ofNat (NDiv m (Lean.Nat_succ k))) =
      (Z_of_lean (L.Int_ofNat m) / Z.of_N (Lean.N_of_Nat (Lean.Nat_succ k)))%Z).
    cbn [Z_of_lean]. rewrite N_of_Nat_hdiv by exact hk. apply N2Z.inj_div.
  - change (Z_of_lean (L.Int_negSucc (NDiv m (Lean.Nat_succ k))) =
      (Z_of_lean (L.Int_negSucc m) / Z.of_N (Lean.N_of_Nat (Lean.Nat_succ k)))%Z).
    cbn [Z_of_lean]. rewrite N_of_Nat_hdiv by exact hk. rewrite N2Z.inj_div.
    set (M := Z.of_N (Lean.N_of_Nat m)). set (K := Z.of_N (Lean.N_of_Nat (Lean.Nat_succ k))).
    assert (kpos : (0 < K)%Z) by (subst K; lia).
    pose proof (Z.div_mod M K ltac:(lia)) as D. pose proof (Z.mod_pos_bound M K kpos) as B.
    apply (Z.div_unique_pos _ _ _ (K - M mod K - 1)); lia.
Qed.

Lemma Z_of_lean_hmul (a b : L.Int) : Z_of_lean (IMul a b) = (Z_of_lean a * Z_of_lean b)%Z.
Proof. exact (Bridge.Call.Z_of_lean_mul a b). Qed.

(** Lean's [align] and [floor] are CompCert's [align] and [floor] at a
    positive amount. *)
Lemma align_match (pos amount : L.Int) : (0 < Z_of_lean amount)%Z ->
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_align pos amount) =
  align (Z_of_lean pos) (Z_of_lean amount).
Proof.
  intros h. unfold L.LeanCodegen_CompCert_V318_Concrete_align, align.
  rewrite Z_of_lean_hmul, Z_of_lean_ediv_pos, Z_of_lean_sub, Z_of_lean_add by exact h.
  reflexivity.
Qed.

Lemma floor_match (pos amount : L.Int) : (0 < Z_of_lean amount)%Z ->
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_floor pos amount) =
  floor (Z_of_lean pos) (Z_of_lean amount).
Proof.
  intros h. unfold L.LeanCodegen_CompCert_V318_Concrete_floor, floor.
  rewrite Z_of_lean_hmul, Z_of_lean_ediv_pos by exact h. reflexivity.
Qed.

(** * Composite environments *)

(** A composite of the Lean model and a composite of CompCert agree: the
    same kind, members and attribute, and the same size and alignment. *)
Definition composite_agree (c : LComposite) (co : composite) : Prop :=
  L.kind0 c = struct_or_union_to_lean (co_su co) /\
  L.members0 c = list_to_lean member_to_lean (co_members co) /\
  L.attr0 c = attr_to_lean (co_attr co) /\
  Z_of_lean (L.size c) = co_sizeof co /\
  Z_of_lean (L.alignment c) = co_alignof co.

(** Two composite environments agree: they define the same identifiers,
    with agreeing composites. *)
Definition composites_match (env : LComposites) (ce : composite_env) : Prop :=
  forall id,
    match env (positive_to_lean id), ce ! id with
    | L.Option_some_inst1 _ c, Some co => composite_agree c co
    | L.Option_none_inst1 _, None => True
    | _, _ => False
    end.

Lemma alignAttribute_match a (al : L.Int) :
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_alignAttribute (attr_to_lean a) al) =
  align_attr a (Z_of_lean al).
Proof.
  destruct a as [v [l|]]; unfold align_attr; cbn [attr_alignas]; [|reflexivity].
  transitivity (Z_of_lean (L.HPow_hPow_inst7 L.Int Lean.Nat L.Int
    (L.instHPow_inst3 L.Int Lean.Nat (L.instPowNat_inst1 L.Int L.Int_instNatPow))
    (L.OfNat_ofNat_inst1 L.Int (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero))
       (L.instOfNat (Lean.Nat_succ (Lean.Nat_succ Lean.Nat_zero)))) (Lean.Nat_of_N l))); [reflexivity|].
  rewrite Z_of_lean_int_pow, N_of_Nat_of_N, !N_of_Nat_succ, N_of_Nat_zero, two_p_correct, N2Z.inj_pow.
  reflexivity.
Qed.

(** The model's [sizeOf] and [alignOf] at agreeing composite environments
    are CompCert's [sizeof] and [alignof], at every type. *)
Theorem sizeOf_match env ce : composites_match env ce -> forall t,
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_sizeOf env (type_to_lean t)) = sizeof ce t.
Proof.
  intros M t. induction t as [| [] ? ? | ? ? | [] ? | ? ? | t IH n a | | id a | id a]; try reflexivity.
  - transitivity (Z_of_lean (IMul (L.LeanCodegen_CompCert_V318_Concrete_sizeOf env (type_to_lean t))
      (L.Max_max_inst1 L.Int L.Int_instMax LIntZero (Z_to_lean n)))); [reflexivity|].
    rewrite Z_of_lean_hmul, Z_of_lean_max, Z_of_to, IH. reflexivity.
  - specialize (M id). cbn [sizeof].
    transitivity (Z_of_lean (match env (positive_to_lean id) with
      | L.Option_some_inst1 _ c => L.size c | L.Option_none_inst1 _ => LIntZero end)); [reflexivity|].
    destruct (env (positive_to_lean id)), (ce ! id); try contradiction;
      [reflexivity | exact (proj1 (proj2 (proj2 (proj2 M))))].
  - specialize (M id). cbn [sizeof].
    transitivity (Z_of_lean (match env (positive_to_lean id) with
      | L.Option_some_inst1 _ c => L.size c | L.Option_none_inst1 _ => LIntZero end)); [reflexivity|].
    destruct (env (positive_to_lean id)), (ce ! id); try contradiction;
      [reflexivity | exact (proj1 (proj2 (proj2 (proj2 M))))].
Qed.

Theorem alignOf_match env ce : composites_match env ce -> forall t,
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_alignOf env (type_to_lean t)) = alignof ce t.
Proof.
  intros M t. induction t as [| [] ? a | ? a | [] a | ? ? a | t IH n a | | id a | id a];
    try (exact (alignAttribute_match a _)); try reflexivity.
  - transitivity (Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_alignAttribute (attr_to_lean a)
      (L.LeanCodegen_CompCert_V318_Concrete_alignOf env (type_to_lean t)))); [reflexivity|].
    rewrite alignAttribute_match, IH. reflexivity.
  - specialize (M id). cbn [alignof attr_of_type].
    transitivity (Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_alignAttribute (attr_to_lean a)
      (match env (positive_to_lean id) with
       | L.Option_some_inst1 _ c => L.alignment c
       | L.Option_none_inst1 _ => L.OfNat_ofNat_inst1 L.Int (Lean.Nat_succ Lean.Nat_zero)
           (L.instOfNat (Lean.Nat_succ Lean.Nat_zero)) end))); [reflexivity|].
    rewrite alignAttribute_match. f_equal.
    destruct (env (positive_to_lean id)), (ce ! id); try contradiction;
      [reflexivity | exact (proj2 (proj2 (proj2 (proj2 M))))].
  - specialize (M id). cbn [alignof attr_of_type].
    transitivity (Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_alignAttribute (attr_to_lean a)
      (match env (positive_to_lean id) with
       | L.Option_some_inst1 _ c => L.alignment c
       | L.Option_none_inst1 _ => L.OfNat_ofNat_inst1 L.Int (Lean.Nat_succ Lean.Nat_zero)
           (L.instOfNat (Lean.Nat_succ Lean.Nat_zero)) end))); [reflexivity|].
    rewrite alignAttribute_match. f_equal.
    destruct (env (positive_to_lean id)), (ce ! id); try contradiction;
      [reflexivity | exact (proj2 (proj2 (proj2 (proj2 M))))].
Qed.

(** * Field layouts *)

(** A Lean layout result and a CompCert one agree: both fail, or both give
    the same offset and bitfield. *)
Definition layout_agree (x : LLayout) (y : res (Z * bitfield)) : Prop :=
  match x, y with
  | L.Except_ok_inst3 _ _ v, OK (o, bf) => v = L.Prod_mk_inst3 L.Int LBitfield (Z_to_lean o) (bitfield_to_lean bf)
  | L.Except_error_inst3 _ _ _, Error _ => True
  | _, _ => False
  end.

Lemma bitAlignmentOf_match env ce : composites_match env ce -> forall t,
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_bitAlignmentOf env (type_to_lean t)) = bitalignof ce t.
Proof.
  intros M t. unfold L.LeanCodegen_CompCert_V318_Concrete_bitAlignmentOf, bitalignof.
  rewrite Z_of_lean_hmul, (alignOf_match env ce M). reflexivity.
Qed.

Lemma bitSizeOf_match env ce : composites_match env ce -> forall t,
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_bitSizeOf env (type_to_lean t)) = bitsizeof ce t.
Proof.
  intros M t. unfold L.LeanCodegen_CompCert_V318_Concrete_bitSizeOf, bitsizeof.
  rewrite Z_of_lean_hmul, (sizeOf_match env ce M). reflexivity.
Qed.

Lemma bitAlignmentOfIntSize_match sz :
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_bitAlignmentOfIntSize (intsize_to_lean sz)) =
  bitalignof_intsize sz.
Proof. destruct sz; reflexivity. Qed.

Lemma memberName_match m :
  L.LeanCodegen_CompCert_V318_Concrete_memberName (member_to_lean m) = positive_to_lean (name_member m).
Proof. destruct m; reflexivity. Qed.

Lemma Z_of_lean_zero : Z_of_lean LIntZero = 0%Z.
Proof. reflexivity. Qed.

(** [nextField] is [next_field]. *)
Lemma nextField_match env ce : composites_match env ce -> forall pos m,
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_nextField env pos (member_to_lean m)) =
  next_field ce (Z_of_lean pos) m.
Proof.
  intros M pos [id t | id sz sg a w pad]; cbn [member_to_lean];
    matcher_red_at L.LeanCodegen_CompCert_V318_Concrete_nextField;
    cbn beta iota zeta; unfold next_field.
  - pose proof (alignof_pos ce t) as P.
    rewrite Z_of_lean_add, align_match, (bitAlignmentOf_match env ce M), (bitSizeOf_match env ce M);
      [reflexivity|]. rewrite (bitAlignmentOf_match env ce M). unfold bitalignof. lia.
  - pose proof (bitalignof_intsize_pos sz) as P. rewrite <- bitAlignmentOfIntSize_match in P.
    rewrite !ite_decide, !decide_le, !Z_of_lean_add, floor_match, Z_of_lean_zero, Z_of_to by lia.
    rewrite bitAlignmentOfIntSize_match in *.
    destruct (zle w 0) as [h|h].
    + rewrite (proj2 (Z.leb_le _ _) h). cbv beta iota. rewrite align_match by (rewrite bitAlignmentOfIntSize_match; lia).
      rewrite bitAlignmentOfIntSize_match. reflexivity.
    + rewrite (proj2 (Z.leb_gt w 0) ltac:(lia)). cbv beta iota.
      set (q := floor (Z_of_lean pos) (bitalignof_intsize sz) + bitalignof_intsize sz) in *.
      destruct (zle (Z_of_lean pos + w) q) as [h'|h'].
      * rewrite (proj2 (Z.leb_le _ _) h'). cbv beta iota. rewrite Z_of_lean_add, Z_of_to. reflexivity.
      * rewrite (proj2 (Z.leb_gt (Z_of_lean pos + w) q) ltac:(lia)). cbv beta iota.
        rewrite !Z_of_lean_add, floor_match, Z_of_to, bitAlignmentOfIntSize_match by (rewrite bitAlignmentOfIntSize_match; lia).
        reflexivity.
Qed.

(** [layoutField] is [layout_field]. *)
Lemma layoutField_match env ce : composites_match env ce -> forall pos m,
  layout_agree (L.LeanCodegen_CompCert_V318_Concrete_layoutField env pos (member_to_lean m))
    (layout_field ce (Z_of_lean pos) m).
Proof.
  intros M pos [id t | id sz sg a w pad]; cbn [member_to_lean];
    matcher_red_at L.LeanCodegen_CompCert_V318_Concrete_layoutField;
    cbn beta iota zeta; unfold layout_field, layout_agree.
  - pose proof (alignof_pos ce t) as P. f_equal. apply Z_of_lean_injective. rewrite Z_of_to.
    rewrite Z_of_lean_ediv_pos, align_match, (bitAlignmentOf_match env ce M); [reflexivity| |reflexivity].
    rewrite (bitAlignmentOf_match env ce M). unfold bitalignof. lia.
  - pose proof (bitalignof_intsize_pos sz) as P.
    rewrite !ite_decide, decide_le, decide_lt, Z_of_lean_zero, bitSizeOfIntSize_match, !Z_of_to.
    destruct (zle w 0) as [h|h].
    + rewrite (proj2 (Z.leb_le _ _) h). exact I.
    + rewrite (proj2 (Z.leb_gt w 0) ltac:(lia)). cbv beta iota.
      destruct (zlt (bitsize_intsize sz) w) as [h1|h1].
      * rewrite (proj2 (Z.ltb_lt _ _) h1). exact I.
      * rewrite (proj2 (Z.ltb_ge (bitsize_intsize sz) w) ltac:(lia)). cbv beta iota.
        rewrite decide_le, !Z_of_lean_add, floor_match, Z_of_to, !bitAlignmentOfIntSize_match
          by (rewrite bitAlignmentOfIntSize_match; lia).
        set (q := floor (Z_of_lean pos) (bitalignof_intsize sz) + bitalignof_intsize sz) in *.
        destruct (zle (Z_of_lean pos + w) q) as [h'|h'].
        -- rewrite (proj2 (Z.leb_le _ _) h'). cbv beta iota. cbn [bitfield_to_lean].
           f_equal; [|f_equal]; apply Z_of_lean_injective; rewrite Z_of_to.
           ++ rewrite Z_of_lean_ediv_pos, floor_match, bitAlignmentOfIntSize_match
                by (try rewrite bitAlignmentOfIntSize_match; reflexivity || lia). reflexivity.
           ++ rewrite Z_of_lean_sub, floor_match, bitAlignmentOfIntSize_match
                by (rewrite bitAlignmentOfIntSize_match; lia). reflexivity.
        -- rewrite (proj2 (Z.leb_gt (Z_of_lean pos + w) q) ltac:(lia)). cbv beta iota. cbn [bitfield_to_lean].
           f_equal. apply Z_of_lean_injective. rewrite Z_of_to.
           rewrite Z_of_lean_ediv_pos, Z_of_lean_add, floor_match, bitAlignmentOfIntSize_match
             by (try rewrite ?Z_of_lean_add, ?floor_match, ?bitAlignmentOfIntSize_match; reflexivity || lia).
           reflexivity.
Qed.

Lemma fieldOffsetFrom_cons env f m ms pos :
  L.LeanCodegen_CompCert_V318_Concrete_fieldOffsetFrom env f
    (L.List_cons_inst1 L.LeanCodegen_CompCert_V318_Clight_Member m ms) pos =
  L.ite LLayout (Lean.eq f (L.LeanCodegen_CompCert_V318_Concrete_memberName m))
    (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive f (L.LeanCodegen_CompCert_V318_Concrete_memberName m))
    (L.LeanCodegen_CompCert_V318_Concrete_layoutField env pos m)
    (L.LeanCodegen_CompCert_V318_Concrete_fieldOffsetFrom env f ms
       (L.LeanCodegen_CompCert_V318_Concrete_nextField env pos m)).
Proof. reflexivity. Qed.

Lemma unionFieldOffset_cons env f m ms :
  L.LeanCodegen_CompCert_V318_Concrete_unionFieldOffset env f
    (L.List_cons_inst1 L.LeanCodegen_CompCert_V318_Clight_Member m ms) =
  L.ite LLayout (Lean.eq f (L.LeanCodegen_CompCert_V318_Concrete_memberName m))
    (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive f (L.LeanCodegen_CompCert_V318_Concrete_memberName m))
    (L.LeanCodegen_CompCert_V318_Concrete_layoutField env LIntZero m)
    (L.LeanCodegen_CompCert_V318_Concrete_unionFieldOffset env f ms).
Proof. reflexivity. Qed.

Lemma decide_ident_eq f m :
  bool_of_lean (decide (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive (positive_to_lean f)
    (L.LeanCodegen_CompCert_V318_Concrete_memberName (member_to_lean m)))) =
  proj_sumbool (ident_eq f (name_member m)).
Proof. rewrite memberName_match, decide_positive_eq, !positive_of_to. reflexivity. Qed.

(** [fieldOffsetFrom] is [field_offset_rec]. *)
Lemma fieldOffsetFrom_match env ce : composites_match env ce -> forall f ms pos,
  layout_agree
    (L.LeanCodegen_CompCert_V318_Concrete_fieldOffsetFrom env (positive_to_lean f)
       (list_to_lean member_to_lean ms) pos)
    (field_offset_rec ce f ms (Z_of_lean pos)).
Proof.
  intros M f ms. induction ms as [|m ms IH]; intros pos; [exact I|].
  cbn [list_to_lean field_offset_rec]. rewrite fieldOffsetFrom_cons, ite_decide, decide_ident_eq.
  destruct (ident_eq f (name_member m)); cbn [proj_sumbool].
  - apply (layoutField_match env ce M).
  - rewrite <- (nextField_match env ce M). apply IH.
Qed.

(** [unionFieldOffset] is [union_field_offset]. *)
Lemma unionFieldOffset_match env ce : composites_match env ce -> forall f ms,
  layout_agree
    (L.LeanCodegen_CompCert_V318_Concrete_unionFieldOffset env (positive_to_lean f)
       (list_to_lean member_to_lean ms))
    (union_field_offset ce f ms).
Proof.
  intros M f ms. induction ms as [|m ms IH]; [exact I|].
  cbn [list_to_lean union_field_offset]. rewrite unionFieldOffset_cons, ite_decide, decide_ident_eq.
  destruct (ident_eq f (name_member m)); cbn [proj_sumbool].
  - exact (layoutField_match env ce M LIntZero m).
  - exact IH.
Qed.

(** * The composite environment of a program *)

Local Abbreviation LMembers := (L.List_inst1 L.LeanCodegen_CompCert_V318_Clight_Member).
Local Abbreviation LMember := L.LeanCodegen_CompCert_V318_Clight_Member.
Local Abbreviation LDefinition := L.LeanCodegen_CompCert_V318_Clight_CompositeDefinition.
Local Abbreviation LEnvironmentResult := (L.Except_inst3 LLayoutError LComposites).

(** [memberType] is [type_member]. *)
Lemma memberType_match m :
  L.LeanCodegen_CompCert_V318_Concrete_memberType (member_to_lean m) = type_to_lean (type_member m).
Proof.
  destruct m as [id t | id sz sg a w pad]; [reflexivity|].
  matcher_red_at L.LeanCodegen_CompCert_V318_Concrete_memberType;
    cbn [member_to_lean]; cbn beta iota zeta; unfold type_member.
  rewrite ite_decide, decide_lt, Z_of_to, bitSizeOfIntSize_match.
  destruct (zlt w (bitsize_intsize sz)) as [h|h].
  - rewrite (proj2 (Z.ltb_lt _ _) h). reflexivity.
  - rewrite (proj2 (Z.ltb_ge w (bitsize_intsize sz)) ltac:(lia)). reflexivity.
Qed.

(** [completeType] is [complete_type]. *)
Lemma completeType_match env ce : composites_match env ce -> forall t,
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_completeType env (type_to_lean t)) = complete_type ce t.
Proof.
  intros M t. induction t as [| ? ? ? | ? ? | ? ? | ? ? | t IH n a | ? ? ? ? | id a | id a]; try reflexivity.
  - exact IH.
  - transitivity (bool_of_lean (L.Option_isSome_inst1 _ (env (positive_to_lean id)))); [reflexivity|].
    cbn [complete_type]. pose proof (M id) as Mi.
    destruct (env (positive_to_lean id)), (ce ! id); try contradiction; reflexivity.
  - transitivity (bool_of_lean (L.Option_isSome_inst1 _ (env (positive_to_lean id)))); [reflexivity|].
    cbn [complete_type]. pose proof (M id) as Mi.
    destruct (env (positive_to_lean id)), (ce ! id); try contradiction; reflexivity.
Qed.

(** [completeMembers] is [complete_members]. *)
Lemma completeMembers_match env ce : composites_match env ce -> forall ms,
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_completeMembers env (list_to_lean member_to_lean ms)) =
  complete_members ce ms.
Proof.
  intros M ms. induction ms as [|m ms IH]; [reflexivity|].
  cbn [list_to_lean complete_members].
  transitivity (bool_of_lean (L.Bool_and
    (L.LeanCodegen_CompCert_V318_Concrete_completeType env
       (L.LeanCodegen_CompCert_V318_Concrete_memberType (member_to_lean m)))
    (L.LeanCodegen_CompCert_V318_Concrete_completeMembers env (list_to_lean member_to_lean ms)))); [reflexivity|].
  rewrite <- IH, <- (completeType_match env ce M), memberType_match.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_completeType env (type_to_lean (type_member m))); reflexivity.
Qed.

(** [alignOfComposite] is [alignof_composite]. *)
Lemma alignOfComposite_match env ce : composites_match env ce -> forall ms,
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_alignOfComposite env (list_to_lean member_to_lean ms)) =
  alignof_composite ce ms.
Proof.
  intros M ms. induction ms as [|m ms IH]; [reflexivity|].
  cbn [list_to_lean alignof_composite].
  transitivity (Z_of_lean (L.ite L.Int
    (Lean.eq (L.LeanCodegen_CompCert_V318_Concrete_memberIsPadding (member_to_lean m)) L.Bool_true)
    (L.instDecidableEqBool (L.LeanCodegen_CompCert_V318_Concrete_memberIsPadding (member_to_lean m)) L.Bool_true)
    (L.LeanCodegen_CompCert_V318_Concrete_alignOfComposite env (list_to_lean member_to_lean ms))
    (L.Max_max_inst1 L.Int L.Int_instMax
       (L.LeanCodegen_CompCert_V318_Concrete_alignOf env
          (L.LeanCodegen_CompCert_V318_Concrete_memberType (member_to_lean m)))
       (L.LeanCodegen_CompCert_V318_Concrete_alignOfComposite env (list_to_lean member_to_lean ms)))));
    [reflexivity|].
  rewrite ite_decide, decide_bool_true.
  replace (bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_memberIsPadding (member_to_lean m)))
    with (member_is_padding m) by (destruct m as [|? ? ? ? ? []]; reflexivity).
  destruct (member_is_padding m); [exact IH|].
  rewrite Z_of_lean_max, IH, memberType_match, (alignOf_match env ce M). reflexivity.
Qed.

(** [bitSizeOfStruct] is [bitsizeof_struct]. *)
Lemma bitSizeOfStruct_match env ce : composites_match env ce -> forall ms cur,
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_bitSizeOfStruct env cur (list_to_lean member_to_lean ms)) =
  bitsizeof_struct ce (Z_of_lean cur) ms.
Proof.
  intros M ms. induction ms as [|m ms IH]; intros cur; [reflexivity|].
  cbn [list_to_lean bitsizeof_struct].
  transitivity (Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_bitSizeOfStruct env
    (L.LeanCodegen_CompCert_V318_Concrete_nextField env cur (member_to_lean m)) (list_to_lean member_to_lean ms)));
    [reflexivity|].
  rewrite IH, (nextField_match env ce M). reflexivity.
Qed.

(** [sizeOfUnion] is [sizeof_union]. *)
Lemma sizeOfUnion_match env ce : composites_match env ce -> forall ms,
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_sizeOfUnion env (list_to_lean member_to_lean ms)) =
  sizeof_union ce ms.
Proof.
  intros M ms. induction ms as [|m ms IH]; [reflexivity|].
  cbn [list_to_lean sizeof_union].
  transitivity (Z_of_lean (L.Max_max_inst1 L.Int L.Int_instMax
    (L.LeanCodegen_CompCert_V318_Concrete_sizeOf env
       (L.LeanCodegen_CompCert_V318_Concrete_memberType (member_to_lean m)))
    (L.LeanCodegen_CompCert_V318_Concrete_sizeOfUnion env (list_to_lean member_to_lean ms)))); [reflexivity|].
  rewrite Z_of_lean_max, IH, memberType_match, (sizeOf_match env ce M). reflexivity.
Qed.

(** [sizeOfComposite] is [sizeof_composite]. *)
Lemma sizeOfComposite_match env ce : composites_match env ce -> forall su ms,
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_sizeOfComposite env (struct_or_union_to_lean su)
    (list_to_lean member_to_lean ms)) = sizeof_composite ce su ms.
Proof.
  intros M [|] ms; [|exact (sizeOfUnion_match env ce M ms)].
  transitivity (Z_of_lean (IDiv (IAdd (L.LeanCodegen_CompCert_V318_Concrete_bitSizeOfStruct env LIntZero
    (list_to_lean member_to_lean ms)) (Z_to_lean 7)) (Z_to_lean 8))); [reflexivity|].
  rewrite Z_of_lean_ediv_pos, Z_of_lean_add, (bitSizeOfStruct_match env ce M), !Z_of_to; reflexivity.
Qed.

(** [compositeOfDefinition] is [composite_of_def]: both fail, or both
    succeed with agreeing composites. *)
Lemma compositeOfDefinition_match env ce : composites_match env ce -> forall id su ms a,
  match L.LeanCodegen_CompCert_V318_Concrete_compositeOfDefinition env (composite_to_lean (Composite id su ms a)),
    composite_of_def ce id su ms a with
  | L.Except_ok_inst3 _ _ c, OK co => composite_agree c co
  | L.Except_error_inst3 _ _ _, Error _ => True
  | _, _ => False
  end.
Proof.
  intros M id su ms a. pose proof (M id) as Mi.
  unfold L.LeanCodegen_CompCert_V318_Concrete_compositeOfDefinition, composite_of_def.
  cbn [composite_to_lean].
  matcher_red; unfold L.Option_casesOn_inst1, L.Option_casesOn_inst2,
    L.Option_recl, L.Option_inst1_recl, L.LeanCodegen_CompCert_V318_Clight_CompositeDefinition_name,
    L.LeanCodegen_CompCert_V318_Clight_CompositeDefinition_members,
    L.LeanCodegen_CompCert_V318_Clight_CompositeDefinition_kind,
    L.LeanCodegen_CompCert_V318_Clight_CompositeDefinition_attr.
  cbn beta iota zeta. cbn [L.name L.members L.kind L.attr].
  destruct (env (positive_to_lean id)), (ce ! id); try contradiction; [|exact I].
  rewrite ite_decide, decide_bool_true, (completeMembers_match env ce M).
  destruct (complete_members ce ms); [|exact I]. cbv beta iota zeta.
  pose proof (alignof_composite_pos ce ms a) as P.
  unfold composite_agree; cbn [L.kind0 L.members0 L.attr0 L.size L.alignment co_su co_members co_attr co_sizeof
    co_alignof].
  rewrite align_match, (sizeOfComposite_match env ce M), alignAttribute_match, (alignOfComposite_match env ce M)
    by (rewrite alignAttribute_match, (alignOfComposite_match env ce M); lia).
  repeat split.
Qed.

Lemma composites_match_empty :
  composites_match L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_empty (PTree.empty composite).
Proof. intros id. rewrite PTree.gempty. exact I. Qed.

Lemma composites_match_set env ce id c co : composites_match env ce -> composite_agree c co ->
  composites_match (L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_set env (positive_to_lean id) c)
    (PTree.set id co ce).
Proof.
  intros M A q. unfold L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_set.
  rewrite ite_decide, decide_positive_eq, !positive_of_to, PTree.gsspec.
  destruct (peq q id); [exact A | apply M].
Qed.

Lemma addCompositeDefinitions_cons env d ds :
  L.LeanCodegen_CompCert_V318_Concrete_addCompositeDefinitions env (L.List_cons_inst1 LDefinition d ds) =
  match L.LeanCodegen_CompCert_V318_Concrete_compositeOfDefinition env d with
  | L.Except_error_inst3 _ _ e => L.Except_error_inst3 LLayoutError LComposites e
  | L.Except_ok_inst3 _ _ c =>
      L.LeanCodegen_CompCert_V318_Concrete_addCompositeDefinitions
        (L.LeanCodegen_CompCert_V318_Concrete_CompositeEnvironment_set env
           (L.LeanCodegen_CompCert_V318_Clight_CompositeDefinition_name d) c) ds
  end.
Proof. reflexivity. Qed.

(** [addCompositeDefinitions] is [add_composite_definitions]: both fail, or
    both succeed with environments related by [composites_match]. *)
Lemma addCompositeDefinitions_match : forall defs env ce, composites_match env ce ->
  match L.LeanCodegen_CompCert_V318_Concrete_addCompositeDefinitions env (list_to_lean composite_to_lean defs),
    add_composite_definitions ce defs with
  | L.Except_ok_inst3 _ _ env', OK ce' => composites_match env' ce'
  | L.Except_error_inst3 _ _ _, Error _ => True
  | _, _ => False
  end.
Proof.
  induction defs as [|[id su ms a] defs IH]; intros env ce M; [exact M|].
  cbn [list_to_lean add_composite_definitions]. rewrite addCompositeDefinitions_cons. unfold bind.
  pose proof (compositeOfDefinition_match env ce M id su ms a) as C.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_compositeOfDefinition env (composite_to_lean (Composite id su ms a)))
    as [e|c], (composite_of_def ce id su ms a) as [co|e']; try contradiction; [exact I|].
  apply IH, composites_match_set; [exact M | exact C].
Qed.

(** The composite environment of a checked program and the one of its
    CompCert image agree: for every checked program [p] whose input
    translates to [cp], [composites_match] holds between the field
    [composites] of [p] and [prog_comp_env cp]. *)
Theorem composites_match_of_program p cp :
  program_of_lean (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p) = OK cp ->
  composites_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) (prog_comp_env cp).
Proof.
  intros H. apply make_program_fields in H. destruct H as (_ & _ & _ & _ & B). unfold build_composite_env in B.
  pose proof (addCompositeDefinitions_match
    (list_of_lean composite_of_lean
      (Bridge.ImportStep.compositeTypes (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p)))
    _ _ composites_match_empty) as A.
  rewrite B, (list_to_of _ _ composite_to_of) in A.
  pose proof (lean_eq_eq _ _ (L.compositeCheck p)) as C.
  unfold L.LeanCodegen_CompCert_V318_Concrete_buildCompositeEnvironment in C.
  change (L.LeanCodegen_CompCert_V318_Clight_ProgramInput_compositeTypes (L.input p))
    with (Bridge.ImportStep.compositeTypes (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p)) in C.
  rewrite C in A. exact A.
Qed.

(** * The field layouts *)

(** Lean's [Offset.ofInt] is [Ptrofs.repr] through [ofs_to_lean]. *)
Lemma ofInt_to_lean z : L.LeanCodegen_CompCert_V318_Concrete_Offset_ofInt (Z_to_lean z) = ofs_to_lean (Ptrofs.repr z).
Proof.
  unfold ofs_to_lean. rewrite <- (Z_of_to z) at 2. rewrite <- ofs_ofInt_match.
  rewrite Ptrofs.to_int64_of_int64 by reflexivity. symmetry. apply uint64_to_of.
Qed.

(** [FieldLayout.structFieldOffset] is [struct_field]. *)
Lemma structFieldOffset_match env (ce : composite_env) : composites_match env ce -> forall id f,
  L.LeanCodegen_CompCert_V318_Concrete_FieldLayout_structFieldOffset env (positive_to_lean id) (positive_to_lean f) =
  option_to_lean field_to_lean
    (match ce ! id with
     | Some co => match field_offset ce f (co_members co) with OK df => Some df | Error _ => None end
     | None => None
     end).
Proof.
  intros M id f. pose proof (M id) as Mi.
  matcher_red_at L.LeanCodegen_CompCert_V318_Concrete_FieldLayout_structFieldOffset;
  unfold L.Option_casesOn_inst1, L.Option_casesOn_inst2, L.Option_recl, L.Option_inst1_recl.
  cbn beta iota zeta.
  destruct (env (positive_to_lean id)) as [|c], (ce ! id) as [co|]; try contradiction; [reflexivity|].
  destruct Mi as (_ & Mm & _).
  unfold L.LeanCodegen_CompCert_V318_Concrete_Composite_members, L.LeanCodegen_CompCert_V318_Concrete_fieldOffset,
    field_offset.
  cbn [L.members0]. rewrite Mm.
  pose proof (fieldOffsetFrom_match _ _ M f (co_members co) LIntZero) as F. rewrite Z_of_lean_zero in F.
  revert F.
  generalize (L.LeanCodegen_CompCert_V318_Concrete_fieldOffsetFrom env (positive_to_lean f)
    (list_to_lean member_to_lean (co_members co)) LIntZero) as x.
  intros x F.
  destruct x as [e|v], (field_offset_rec ce f (co_members co) 0) as [[o bf]|e']; cbn [layout_agree] in F;
    try contradiction; [reflexivity|].
  subst v. unfold field_to_lean. cbn [fst snd option_to_lean]. rewrite <- ofInt_to_lean. reflexivity.
Qed.

(** [FieldLayout.unionFieldOffset] is [union_field]. *)
Lemma unionFieldOffset_layout_match env (ce : composite_env) : composites_match env ce -> forall id f,
  L.LeanCodegen_CompCert_V318_Concrete_FieldLayout_unionFieldOffset env (positive_to_lean id) (positive_to_lean f) =
  option_to_lean field_to_lean
    (match ce ! id with
     | Some co => match union_field_offset ce f (co_members co) with OK df => Some df | Error _ => None end
     | None => None
     end).
Proof.
  intros M id f. pose proof (M id) as Mi.
  matcher_red_at L.LeanCodegen_CompCert_V318_Concrete_FieldLayout_unionFieldOffset;
  unfold L.Option_casesOn_inst1, L.Option_casesOn_inst2, L.Option_recl, L.Option_inst1_recl.
  cbn beta iota zeta.
  destruct (env (positive_to_lean id)) as [|c], (ce ! id) as [co|]; try contradiction; [reflexivity|].
  destruct Mi as (_ & Mm & _).
  unfold L.LeanCodegen_CompCert_V318_Concrete_Composite_members. cbn [L.members0]. rewrite Mm.
  pose proof (unionFieldOffset_match _ _ M f (co_members co)) as F. revert F.
  generalize (L.LeanCodegen_CompCert_V318_Concrete_unionFieldOffset env (positive_to_lean f)
    (list_to_lean member_to_lean (co_members co))) as x.
  intros x F.
  destruct x as [e|v], (union_field_offset ce f (co_members co)) as [[o bf]|e']; cbn [layout_agree] in F;
    try contradiction; [reflexivity|].
  subst v. unfold field_to_lean. cbn [fst snd option_to_lean]. rewrite <- ofInt_to_lean. reflexivity.
Qed.

(** The hypothesis [fields_match] of EvalExpr.v holds at every global
    environment whose composite environment agrees with the field
    [composites] of the checked program, for every runtime [r]. *)
Theorem fields_match_of_composites p r (ge : genv) :
  composites_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) (genv_cenv ge) ->
  fields_match p r ge.
Proof.
  intros M id f. split.
  - exact (structFieldOffset_match _ _ M id f).
  - exact (unionFieldOffset_layout_match _ _ M id f).
Qed.

(** The hypothesis [fields_match] of EvalExpr.v at CompCert's global
    environment: for every checked program [p] whose input translates to a
    Clight program [cp], and every runtime [r]. *)
Corollary fields_match_of_program p r cp :
  program_of_lean (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p) = OK cp ->
  fields_match p r (Clight.globalenv cp).
Proof. intros P. exact (fields_match_of_composites p r (Clight.globalenv cp) (composites_match_of_program p cp P)). Qed.


(** * The step theorems at the global environment of a program *)

Local Abbreviation LMemory p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Memory (CM p r)).
Local Abbreviation LState p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State (CM p r)).
Local Abbreviation LExec p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing (CM p r)).
Local Abbreviation LStep p r fe := (L.LeanCodegen_CompCert_V318_ClightSemantics_Step (CM p r) fe).
Local Abbreviation LEmpty p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_emptyTrace (CM p r)).
Local Abbreviation LInput p := (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p).
Local Abbreviation LCalling p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_calling (CM p r)).
Local Abbreviation LFE1 p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_FunctionEntry1 (CM p r) (L.LeanCodegen_CompCert_V318_Concrete_allocator p r)).

(** ** Sizes of variables *)

(** The hypothesis [decl_sizes_agree] of Statement.v holds at every list of
    declarations, structures and unions included, at every global
    environment whose composite environment agrees with the field
    [composites] of the checked program: the model's [sizeOf] is
    [sizeOf] at these composites ([sizeOf_match]). *)
Theorem decl_sizes_agree_of_composites p r (ge : genv) vars :
  composites_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) (genv_cenv ge) ->
  decl_sizes_agree p r ge vars.
Proof. intros M id t _. exact (sizeOf_match _ _ M t). Qed.

(** The hypothesis [local_sizes_agree] of Statement.v holds at every local
    environment under the same agreement. *)
Theorem local_sizes_agree_of_composites p r (ge : genv) e :
  composites_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) (genv_cenv ge) ->
  local_sizes_agree p r ge e.
Proof. intros M id b t _. exact (sizeOf_match _ _ M t). Qed.

(** [decl_sizes_agree] at [Clight.globalenv cp], for every checked program
    [p] whose input translates to [cp], every runtime [r] and every list of
    declarations. *)
Corollary decl_sizes_agree_of_program p r cp vars :
  program_of_lean (LInput p) = OK cp -> decl_sizes_agree p r (Clight.globalenv cp) vars.
Proof.
  intros P. exact (decl_sizes_agree_of_composites p r (Clight.globalenv cp) vars (composites_match_of_program p cp P)).
Qed.

(** [local_sizes_agree] at [Clight.globalenv cp] and every local
    environment, so at the local environment of every state, reachable or
    not. *)
Corollary local_sizes_agree_of_program p r cp e :
  program_of_lean (LInput p) = OK cp -> local_sizes_agree p r (Clight.globalenv cp) e.
Proof.
  intros P. exact (local_sizes_agree_of_composites p r (Clight.globalenv cp) e (composites_match_of_program p cp P)).
Qed.

(** ** The by-copy assignment *)

(** Lean's [min] on [Int] is [Z.min]. *)
Lemma Z_of_lean_min (a b : L.Int) :
  Z_of_lean (L.Min_min_inst1 L.Int L.Int_instMin a b) = Z.min (Z_of_lean a) (Z_of_lean b).
Proof.
  change (L.Min_min_inst1 L.Int L.Int_instMin a b)
    with (L.ite L.Int (L.LE_le_inst1 L.Int L.Int_instLEInt a b) (L.Int_decLe a b) a b).
  rewrite ite_decide, decide_le. destruct (Z.leb_spec (Z_of_lean a) (Z_of_lean b)); lia.
Qed.

(** The model's [alignOfBlockCopy] at agreeing composite environments is
    CompCert's [alignof_blockcopy], at every type. *)
Theorem alignOfBlockCopy_match env ce : composites_match env ce -> forall t,
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_alignOfBlockCopy env (type_to_lean t)) =
  alignof_blockcopy ce t.
Proof.
  intros M t. induction t as [| [] ? ? | ? ? | [] ? | ? ? | t IH n a | | id a | id a]; try reflexivity.
  - exact IH.
  - specialize (M id). cbn [alignof_blockcopy].
    transitivity (Z_of_lean (match env (positive_to_lean id) with
      | L.Option_some_inst1 _ c => L.Min_min_inst1 L.Int L.Int_instMin (Z_to_lean 8) (L.alignment c)
      | L.Option_none_inst1 _ => Z_to_lean 1 end)); [reflexivity|].
    destruct (env (positive_to_lean id)), (ce ! id); try contradiction; [reflexivity|].
    rewrite Z_of_lean_min, Z_of_to, (proj2 (proj2 (proj2 (proj2 M)))). reflexivity.
  - specialize (M id). cbn [alignof_blockcopy].
    transitivity (Z_of_lean (match env (positive_to_lean id) with
      | L.Option_some_inst1 _ c => L.Min_min_inst1 L.Int L.Int_instMin (Z_to_lean 8) (L.alignment c)
      | L.Option_none_inst1 _ => Z_to_lean 1 end)); [reflexivity|].
    destruct (env (positive_to_lean id)), (ce ! id); try contradiction; [reflexivity|].
    rewrite Z_of_lean_min, Z_of_to, (proj2 (proj2 (proj2 (proj2 M)))). reflexivity.
Qed.

(** CompCert's [assign_loc_copy] as a function: the alignment and overlap
    conditions decided, then the byte copy. *)
Definition assign_copy (ce : composite_env) (ty : type) (m : mem) (b : block) (o : ptrofs) (v : val) :
    option mem :=
  match v with
  | Vptr b' o' =>
      if ((sizeof ce ty <=? 0)%Z
          || (proj_sumbool (zeq (Ptrofs.unsigned o' mod alignof_blockcopy ce ty) 0)
              && proj_sumbool (zeq (Ptrofs.unsigned o mod alignof_blockcopy ce ty) 0)))
         && (negb (proj_sumbool (peq b' b))
             || (proj_sumbool (zeq (Ptrofs.unsigned o') (Ptrofs.unsigned o))
                 || ((Ptrofs.unsigned o' + sizeof ce ty <=? Ptrofs.unsigned o)%Z
                     || (Ptrofs.unsigned o + sizeof ce ty <=? Ptrofs.unsigned o')%Z)))
      then
        match Mem.loadbytes m b' (Ptrofs.unsigned o') (sizeof ce ty) with
        | Some bytes => Mem.storebytes m b (Ptrofs.unsigned o) bytes
        | None => None
        end
      else None
  | _ => None
  end%bool.

(** [assign_copy] at a type whose access mode is [By_copy] gives [assign_loc]. *)
Lemma assign_copy_sound ce ty m b o v m' :
  access_mode ty = By_copy -> assign_copy ce ty m b o v = Some m' -> assign_loc ce ty m b o Full v m'.
Proof.
  intros A. unfold assign_copy. destruct v as [| | | | | b' o']; try discriminate.
  destruct (_ && _)%bool eqn:C; [|discriminate].
  destruct (Mem.loadbytes _ _ _ _) as [bytes|] eqn:Ld; [|discriminate]. intros S.
  apply andb_true_iff in C as [Al Dj]. pose proof (alignof_blockcopy_pos ce ty) as P.
  apply (assign_loc_copy ce ty m b o b' o' bytes m' A); [| | | exact Ld | exact S].
  - intros h. apply orb_true_iff in Al as [Al|Al]; [apply Z.leb_le in Al; lia|].
    apply andb_true_iff in Al as [Al _]. destruct (zeq _ 0) as [e|]; [|discriminate].
    apply Z.mod_divide; [lia | exact e].
  - intros h. apply orb_true_iff in Al as [Al|Al]; [apply Z.leb_le in Al; lia|].
    apply andb_true_iff in Al as [_ Al]. destruct (zeq _ 0) as [e|]; [|discriminate].
    apply Z.mod_divide; [lia | exact e].
  - apply orb_true_iff in Dj as [Dj|Dj]; [left; destruct (peq b' b); [discriminate | assumption]|right].
    apply orb_true_iff in Dj as [Dj|Dj]; [left; destruct (zeq (Ptrofs.unsigned o') (Ptrofs.unsigned o)); [assumption | discriminate]|right].
    apply orb_true_iff in Dj as [Dj|Dj]; [left | right]; apply Z.leb_le; exact Dj.
Qed.

(** [assign_loc] at [Full] and a type whose access mode is [By_copy] gives [assign_copy]. *)
Lemma assign_copy_of_assign_loc ce ty m b o v m' :
  access_mode ty = By_copy -> assign_loc ce ty m b o Full v m' -> assign_copy ce ty m b o v = Some m'.
Proof.
  intros A H. inversion H as [v0 chunk m0 A' S | b' o' bytes m0 A' D1 D2 Dj Ld S |]; subst; [congruence|].
  pose proof (alignof_blockcopy_pos ce ty) as P. unfold assign_copy.
  assert (Al : ((sizeof ce ty <=? 0)%Z
          || (proj_sumbool (zeq (Ptrofs.unsigned o' mod alignof_blockcopy ce ty) 0)
              && proj_sumbool (zeq (Ptrofs.unsigned o mod alignof_blockcopy ce ty) 0)))%bool = true).
  { destruct (Z.leb_spec (sizeof ce ty) 0); [reflexivity|]. cbn [orb].
    destruct (zeq (Ptrofs.unsigned o' mod alignof_blockcopy ce ty) 0) as [e1|n1];
      [|exfalso; apply n1, Z.mod_divide; first [lia | apply D1; lia]].
    destruct (zeq (Ptrofs.unsigned o mod alignof_blockcopy ce ty) 0) as [e2|n2];
      [reflexivity | exfalso; apply n2, Z.mod_divide; first [lia | apply D2; lia]]. }
  assert (Dj' : (negb (proj_sumbool (peq b' b))
             || (proj_sumbool (zeq (Ptrofs.unsigned o') (Ptrofs.unsigned o))
                 || ((Ptrofs.unsigned o' + sizeof ce ty <=? Ptrofs.unsigned o)%Z
                     || (Ptrofs.unsigned o + sizeof ce ty <=? Ptrofs.unsigned o')%Z)))%bool = true).
  { rewrite !orb_true_iff. destruct Dj as [Dj|[Dj|[Dj|Dj]]].
    - left. destruct (peq b' b); [contradiction | reflexivity].
    - right; left. destruct (zeq (Ptrofs.unsigned o') (Ptrofs.unsigned o)); [reflexivity | contradiction].
    - right; right; left. apply Z.leb_le. exact Dj.
    - right; right; right. apply Z.leb_le. exact Dj. }
  rewrite Al, Dj'. cbn [andb]. rewrite Ld. exact S.
Qed.

(** The decision of [≠] on blocks is [negb] of [peq]. *)
Lemma decide_block_ne (a b : L.LeanCodegen_CompCert_V318_Concrete_Block) :
  bool_of_lean (L.Decidable_decide (L.Ne L.LeanCodegen_CompCert_V318_Concrete_Block a b)
    (L.instDecidableNot (Lean.eq a b) (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive a b))) =
  negb (proj_sumbool (peq (positive_of_lean a) (positive_of_lean b))).
Proof.
  rewrite <- decide_positive_eq.
  destruct (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive a b) as [[|] r]; reflexivity.
Qed.

(** On related states, at agreeing composite environments, [assignLocation]
    at [Bitfield.full] and a type whose access mode is [By_copy] is
    [assign_copy]. *)
Theorem assign_copy_match comp ce s m ty b o v :
  composites_match comp ce -> mem_match s m -> access_mode ty = By_copy ->
  option_match mem_match
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation comp (type_to_lean ty) s
       (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean Full) (val_to_lean v))
    (assign_copy ce ty m b o v).
Proof.
  intros Mc M A. rewrite <- accessMode_match in A. cbn [bitfield_to_lean]. assign_red.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_accessMode (type_to_lean ty)) as [c| | |];
    cbn [mode_of_lean] in A; try discriminate.
  destruct v as [| | | | | b' o']; cbn [val_to_lean]; assign_red; try exact I.
  change (uint64_to_lean (Ptrofs.to_int64 o')) with (ofs_to_lean o'). cbv zeta.
  pose proof (sizeOf_match comp ce Mc ty) as Sz.
  pose proof (alignOfBlockCopy_match comp ce Mc ty) as Al.
  pose proof (alignof_blockcopy_pos ce ty) as P.
  pose proof (ofs_toNat o) as Od. pose proof (ofs_toNat o') as Os.
  change (Z.of_N (Lean.N_of_Nat (L.UInt64_toNat (ofs_to_lean o))))
    with (Z_of_lean (L.Int_ofNat (L.UInt64_toNat (ofs_to_lean o)))) in Od.
  change (Z.of_N (Lean.N_of_Nat (L.UInt64_toNat (ofs_to_lean o'))))
    with (Z_of_lean (L.Int_ofNat (L.UInt64_toNat (ofs_to_lean o')))) in Os.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_copyAligned,
    L.LeanCodegen_CompCert_V318_Concrete_Memory_sameOrDisjoint.
  rewrite ite_decide, decide_bool_true.
  repeat (rewrite bool_of_lean_and || rewrite bool_of_lean_or).
  rewrite !decide_or, decide_block_ne, !decide_le, !decide_int_eq, !Z_of_lean_add,
    !Z_of_lean_emod_pos by (rewrite Al; lia).
  rewrite Z_of_lean_zero, Sz, Al, Od, Os, !positive_of_to.
  unfold assign_copy. cbv beta iota.
  match goal with |- option_match _ (if ?c then _ else _) _ => destruct c end; [|exact I].
  pose proof (loadBytes_match s m (positive_to_lean b') (L.Int_ofNat (L.UInt64_toNat (ofs_to_lean o')))
    (L.LeanCodegen_CompCert_V318_Concrete_sizeOf comp (type_to_lean ty)) M) as LB.
  rewrite positive_of_to, Os, Sz in LB. rewrite <- LB.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_loadBytes _ _ _ _) as [|cells];
    cbn [option_of_lean]; assign_red; [exact I|].
  pose proof (storeBytes_match s m (positive_to_lean b) (L.Int_ofNat (L.UInt64_toNat (ofs_to_lean o))) cells M)
    as SB.
  rewrite positive_of_to, Od in SB. exact SB.
Qed.

(** [assign_agree] (Access.v) at agreeing composite environments, at
    every type: on related states, Lean's assignment succeeds if and only
    if CompCert's [assign_loc] does, and the resulting states are related,
    at every bit-field and value; [assign_agree_of_mem_match] outside the
    by-copy case, [assign_copy_match] in it. *)
Theorem assign_agree_of_composites comp ce ty : composites_match comp ce -> assign_agree ce comp ty.
Proof.
  intros Mc s m b o bf v M. destruct (access_mode ty) eqn:A;
    try (apply assign_agree_of_mem_match; [exact M | congruence]).
  destruct bf as [|sz sg pos width].
  { pose proof (assign_copy_match comp ce s m ty b o v Mc M A) as C. split.
    - intros s' E. rewrite E in C. destruct (assign_copy ce ty m b o v) as [m'|] eqn:V; [|contradiction].
      exists m'. split; [exact (assign_copy_sound ce ty m b o v m' A V) | exact C].
    - intros m' H. rewrite (assign_copy_of_assign_loc ce ty m b o v m' A H) in C.
      destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation _ _ _ _ _ _ _) as [|s'];
        [contradiction|]. exists s'. split; [reflexivity | exact C]. }
  assert (T : forall sz1 sg1 a, ty <> Tint sz1 sg1 a) by (intros sz1 sg1 a ->; destruct sz1, sg1; discriminate).
  assert (N : L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation comp (type_to_lean ty) s
       (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean (Bits sz sg pos width)) (val_to_lean v) =
       L.Option_none_inst1 _).
  { destruct ty as [| sz1 sg1 a | ? ? | [] ? | ? ? | ? ? ? | ? ? ? | id a | id a];
      try discriminate; [exfalso; exact (T sz1 sg1 a eq_refl) | reflexivity | reflexivity]. }
  rewrite N. split; [intros s' E; discriminate E|].
  intros m' H. exfalso. inversion H as [| | ? ? ? ? ? ? ? SB]; subst. inversion SB; subst. eapply T. reflexivity.
Qed.

(** [assign_agree_of_composites] at [Clight.globalenv cp], for every
    checked program [p] whose input translates to [cp], at every type. *)
Corollary assign_agree_of_program p cp ty :
  program_of_lean (LInput p) = OK cp -> assign_agree (Clight.globalenv cp) (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) ty.
Proof. intros P. exact (assign_agree_of_composites _ _ ty (composites_match_of_program p cp P)). Qed.

(** ** [step_fragment] at the global environment of a program *)

(** The part of [step_fragment] on the statement: a [State] whose
    statement is in [head_fragment], or a [Returnstate]. *)
Definition head_state (S : state) : Prop :=
  match S with
  | State f st _ _ _ _ => head_fragment f st
  | Returnstate _ _ _ => True
  | Callstate _ _ _ _ => False
  end.

(** At [Clight.globalenv cp], [step_fragment] at related states is
    [head_state]: its [head_assign_agree] is [assign_agree_of_program], and
    its [free_agree] follows from [locals_match], [mem_match] and
    [local_sizes_agree_of_program] ([free_agree_of_locals]). *)
Lemma step_fragment_of_program p r cp (S : LState p r) S' :
  program_of_lean (LInput p) = OK cp -> state_match p r S S' -> head_state S' ->
  step_fragment p r (Clight.globalenv cp) S S'.
Proof.
  intros P SM H. destruct S; destruct S' as [f st k e le m | fd args k m | v k m];
    cbn [state_match head_state step_fragment] in *; try contradiction; [|exact I].
  destruct SM as (_ & _ & _ & Lc & _ & M). refine (conj H (conj _ _)).
  - destruct st; cbn [head_assign_agree]; try exact I. exact (assign_agree_of_program p cp _ P).
  - exact (free_agree_of_locals p r _ _ _ _ _ Lc (local_sizes_agree_of_program p r cp _ P) M).
Qed.

(** The hypothesis [sizes_agree] of Access.v (the sizes and alignments
    that pointer [Oadd], [Esizeof] and [Ealignof] read) holds at every
    composite environment that agrees with the field [composites] of the
    checked program ([sizeOf_match], [alignOf_match]). *)
Theorem sizes_agree_of_composites p ce :
  composites_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) ce -> sizes_agree p ce.
Proof. intros M t. exact (conj (sizeOf_match _ _ M t) (alignOf_match _ _ M t)). Qed.

(** [sizes_agree] at [Clight.globalenv cp], for every checked program [p]
    whose input translates to [cp]: structures, unions and arrays
    included. *)
Corollary sizes_agree_of_program p cp :
  program_of_lean (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p) = OK cp ->
  sizes_agree p (Clight.globalenv cp).
Proof. intros P. exact (sizes_agree_of_composites p _ (composites_match_of_program p cp P)). Qed.

(** ** The step theorems *)

(** [step_match] at [Clight.globalenv cp], for every checked program [p]
    whose input translates to [cp]: [symbols_match], [fields_match] and [sizes_agree]
    hold there, and [step_fragment] follows from [head_state]
    ([step_fragment_of_program]).  The theorem assumes [head_state S'];
    it does not conclude it, and neither the program equation nor the step
    implies it: the equation holds for every checked program, and CompCert
    also steps from states outside [head_state] ([Scall], [Sswitch],
    [Sbuiltin], a [Callstate], an expression outside [s5_fragment], a
    float cast or condition).  So it covers the steps from a
    [Returnstate] and from a [State] whose statement is in
    [head_fragment]: [Sskip], [Ssequence], [Sloop], [Sbreak],
    [Scontinue], [Slabel], [Sgoto] and [Sreturn None]; [Sset] on
    [s5_fragment]; [Sassign], by copy included, on [s5_fragment] with a
    float-free cast; [Sreturn (Some a)] the same way; and [Sifthenelse] on
    [s5_fragment] with a condition that is not a float.
    [step1_match_of_program] below adds [Scall], [Sswitch] and the
    [Callstate] of an internal function, at [step1]. *)
Corollary step_match_of_program p r cp fe fe' (S : LState p r) S' t S'' :
  program_of_lean (LInput p) = OK cp -> state_match p r S S' -> head_state S' ->
  step (Clight.globalenv cp) fe' S' t S'' ->
  t = E0 /\ exists L', Box (LStep p r fe S (LEmpty p r) L') /\ state_match p r L' S''.
Proof.
  intros P SM H. apply step_match;
    [exact (symbols_match_of_program p r cp P) | exact (fields_match_of_program p r cp P) | exact (sizes_agree_of_program p cp P) | exact SM
    | exact (step_fragment_of_program p r cp S S' P SM H)].
Qed.

(** [step_call_lean] at [Clight.globalenv cp]: [symbols_match],
    [fields_match], [sizes_agree] and [funct_agree] hold there. *)
Corollary step_call_lean_of_program p r cp fe fec fl res a al kl locals temps (s : LMemory p r) S E L'
    tyargs tyres cc :
  program_of_lean (LInput p) = OK cp ->
  s5_fragment (expr_of_lean a) -> classify_fun (typeof (expr_of_lean a)) = fun_case_f tyargs tyres cc ->
  args_fragment (list_of_lean expr_of_lean al) tyargs ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_call res a al) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_call res a al) kl locals temps s)
    E L') ->
  E = LEmpty p r /\ exists S', step (Clight.globalenv cp) fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros P. apply step_call_lean;
    [exact (symbols_match_of_program p r cp P) | exact (fields_match_of_program p r cp P)
    | exact (sizes_agree_of_program p cp P) | exact (funct_agree_of_program p r cp P)].
Qed.

(** [step_assign_lean] at [Clight.globalenv cp]: [symbols_match],
    [fields_match], [sizes_agree] and [assign_agree] hold there, the last at every type,
    so assignments by copy included ([assign_agree_of_program]). *)
Corollary step_assign_lean_of_program p r cp fe fec fl a1 a2 kl locals temps (s : LMemory p r) S E L' :
  program_of_lean (LInput p) = OK cp ->
  s5_fragment (expr_of_lean a1) -> s5_fragment (expr_of_lean a2) ->
  cast_float_free (classify_cast (typeof (expr_of_lean a2)) (typeof (expr_of_lean a1))) ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_assign a1 a2) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_assign a1 a2) kl locals temps s)
    E L') ->
  E = LEmpty p r /\ exists S', step (Clight.globalenv cp) fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros P F1 F2 C. apply step_assign_lean;
    [exact (symbols_match_of_program p r cp P) | exact (fields_match_of_program p r cp P) | exact (sizes_agree_of_program p cp P) | exact F1 | exact F2
    | exact C | exact (assign_agree_of_program p cp _ P)].
Qed.

(** [step_set_lean_s5] at [Clight.globalenv cp]. *)
Corollary step_set_lean_s5_of_program p r cp fe fec fl x a kl locals temps (s : LMemory p r) S E L' :
  program_of_lean (LInput p) = OK cp -> s5_fragment (expr_of_lean a) ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_setTemp x a) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_setTemp x a) kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step (Clight.globalenv cp) fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros P. apply step_set_lean_s5;
    [exact (symbols_match_of_program p r cp P) | exact (fields_match_of_program p r cp P) | exact (sizes_agree_of_program p cp P)].
Qed.

(** [step_ifthenelse_lean_s5] at [Clight.globalenv cp]. *)
Corollary step_ifthenelse_lean_s5_of_program p r cp fe fec fl a l1 l2 kl locals temps (s : LMemory p r) S E L' :
  program_of_lean (LInput p) = OK cp -> s5_fragment (expr_of_lean a) ->
  classify_bool (typeof (expr_of_lean a)) <> bool_case_f ->
  classify_bool (typeof (expr_of_lean a)) <> bool_case_s ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_ifThenElse a l1 l2) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_ifThenElse a l1 l2) kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step (Clight.globalenv cp) fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros P. apply step_ifthenelse_lean_s5;
    [exact (symbols_match_of_program p r cp P) | exact (fields_match_of_program p r cp P) | exact (sizes_agree_of_program p cp P)].
Qed.

(** [step_return_1_lean_s5] at [Clight.globalenv cp]: [symbols_match],
    [fields_match], [sizes_agree] and [local_sizes_agree] hold there. *)
Corollary step_return_1_lean_s5_of_program p r cp fe fec fl a kl locals temps (s : LMemory p r) f st k e le m E L' :
  program_of_lean (LInput p) = OK cp ->
  s5_fragment (expr_of_lean a) -> cast_float_free (classify_cast (typeof (expr_of_lean a)) (fn_return f)) ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_some_inst1 _ a))
    kl locals temps s) (State f st k e le m) ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_some_inst1 _ a))
    kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step (Clight.globalenv cp) fec (State f st k e le m) E0 S' /\ state_match p r L' S'.
Proof.
  intros P Fa C. apply step_return_1_lean_s5;
    [exact (symbols_match_of_program p r cp P) | exact (fields_match_of_program p r cp P) | exact (sizes_agree_of_program p cp P) | exact Fa | exact C
    | exact (local_sizes_agree_of_program p r cp e P)].
Qed.

(** [step_switch_match] at [Clight.globalenv cp]. *)
Corollary step_switch_match_of_program p r cp fe fl sl kl locals temps (s : LMemory p r) f a sw k e le m v n :
  program_of_lean (LInput p) = OK cp -> s5_fragment a ->
  state_match p r (LExec p r fl sl kl locals temps s) (State f (Sswitch a sw) k e le m) ->
  eval_expr (Clight.globalenv cp) e le m a v -> sem_switch_arg v (typeof a) = Some n ->
  exists L', Box (LStep p r fe (LExec p r fl sl kl locals temps s) (LEmpty p r) L') /\
    state_match p r L' (State f (seq_of_labeled_statement (select_switch n sw)) (Kswitch k) e le m).
Proof.
  intros P. apply step_switch_match;
    [exact (symbols_match_of_program p r cp P) | exact (fields_match_of_program p r cp P) | exact (sizes_agree_of_program p cp P)].
Qed.

(** [step_switch_lean] at [Clight.globalenv cp]. *)
Corollary step_switch_lean_of_program p r cp fe fec fl a sl kl locals temps (s : LMemory p r) S E L' :
  program_of_lean (LInput p) = OK cp -> s5_fragment (expr_of_lean a) ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_switch a sl) kl locals temps s) S ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_switch a sl) kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step (Clight.globalenv cp) fec S E0 S' /\ state_match p r L' S'.
Proof.
  intros P. apply step_switch_lean;
    [exact (symbols_match_of_program p r cp P) | exact (fields_match_of_program p r cp P) | exact (sizes_agree_of_program p cp P)].
Qed.

(** [step_internal_function_match] at [Clight.globalenv cp]:
    [decl_sizes_agree] and [assign_agree] hold there at every type, so
    parameters of structure and union type included. *)
Corollary step_internal_function_match_of_program p r cp fdl args kl (s : LMemory p r) f vargs k m t S'' :
  program_of_lean (LInput p) = OK cp ->
  state_match p r (LCalling p r fdl args kl s) (Callstate (Internal f) vargs k m) ->
  step (Clight.globalenv cp) (function_entry1 (Clight.globalenv cp)) (Callstate (Internal f) vargs k m) t S'' ->
  t = E0 /\ exists L', Box (LStep p r (LFE1 p r) (LCalling p r fdl args kl s) (LEmpty p r) L') /\
    state_match p r L' S''.
Proof.
  intros P. apply step_internal_function_match;
    [exact (decl_sizes_agree_of_program p r cp _ P) | intros id ty _; exact (assign_agree_of_program p cp ty P)].
Qed.

(** [step_internal_function_lean] at [Clight.globalenv cp]:
    [decl_sizes_agree] and [assign_agree] hold there at every type. *)
Corollary step_internal_function_lean_of_program p r cp fl args kl (s : LMemory p r) S E L' :
  program_of_lean (LInput p) = OK cp ->
  state_match p r (LCalling p r (L.LeanCodegen_CompCert_V318_Clight_Fundef_internal fl) args kl s) S ->
  Box (LStep p r (LFE1 p r) (LCalling p r (L.LeanCodegen_CompCert_V318_Clight_Fundef_internal fl) args kl s) E L') ->
  E = LEmpty p r /\ exists S', step (Clight.globalenv cp) (function_entry1 (Clight.globalenv cp)) S E0 S' /\
    state_match p r L' S'.
Proof.
  intros P. apply step_internal_function_lean;
    [exact (decl_sizes_agree_of_program p r cp _ P) | intros id ty _; exact (assign_agree_of_program p cp ty P)].
Qed.

(** [step_return_0_lean] at [Clight.globalenv cp]: [local_sizes_agree]
    holds there. *)
Corollary step_return_0_lean_of_program p r cp fe fec fl kl locals temps (s : LMemory p r) f st k e le m E L' :
  program_of_lean (LInput p) = OK cp ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_none_inst1 _))
    kl locals temps s) (State f st k e le m) ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_none_inst1 _))
    kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step (Clight.globalenv cp) fec (State f st k e le m) E0 S' /\ state_match p r L' S'.
Proof. intros P. apply step_return_0_lean. exact (local_sizes_agree_of_program p r cp e P). Qed.

(** [step_return_1_lean] at [Clight.globalenv cp]: [local_sizes_agree]
    holds there. *)
Corollary step_return_1_lean_of_program p r cp fe fec fl a kl locals temps (s : LMemory p r) f st k e le m E L' :
  program_of_lean (LInput p) = OK cp ->
  s3_fragment (expr_of_lean a) -> cast_float_free (classify_cast (typeof (expr_of_lean a)) (fn_return f)) ->
  state_match p r (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_some_inst1 _ a))
    kl locals temps s) (State f st k e le m) ->
  Box (LStep p r fe (LExec p r fl (L.LeanCodegen_CompCert_V318_Clight_Statement_return (L.Option_some_inst1 _ a))
    kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step (Clight.globalenv cp) fec (State f st k e le m) E0 S' /\ state_match p r L' S'.
Proof. intros P Fa C. apply step_return_1_lean; [exact Fa | exact C | exact (local_sizes_agree_of_program p r cp e P)]. Qed.

(** [step_skip_call_lean] at [Clight.globalenv cp]: [local_sizes_agree]
    holds there. *)
Corollary step_skip_call_lean_of_program p r cp fe fec fl kl locals temps (s : LMemory p r) f st k e le m E L' :
  program_of_lean (LInput p) = OK cp -> is_call_cont k ->
  state_match p r (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_skip kl locals temps s)
    (State f st k e le m) ->
  Box (LStep p r fe (LExec p r fl L.LeanCodegen_CompCert_V318_Clight_Statement_skip kl locals temps s) E L') ->
  E = LEmpty p r /\ exists S', step (Clight.globalenv cp) fec (State f st k e le m) E0 S' /\ state_match p r L' S'.
Proof. intros P Kc. apply step_skip_call_lean; [exact Kc | exact (local_sizes_agree_of_program p r cp e P)]. Qed.

(** ** One step of [step1] in both directions

    [step1_match_of_program] (from CompCert to Lean) and
    [step1_lean_of_program] (from Lean to CompCert) relate CompCert's
    [step1] at [Clight.globalenv cp] and the Lean [Step] at
    [FunctionEntry1] with the model's [allocator], for every checked
    program [p] whose input translates to [cp], on the states of
    [step1_fragment]. *)

(** The CompCert states of the two theorems: a [State] whose statement is
    in [head_fragment], or is [Scall] of a function expression in
    [s5_fragment] that [classify_fun] classifies as a call at the argument
    types [tyargs], with its arguments in [args_fragment] at [tyargs], or
    is [Sswitch] of an expression in [s5_fragment]; the [Callstate] of an
    internal function; and every [Returnstate].  Outside: [Sbuiltin], the
    [Callstate] of an external function, and the statements whose
    expressions are outside [s5_fragment] or whose casts and conditions
    [head_fragment] excludes (the float cases). *)
Definition step1_fragment (S : state) : Prop :=
  match S with
  | State _ (Scall _ a al) _ _ _ _ =>
      s5_fragment a /\
      match classify_fun (typeof a) with
      | fun_case_f tyargs _ _ => args_fragment al tyargs
      | fun_default => False
      end
  | State _ (Sswitch a _) _ _ _ _ => s5_fragment a
  | State f st _ _ _ _ => head_fragment f st
  | Callstate (Internal _) _ _ _ => True
  | Callstate (External _ _ _ _) _ _ _ => False
  | Returnstate _ _ _ => True
  end.

(** From CompCert to Lean: every [step1] at [Clight.globalenv cp] from a
    state of [step1_fragment] related to a Lean state has the empty trace,
    and the Lean [Step] at [FunctionEntry1] with the model's [allocator]
    goes from the Lean state, with the empty trace, to a state related to
    the CompCert one ([step_match_of_program], [step_call_match] with
    [funct_match_of_program], [step_switch_match_of_program],
    [step_internal_function_match_of_program]). *)
Theorem step1_match_of_program p r cp (S : LState p r) S' t S'' :
  program_of_lean (LInput p) = OK cp -> state_match p r S S' -> step1_fragment S' ->
  step1 (Clight.globalenv cp) S' t S'' ->
  t = E0 /\ exists L', Box (LStep p r (LFE1 p r) S (LEmpty p r) L') /\ state_match p r L' S''.
Proof.
  intros P M F H. unfold step1 in H.
  destruct S' as [f st k e le m | fd vargs k m | v k m].
  - destruct st as [ | a1 a2 | id a | optid a al | optid ef tys al | s1 s2 | a s1 s2 | s1 s2 | | | oa | a sw
      | lbl s1 | lbl ]; cbn [step1_fragment] in F;
      try exact (step_match_of_program p r cp _ _ S _ t S'' P M F H).
    + (* Scall *) destruct F as (Fa & Fl).
      destruct S as [fl sl kl locals temps s | fdl args kl s | v kl s]; cbn [state_match] in M; try contradiction.
      inversion H; subst; try (match goal with D : _ = _ \/ _ = _ |- _ => destruct D as [D|D]; discriminate D end).
      split; [reflexivity|].
      match goal with Cl : classify_fun _ = fun_case_f _ _ _ |- _ => rewrite Cl in Fl end.
      eapply step_call_match;
        [exact (symbols_match_of_program p r cp P) | exact (fields_match_of_program p r cp P)
        | exact (sizes_agree_of_program p cp P) | exact (funct_match_of_program p r cp P) | exact Fa | exact Fl | exact M | eassumption ..].
    + (* Sswitch *)
      destruct S as [fl sl kl locals temps s | fdl args kl s | v kl s]; cbn [state_match] in M; try contradiction.
      inversion H; subst; try (match goal with D : _ = _ \/ _ = _ |- _ => destruct D as [D|D]; discriminate D end).
      split; [reflexivity|].
      eapply step_switch_match_of_program; [exact P | exact F | exact M | eassumption ..].
  - destruct fd as [f | ef tys ty cc]; cbn [step1_fragment] in F; [|contradiction].
    destruct S as [fl sl kl locals temps s | fdl args kl s | v kl s]; cbn [state_match] in M; try contradiction.
    exact (step_internal_function_match_of_program p r cp fdl args kl s f vargs k m t S'' P M H).
  - exact (step_match_of_program p r cp _ _ S _ t S'' P M F H).
Qed.

(** The Lean [Step] has no transition from [break] or [continue] at a
    continuation [control_next] (Statement.v) does not read, nor from a
    returning state at a continuation other than [call]: at these states
    it gives the [SProp] [False]. *)
Lemma control_stuck p r fe : forall (L : LState p r) E L', LStep p r fe L E L' ->
  match L with
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ _ L.LeanCodegen_CompCert_V318_Clight_Statement_break
      _ _ _ _
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_executing _ _
      L.LeanCodegen_CompCert_V318_Clight_Statement_continue _ _ _ _
  | L.LeanCodegen_CompCert_V318_ClightSemantics_State_returning _ _ _ _ =>
      match control_next p r L with Some _ => L.True | None => L.False end
  | _ => L.True
  end.
Proof. intros L E L' H. destruct H; cbn [control_next]; exact L.True_intro. Qed.

(** From Lean to CompCert: every Lean [Step] at [FunctionEntry1] with the
    model's [allocator] from a state related to a state of
    [step1_fragment] is silent, and [step1] at [Clight.globalenv cp] goes
    from the CompCert state, with the empty trace, to a state related to
    the Lean target ([step_control_lean], [control_stuck] and the
    corollaries [step_assign_lean_of_program] to
    [step_skip_call_lean_of_program] above). *)
Theorem step1_lean_of_program p r cp (L : LState p r) S E L' :
  program_of_lean (LInput p) = OK cp -> state_match p r L S -> step1_fragment S ->
  Box (LStep p r (LFE1 p r) L E L') ->
  E = LEmpty p r /\ exists S', step1 (Clight.globalenv cp) S E0 S' /\ state_match p r L' S'.
Proof.
  intros P M F B. unfold step1.
  destruct (control_next p r L) as [L1|] eqn:Q.
  { apply (step_control_lean p r (LFE1 p r) (Clight.globalenv cp) (function_entry1 (Clight.globalenv cp)) L S E L'); [rewrite Q; discriminate | exact M | exact B]. }
  pose proof B as [H]. pose proof (control_stuck p r _ L E L' H) as X. clear H.
  destruct L as [fl sl kl locals temps s | fdl args kl s | v kl s], S as [f st k e le m | fd vargs k m | v' k m];
    cbn [state_match] in M; try contradiction.
  - pose proof M as (Ef & Es & Kc & Lc & T & Mm). subst st.
    destruct sl as [ | a1 a2 | x a | res a al | res ef tys al | l1 l2 | a l1 l2 | l1 l2 | | | [|a] | a ls
      | lbl l1 | lbl ]; cbn [stmt_of_lean step1_fragment head_fragment] in F; cbn [control_next] in Q;
      try discriminate Q.
    + (* skip *)
      destruct kl as [| ls kl | b1 b2 kl | b1 b2 kl | kl | res fl' lc tp kl]; cbn [control_next] in Q;
        try discriminate Q;
        (eapply step_skip_call_lean_of_program; [exact P | | exact M | exact B]);
        destruct k; cbn [cont_match] in Kc; try contradiction; exact I.
    + (* assign *) destruct F as (F1 & F2 & C).
      eapply step_assign_lean_of_program; [exact P | exact F1 | exact F2 | exact C | exact M | exact B].
    + (* setTemp *) eapply step_set_lean_s5_of_program; [exact P | exact F | exact M | exact B].
    + (* call *) destruct F as (Fa & Fl).
      destruct (classify_fun (typeof (expr_of_lean a))) as [tyargs tyres cc|] eqn:Cl; [|contradiction].
      eapply step_call_lean_of_program; [exact P | exact Fa | exact Cl | exact Fl | exact M | exact B].
    + (* builtin *) contradiction.
    + (* ifThenElse *) destruct F as (Fa & Nf & Ns).
      eapply step_ifthenelse_lean_s5_of_program; [exact P | exact Fa | exact Nf | exact Ns | exact M | exact B].
    + (* break *)
      destruct kl as [| ls kl | b1 b2 kl | b1 b2 kl | kl | res fl' lc tp kl]; cbn [control_next] in Q, X;
        try discriminate Q; destruct X.
    + (* continue *)
      destruct kl as [| ls kl | b1 b2 kl | b1 b2 kl | kl | res fl' lc tp kl]; cbn [control_next] in Q, X;
        try discriminate Q; destruct X.
    + (* return none *) eapply step_return_0_lean_of_program; [exact P | exact M | exact B].
    + (* return some *) destruct F as (Fa & C).
      eapply step_return_1_lean_s5_of_program; [exact P | exact Fa | exact C | exact M | exact B].
    + (* switch *) eapply step_switch_lean_of_program; [exact P | exact F | exact M | exact B].
    + (* goto *) eapply step_goto_lean; [exact M | exact B].
  - pose proof M as (Ef & Ea & Kc & Mm). subst fd.
    destruct fdl as [fl | ef tys ty cc]; cbn [fundef_of_lean step1_fragment] in F; [|contradiction].
    eapply step_internal_function_lean_of_program; [exact P | exact M | exact B].
  - destruct kl as [| ls kl | b1 b2 kl | b1 b2 kl | kl | res fl lc tp kl]; cbn [control_next] in Q, X;
      try discriminate Q; destruct X.
Qed.

(** Instances of [step1_fragment]: every [Returnstate]; the [Callstate] of
    every internal function; the [State] of [Sset] of [*p + 1]
    ([head_fragment_set], Statement.v); and the [State] of the call
    [f(1)] of a variable [f] of type [int -> void] ([args_fragment_one],
    Statement.v). *)
Example step1_fragment_returnstate v k m : step1_fragment (Returnstate v k m).
Proof. exact I. Qed.

Example step1_fragment_internal f vargs k m : step1_fragment (Callstate (Internal f) vargs k m).
Proof. exact I. Qed.

Example step1_fragment_set f k e le m :
  step1_fragment (State f (Sset 2%positive (Ebinop Oadd
    (Ederef (Etempvar 1%positive (Tpointer (Tint I32 Signed noattr) noattr)) (Tint I32 Signed noattr))
    (Econst_int Int.one (Tint I32 Signed noattr)) (Tint I32 Signed noattr))) k e le m).
Proof. exact (head_fragment_set f). Qed.

Example step1_fragment_call f k e le m :
  step1_fragment (State f (Scall None
    (Evar 3%positive (Tfunction (Tint I32 Signed noattr :: nil) Tvoid cc_default))
    (Econst_int Int.one (Tint I32 Signed noattr) :: nil)) k e le m).
Proof. exact (conj I args_fragment_one). Qed.

(** ** S7: the states reachable in the fragment

    [step1_fragment_reachable]: if the body of every internal function of
    [cp] is in [stmt_fragment], every state that [star step1] reaches at
    [Clight.globalenv cp] from an initial state of [cp] is in
    [step1_fragment] or is the [Callstate] of an external function.  The
    proof is the invariant [state_fragment]: it holds at the initial states
    ([state_fragment_initial]), [step1] preserves it ([state_fragment_step],
    [state_fragment_star]), and it implies the conclusion
    ([state_fragment_step1_fragment]). *)

(** [stmt_fragment f s]: [step1_fragment] holds at [State f s' k e le m] for
    every [k], [e], [le] and [m] and every substatement [s'] of [s] ([s]
    itself, the parts of [Ssequence], [Sifthenelse], [Sloop] and [Slabel],
    and the statements of the cases of [Sswitch]).  [labeled_fragment f sl]:
    [stmt_fragment f] holds at every statement of [sl]. *)
Fixpoint stmt_fragment (f : function) (s : statement) : Prop :=
  (forall k e le m, step1_fragment (State f s k e le m)) /\
  match s with
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => stmt_fragment f s1 /\ stmt_fragment f s2
  | Slabel _ s1 => stmt_fragment f s1
  | Sswitch _ sl => labeled_fragment f sl
  | _ => True
  end
with labeled_fragment (f : function) (sl : labeled_statements) : Prop :=
  match sl with
  | LSnil => True
  | LScons _ s sl1 => stmt_fragment f s /\ labeled_fragment f sl1
  end.

(** An internal function whose body is in [stmt_fragment] of the function;
    every external function. *)
Definition fundef_fragment (fd : fundef) : Prop :=
  match fd with Internal f => stmt_fragment f (fn_body f) | External _ _ _ _ => True end.

(** [cont_fragment f k]: the statements of [Kseq], [Kloop1] and [Kloop2] in
    [k] are in [stmt_fragment] of [f] up to the first [Kcall o g e le k1];
    there the body of [g] is in [stmt_fragment g], and [k1] is in
    [cont_fragment g]. *)
Fixpoint cont_fragment (f : function) (k : cont) : Prop :=
  match k with
  | Kstop => True
  | Kseq s k1 => stmt_fragment f s /\ cont_fragment f k1
  | Kloop1 s1 s2 k1 | Kloop2 s1 s2 k1 => stmt_fragment f s1 /\ stmt_fragment f s2 /\ cont_fragment f k1
  | Kswitch k1 => cont_fragment f k1
  | Kcall _ g _ _ k1 => stmt_fragment g (fn_body g) /\ cont_fragment g k1
  end.

(** The invariant: at [State f s k e le m], the body of [f] and [s] are in
    [stmt_fragment f] and [k] is in [cont_fragment f]; at [Callstate fd vargs
    k m], [fd] is in [fundef_fragment] and [k] is in [cont_fragment g] for
    every [g]; at [Returnstate v k m], [k] is in [cont_fragment g] for every
    [g]. *)
Definition state_fragment (S : state) : Prop :=
  match S with
  | State f s k _ _ _ => stmt_fragment f (fn_body f) /\ stmt_fragment f s /\ cont_fragment f k
  | Callstate fd _ k _ => fundef_fragment fd /\ forall g, cont_fragment g k
  | Returnstate _ k _ => forall g, cont_fragment g k
  end.

(** [step1_fragment] holds at a [State] whose statement is in
    [stmt_fragment]. *)
Lemma stmt_fragment_head f s k e le m : stmt_fragment f s -> step1_fragment (State f s k e le m).
Proof. destruct s; intros H; exact (proj1 H k e le m). Qed.

(** [Sskip] is in [stmt_fragment f] for every [f]. *)
Lemma stmt_fragment_skip f : stmt_fragment f Sskip.
Proof. split; [intros; exact I | exact I]. Qed.

(** [Sloop s1 s2] is in [stmt_fragment f] if [s1] and [s2] are. *)
Lemma stmt_fragment_loop f s1 s2 : stmt_fragment f s1 -> stmt_fragment f s2 -> stmt_fragment f (Sloop s1 s2).
Proof. intros H1 H2. split; [intros; exact I | exact (conj H1 H2)]. Qed.

(** [Sreturn (Some a)] is in [stmt_fragment f] for every [a] in
    [s5_fragment] whose type is the return type of [f], [float] and
    [single] included ([cast_float_free_same]). *)
Lemma stmt_fragment_return_same f a :
  s5_fragment a -> typeof a = fn_return f -> stmt_fragment f (Sreturn (Some a)).
Proof. intros F T. split; [intros; split; [exact F | rewrite T; apply cast_float_free_same] | exact I]. Qed.

(** [call_cont k] is in [cont_fragment g] for every [g] if [k] is in
    [cont_fragment f]. *)
Lemma cont_fragment_call_cont f k : cont_fragment f k -> forall g, cont_fragment g (call_cont k).
Proof.
  induction k as [| s k IH | s1 s2 k IH | s1 s2 k IH | k IH | o h e le k IH]; cbn [call_cont cont_fragment];
    intros H g.
  - exact I.
  - exact (IH (proj2 H) g).
  - exact (IH (proj2 (proj2 H)) g).
  - exact (IH (proj2 (proj2 H)) g).
  - exact (IH H g).
  - exact H.
Qed.

(** [seq_of_labeled_statement sl] is in [stmt_fragment f] if [sl] is in
    [labeled_fragment f]. *)
Lemma seq_of_labeled_fragment f sl : labeled_fragment f sl -> stmt_fragment f (seq_of_labeled_statement sl).
Proof.
  induction sl as [| o s sl IH]; cbn [seq_of_labeled_statement labeled_fragment]; intros H.
  - exact (stmt_fragment_skip f).
  - split; [intros; exact I | exact (conj (proj1 H) (IH (proj2 H)))].
Qed.

(** [select_switch n sl] is in [labeled_fragment f] if [sl] is. *)
Lemma select_switch_fragment f sl n : labeled_fragment f sl -> labeled_fragment f (select_switch n sl).
Proof.
  intros H. unfold select_switch.
  assert (D : forall sl, labeled_fragment f sl -> labeled_fragment f (select_switch_default sl)).
  { induction sl0 as [| [c|] s sl0 IH]; cbn [select_switch_default labeled_fragment]; intros F;
      [exact F | exact (IH (proj2 F)) | exact F]. }
  assert (C : forall sl sl', labeled_fragment f sl -> select_switch_case n sl = Some sl' -> labeled_fragment f sl').
  { induction sl0 as [| [c|] s sl0 IH]; cbn [select_switch_case labeled_fragment]; intros sl' F E.
    - discriminate E.
    - destruct (zeq c n); [injection E as <-; exact F | exact (IH sl' (proj2 F) E)].
    - exact (IH sl' (proj2 F) E). }
  destruct (select_switch_case n sl) as [sl'|] eqn:E; [exact (C sl sl' H E) | exact (D sl H)].
Qed.

(** If [find_label lbl s k] (or [find_label_ls lbl l k]) is [Some (s', k')],
    [s] (or [l]) is in the fragment of [f] and [k] is in [cont_fragment f],
    then [s'] is in [stmt_fragment f] and [k'] is in [cont_fragment f]. *)
Lemma find_label_fragment f lbl :
  (forall s k s' k', find_label lbl s k = Some (s', k') -> stmt_fragment f s -> cont_fragment f k ->
     stmt_fragment f s' /\ cont_fragment f k') /\
  (forall l k s' k', find_label_ls lbl l k = Some (s', k') -> labeled_fragment f l -> cont_fragment f k ->
     stmt_fragment f s' /\ cont_fragment f k').
Proof.
  apply statement_labeled_mutind_sizes; intros; cbn [find_label find_label_ls] in *; try discriminate.
  - (* Ssequence *) destruct H2 as [_ [F1 F2]].
    destruct (find_label lbl s (Kseq s0 k)) as [[s1 k1]|] eqn:E.
    + injection H1 as <- <-. exact (H _ _ _ E F1 (conj F2 H3)).
    + exact (H0 _ _ _ H1 F2 H3).
  - (* Sifthenelse *) destruct H2 as [_ [F1 F2]].
    destruct (find_label lbl s k) as [[s1 k1]|] eqn:E.
    + injection H1 as <- <-. exact (H _ _ _ E F1 H3).
    + exact (H0 _ _ _ H1 F2 H3).
  - (* Sloop *) destruct H2 as [_ [F1 F2]].
    destruct (find_label lbl s (Kloop1 s s0 k)) as [[s1 k1]|] eqn:E.
    + injection H1 as <- <-. exact (H _ _ _ E F1 (conj F1 (conj F2 H3))).
    + exact (H0 _ _ _ H1 F2 (conj F1 (conj F2 H3))).
  - (* Sswitch *) exact (H _ _ _ H0 (proj2 H1) H2).
  - (* Slabel *) destruct (ident_eq lbl l) as [_|_].
    + injection H0 as <- <-. exact (conj (proj2 H1) H2).
    + exact (H _ _ _ H0 (proj2 H1) H2).
  - (* LScons *) destruct H2 as [F1 F2].
    destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) k)) as [[s1 k1]|] eqn:E.
    + injection H1 as <- <-. exact (H _ _ _ E F1 (conj (seq_of_labeled_fragment f l F2) H3)).
    + exact (H0 _ _ _ H1 F2 H3).
Qed.

(** [step1] at [ge] preserves [state_fragment] if the function of the
    [Callstate] it reaches, if any, is in [fundef_fragment]. *)
Lemma state_fragment_step_callee (ge : genv) S t S' :
  step1 ge S t S' -> state_fragment S ->
  (forall fd vargs k m, S' = Callstate fd vargs k m -> fundef_fragment fd) -> state_fragment S'.
Proof.
  intros H Z Pc. destruct H; cbn [state_fragment cont_fragment] in Z |- *.
  - (* assign *) exact (conj (proj1 Z) (conj (stmt_fragment_skip f) (proj2 (proj2 Z)))).
  - (* set *) exact (conj (proj1 Z) (conj (stmt_fragment_skip f) (proj2 (proj2 Z)))).
  - (* call *) exact (conj (Pc _ _ _ _ eq_refl) (fun _ => conj (proj1 Z) (proj2 (proj2 Z)))).
  - (* builtin *) exact (conj (proj1 Z) (conj (stmt_fragment_skip f) (proj2 (proj2 Z)))).
  - (* seq *) destruct Z as (B & (_ & F1 & F2) & Fk). exact (conj B (conj F1 (conj F2 Fk))).
  - (* skip_seq *) destruct Z as (B & _ & Fs & Fk). exact (conj B (conj Fs Fk)).
  - (* continue_seq *) destruct Z as (B & Fc & _ & Fk). exact (conj B (conj Fc Fk)).
  - (* break_seq *) destruct Z as (B & Fb & _ & Fk). exact (conj B (conj Fb Fk)).
  - (* ifthenelse *) destruct Z as (B & (_ & F1 & F2) & Fk).
    destruct b; [exact (conj B (conj F1 Fk)) | exact (conj B (conj F2 Fk))].
  - (* loop *) destruct Z as (B & (_ & F1 & F2) & Fk). exact (conj B (conj F1 (conj F1 (conj F2 Fk)))).
  - (* skip_or_continue_loop1 *) destruct Z as (B & _ & F1 & F2 & Fk).
    exact (conj B (conj F2 (conj F1 (conj F2 Fk)))).
  - (* break_loop1 *) destruct Z as (B & _ & _ & _ & Fk). exact (conj B (conj (stmt_fragment_skip f) Fk)).
  - (* skip_loop2 *) destruct Z as (B & _ & F1 & F2 & Fk).
    exact (conj B (conj (stmt_fragment_loop f s1 s2 F1 F2) Fk)).
  - (* break_loop2 *) destruct Z as (B & _ & _ & _ & Fk). exact (conj B (conj (stmt_fragment_skip f) Fk)).
  - (* return_0 *) exact (cont_fragment_call_cont f k (proj2 (proj2 Z))).
  - (* return_1 *) exact (cont_fragment_call_cont f k (proj2 (proj2 Z))).
  - (* skip_call *) intros g. destruct k; cbn [is_call_cont] in H; try contradiction;
      [exact I | exact (proj2 (proj2 Z))].
  - (* switch *) destruct Z as (B & (_ & Fl) & Fk).
    exact (conj B (conj (seq_of_labeled_fragment f _ (select_switch_fragment f sl n Fl)) Fk)).
  - (* skip_break_switch *) destruct Z as (B & _ & Fk). exact (conj B (conj (stmt_fragment_skip f) Fk)).
  - (* continue_switch *) destruct Z as (B & Fc & Fk). exact (conj B (conj Fc Fk)).
  - (* label *) destruct Z as (B & (_ & Fs) & Fk). exact (conj B (conj Fs Fk)).
  - (* goto *) destruct Z as (B & _ & Fk).
    exact (conj B (proj1 (find_label_fragment f lbl) _ _ _ _ H B (cont_fragment_call_cont f k Fk f))).
  - (* internal_function *) exact (conj (proj1 Z) (conj (proj1 Z) (proj2 Z f))).
  - (* external_function *) exact (proj2 Z).
  - (* returnstate *) destruct (Z f) as (B & Fk). exact (conj B (conj (stmt_fragment_skip f) Fk)).
Qed.

(** [step1] at [ge] preserves [state_fragment] if every function that
    [Genv.find_funct ge] finds is in [fundef_fragment]. *)
Theorem state_fragment_step (ge : genv) S t S' :
  (forall v fd, Genv.find_funct ge v = Some fd -> fundef_fragment fd) ->
  step1 ge S t S' -> state_fragment S -> state_fragment S'.
Proof.
  intros Fd H Z. apply (state_fragment_step_callee ge S t S' H Z).
  intros fd vargs k m E. destruct H; try discriminate E.
  injection E as <- _ _ _. exact (Fd _ _ H2).
Qed.

(** [Smallstep.star step1] at [ge] preserves [state_fragment] under the
    hypothesis of [state_fragment_step]. *)
Corollary state_fragment_star (ge : genv) S t S' :
  (forall v fd, Genv.find_funct ge v = Some fd -> fundef_fragment fd) ->
  Smallstep.star step1 ge S t S' -> state_fragment S -> state_fragment S'.
Proof.
  intros Fd H. induction H as [S | S1 t1 S2 t2 S3 t12 H1 H2 IH E]; [tauto|].
  intros Z. exact (IH (state_fragment_step ge S1 t1 S2 Fd H1 Z)).
Qed.

(** Every initial state of [cp] is in [state_fragment] if every function
    that [Genv.find_funct (Clight.globalenv cp)] finds is in
    [fundef_fragment]. *)
Lemma state_fragment_initial cp S :
  (forall v fd, Genv.find_funct (Clight.globalenv cp) v = Some fd -> fundef_fragment fd) ->
  initial_state cp S -> state_fragment S.
Proof.
  intros Fd [b f m0 ge0 _ _ Hf _]. cbn [state_fragment cont_fragment]. split; [|exact (fun _ => I)].
  apply (Fd (Vptr b Ptrofs.zero)). rewrite Genv.find_funct_find_funct_ptr. exact Hf.
Qed.

(** A state in [state_fragment] is in [step1_fragment] or is the
    [Callstate] of an external function. *)
Lemma state_fragment_step1_fragment S :
  state_fragment S ->
  step1_fragment S \/ exists ef tys ty cc vargs k m, S = Callstate (External ef tys ty cc) vargs k m.
Proof.
  destruct S as [f s k e le m | [f | ef tys ty cc] vargs k m | v k m]; cbn [state_fragment]; intros Z.
  - left. exact (stmt_fragment_head f s k e le m (proj1 (proj2 Z))).
  - left. exact I.
  - right. exists ef, tys, ty, cc, vargs, k, m. reflexivity.
  - left. exact I.
Qed.

(** S7: if the body of every internal function in [prog_defs cp] is in
    [stmt_fragment] of the function, every state that [Smallstep.star step1]
    reaches at [Clight.globalenv cp] from an initial state of [cp] is in
    [step1_fragment] or is the [Callstate] of an external function. *)
Theorem step1_fragment_reachable cp S0 t S :
  (forall id f, In (id, Gfun (Internal f)) (Ctypes.prog_defs cp) -> stmt_fragment f (fn_body f)) ->
  initial_state cp S0 -> Smallstep.star step1 (Clight.globalenv cp) S0 t S ->
  step1_fragment S \/ exists ef tys ty cc vargs k m, S = Callstate (External ef tys ty cc) vargs k m.
Proof.
  intros P Init H.
  assert (Fd : forall v fd, Genv.find_funct (Clight.globalenv cp) v = Some fd -> fundef_fragment fd).
  { intros v [f | ef tys ty cc] F; cbn [fundef_fragment]; [|exact I].
    apply Genv.find_funct_inversion in F. destruct F as [id In]. exact (P id f In). }
  exact (state_fragment_step1_fragment S (state_fragment_star _ _ _ _ Fd H (state_fragment_initial cp S0 Fd Init))).
Qed.

(** Instances of [stmt_fragment]: [Sreturn None], and the body
    [Ssequence (Sset 2 (Ebinop Oadd ( *p) 1)) (Sreturn None)] of
    [step1_fragment_set]. *)
Example stmt_fragment_return f : stmt_fragment f (Sreturn None).
Proof. split; [intros; exact I | exact I]. Qed.

Example stmt_fragment_set_return f :
  stmt_fragment f (Ssequence (Sset 2%positive (Ebinop Oadd
    (Ederef (Etempvar 1%positive (Tpointer (Tint I32 Signed noattr) noattr)) (Tint I32 Signed noattr))
    (Econst_int Int.one (Tint I32 Signed noattr)) (Tint I32 Signed noattr))) (Sreturn None)).
Proof.
  split; [intros; exact I|]. split; [|exact (stmt_fragment_return f)].
  split; [exact (step1_fragment_set f) | exact I].
Qed.

(** The body of lean.h's scalar field getters [lean_ctor_get_uint8] ..
    [lean_ctor_get_float32] in Clight at the result type [t] (clightgen's, as
    for [lean_ctor_get_float] at [t = tdouble]): [tmp = cptr(o)], then
    [return *(t * )((unsigned char * )tmp + offset)]. *)
Definition ctor_get_body (cptr o offset tmp sid : ident) (t : type) : statement :=
  Ssequence
    (Scall (Some tmp)
      (Evar cptr (Tfunction (Tpointer (Tstruct sid noattr) noattr :: nil)
        (Tpointer (Tpointer (Tstruct sid noattr) noattr) noattr) cc_default))
      (Etempvar o (Tpointer (Tstruct sid noattr) noattr) :: nil))
    (Sreturn (Some (Ederef (Ecast (Ebinop Oadd
      (Ecast (Etempvar tmp (Tpointer (Tpointer (Tstruct sid noattr) noattr) noattr))
        (Tpointer (Tint I8 Unsigned noattr) noattr))
      (Etempvar offset (Tint I32 Unsigned noattr)) (Tpointer (Tint I8 Unsigned noattr) noattr))
      (Tpointer t noattr)) t))).

(** The getter body is in [stmt_fragment f] at the return type of [f], at
    every identifier and structure name: at [double] and [float]
    ([lean_ctor_get_float], [lean_ctor_get_float32]) its return cast is
    [cast_case_f2f] or [cast_case_s2s]. *)
Example stmt_fragment_ctor_get f cptr o offset tmp sid :
  stmt_fragment f (ctor_get_body cptr o offset tmp sid (fn_return f)).
Proof.
  split; [intros; exact I|]. split.
  - split; [intros; cbn; repeat split | exact I].
  - apply stmt_fragment_return_same; [|reflexivity].
    cbn. repeat split. do 5 right; left. split; [reflexivity | discriminate].
Qed.

(** A program in the fragment: [return_zero_program] has the one function
    [main_return_zero] of type [int (void)], whose body returns the [int]
    constant 0.  The hypothesis of [step1_fragment_reachable] holds at it
    ([return_zero_program_fragment]), and it has an initial state
    ([return_zero_program_initial]). *)
Definition main_return_zero : function :=
  {| fn_return := Tint I32 Signed noattr; fn_callconv := cc_default; fn_params := nil; fn_vars := nil;
     fn_temps := nil; fn_body := Sreturn (Some (Econst_int Int.zero (Tint I32 Signed noattr))) |}.

Definition return_zero_program : Clight.program :=
  {| prog_defs := (1%positive, Gfun (Internal main_return_zero)) :: nil; prog_public := 1%positive :: nil;
     prog_main := 1%positive; prog_types := nil; prog_comp_env := PTree.empty _; prog_comp_env_eq := eq_refl |}.

Example return_zero_program_fragment id f :
  In (id, Gfun (Internal f)) (Ctypes.prog_defs return_zero_program) -> stmt_fragment f (fn_body f).
Proof.
  intros [E | []]. injection E as <- <-. split; [intros; cbn; repeat split; exact I | exact I].
Qed.

Example return_zero_program_initial : exists S0, initial_state return_zero_program S0.
Proof.
  destruct (Genv.init_mem_exists return_zero_program) as [m0 M].
  { intros id v [E | []]. discriminate E. }
  exists (Callstate (Internal main_return_zero) nil Kstop m0).
  apply (initial_state_intro return_zero_program 1%positive); [exact M | reflexivity | reflexivity | reflexivity].
Qed.

(** ** S7: [star step1] against [Steps]

    [star_step1_match_of_program]: if every function that
    [Genv.find_funct (Clight.globalenv cp)] finds is internal with a body in
    [stmt_fragment], every [star step1] at [Clight.globalenv cp] from a state
    in [state_internal] related to a Lean state has the empty trace and is
    matched by Lean [Steps] at [FunctionEntry1] with the model's [allocator],
    all of whose traces are empty, to a related state.
    [star_step1_lean_of_program]: under the same hypothesis, every such Lean
    [Steps] from a Lean state related to a state in [state_internal] has
    empty traces and is matched by [star step1] with the empty trace to a
    related state, under [StrictProp.Squash]. *)

(** The imported [ClightSemantics.Steps] at [clightModel] and [FunctionEntry1]
    with the model's [allocator]. *)
Local Abbreviation LSteps p r :=
  (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps (CM p r) (LFE1 p r)).

(** The Lean list of [n] empty traces. *)
Fixpoint empty_traces p r (n : nat) :
    L.List_inst1 (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Trace (CM p r)) :=
  match n with
  | O => L.List_nil_inst1 _
  | S n => L.List_cons_inst1 _ (LEmpty p r) (empty_traces p r n)
  end.

(** An internal function whose body is in [stmt_fragment] of the
    function. *)
Definition fundef_internal (fd : fundef) : Prop :=
  match fd with Internal f => stmt_fragment f (fn_body f) | External _ _ _ _ => False end.

(** [state_fragment], and not the [Callstate] of an external function. *)
Definition state_internal (S : state) : Prop :=
  state_fragment S /\ match S with Callstate (External _ _ _ _) _ _ _ => False | _ => True end.

(** [step1] at [ge] preserves [state_internal] if every function that
    [Genv.find_funct ge] finds is in [fundef_internal]. *)
Lemma state_internal_step (ge : genv) S t S' :
  (forall v fd, Genv.find_funct ge v = Some fd -> fundef_internal fd) ->
  step1 ge S t S' -> state_internal S -> state_internal S'.
Proof.
  intros Fi H [Z X].
  assert (Fd : forall v fd, Genv.find_funct ge v = Some fd -> fundef_fragment fd).
  { intros v [f | ef tys ty cc] F; cbn [fundef_fragment]; [exact (Fi v _ F) | exact I]. }
  split; [exact (state_fragment_step ge S t S' Fd H Z)|].
  destruct H; cbn in X |- *; try exact I; try contradiction.
  destruct fd; [exact I | exact (Fi _ _ H2)].
Qed.

(** Every initial state of [cp] is in [state_internal] if every function
    that [Genv.find_funct (Clight.globalenv cp)] finds is in
    [fundef_internal]. *)
Lemma state_internal_initial cp S :
  (forall v fd, Genv.find_funct (Clight.globalenv cp) v = Some fd -> fundef_internal fd) ->
  initial_state cp S -> state_internal S.
Proof.
  intros Fi Init.
  assert (Fd : forall v fd, Genv.find_funct (Clight.globalenv cp) v = Some fd -> fundef_fragment fd).
  { intros v [f | ef tys ty cc] F; cbn [fundef_fragment]; [exact (Fi v _ F) | exact I]. }
  split; [exact (state_fragment_initial cp S Fd Init)|].
  destruct Init as [b f m0 ge0 _ _ Hf _].
  pose proof (Fi (Vptr b Ptrofs.zero) f) as Ff. rewrite Genv.find_funct_find_funct_ptr in Ff.
  specialize (Ff Hf). destruct f; [exact I | exact Ff].
Qed.

(** *** Programs with external functions

    The hypothesis of [star_step1_match_of_program] and
    [star_step1_lean_of_program] excludes every external function that
    [Genv.find_funct] finds, so every program that declares one.  The
    theorems below take a predicate [A] on the functions a run may call,
    and require it only at the functions that the calls of the run reach:
    every [Scall] of a body in the run satisfies [call_ok], under an
    invariant [E] on the local environment of the function, which
    [function_entry1] establishes.  A program may declare external
    functions that [A] excludes; at the external functions [A] admits, the
    theorems take the step correspondence ([step1_matched],
    [step1_lean_matched]).  [env_in] is the invariant of the instances:
    every local variable is a parameter or a variable of the function. *)

(** Every identifier [e] binds is a parameter or a variable of [f]. *)
Definition env_in (f : function) (e : env) : Prop :=
  forall id, e ! id <> None -> In id (var_names (fn_params f ++ fn_vars f)).

(** An identifier that [alloc_variables] binds is bound in the first
    environment or is one of the variables. *)
Lemma alloc_variables_bound (ge : genv) e m vars e' m' :
  alloc_variables ge e m vars e' m' -> forall id, e' ! id <> None -> e ! id <> None \/ In id (var_names vars).
Proof.
  induction 1 as [e0 m0 | e0 m0 id0 ty vars0 m1 b1 m2 e2 Ha Hv IH]; intros x N; [left; exact N|].
  unfold var_names; cbn [map fst In]. destruct (IH x N) as [N1 | I1]; [|right; right; exact I1].
  rewrite PTree.gsspec in N1. destruct (peq x id0) as [-> | _]; [right; left; reflexivity | left; exact N1].
Qed.

(** [function_entry1] establishes [env_in]. *)
Lemma function_entry1_env_in (ge : genv) f vargs m e le m' :
  function_entry1 ge f vargs m e le m' -> env_in f e.
Proof.
  intros [m1 _ Hal _ _] id N.
  destruct (alloc_variables_bound ge empty_env m _ e m1 Hal id N) as [N0 | I]; [|exact I].
  contradiction N0. apply PTree.gempty.
Qed.

(** Every function that the function expression [a] of a call in [f]
    designates is in [A], at every environment of [f] in [E]. *)
Definition call_ok (ge : genv) (A : fundef -> Prop) (E : function -> env -> Prop) (f : function) (a : expr) :
    Prop :=
  forall e le m vf fd, E f e -> eval_expr ge e le m a vf -> Genv.find_funct ge vf = Some fd -> A fd.

(** [stmt_calls ge A E f s]: every [Scall] in [s] satisfies [call_ok];
    [labeled_calls] for the cases of a [Sswitch]. *)
Fixpoint stmt_calls (ge : genv) (A : fundef -> Prop) (E : function -> env -> Prop) (f : function)
    (s : statement) : Prop :=
  match s with
  | Scall _ a _ => call_ok ge A E f a
  | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 => stmt_calls ge A E f s1 /\ stmt_calls ge A E f s2
  | Slabel _ s1 => stmt_calls ge A E f s1
  | Sswitch _ sl => labeled_calls ge A E f sl
  | _ => True
  end
with labeled_calls (ge : genv) (A : fundef -> Prop) (E : function -> env -> Prop) (f : function)
    (sl : labeled_statements) : Prop :=
  match sl with
  | LSnil => True
  | LScons _ s sl1 => stmt_calls ge A E f s /\ labeled_calls ge A E f sl1
  end.

(** [cont_calls ge A E f k]: the statements of [k] are in [stmt_calls] of
    [f] up to the first [Kcall o g e le k1]; there the body of [g] is in
    [stmt_calls] of [g], [e] is in [E g], and [k1] is in [cont_calls] of
    [g]. *)
Fixpoint cont_calls (ge : genv) (A : fundef -> Prop) (E : function -> env -> Prop) (f : function) (k : cont) :
    Prop :=
  match k with
  | Kstop => True
  | Kseq s k1 => stmt_calls ge A E f s /\ cont_calls ge A E f k1
  | Kloop1 s1 s2 k1 | Kloop2 s1 s2 k1 =>
      stmt_calls ge A E f s1 /\ stmt_calls ge A E f s2 /\ cont_calls ge A E f k1
  | Kswitch k1 => cont_calls ge A E f k1
  | Kcall _ g e _ k1 => stmt_calls ge A E g (fn_body g) /\ E g e /\ cont_calls ge A E g k1
  end.

(** The invariant on calls: at [State f s k e le m], the body of [f] and
    [s] are in [stmt_calls] of [f], [e] is in [E f] and [k] is in
    [cont_calls] of [f]; at [Callstate fd vargs k m], [fd] is in [A] and [k]
    is in [cont_calls g] for every [g]; at [Returnstate v k m], [k] is in
    [cont_calls g] for every [g]. *)
Definition state_calls (ge : genv) (A : fundef -> Prop) (E : function -> env -> Prop) (S : state) : Prop :=
  match S with
  | State f s k e _ _ =>
      stmt_calls ge A E f (fn_body f) /\ stmt_calls ge A E f s /\ E f e /\ cont_calls ge A E f k
  | Callstate fd _ k _ => A fd /\ forall g, cont_calls ge A E g k
  | Returnstate _ k _ => forall g, cont_calls ge A E g k
  end.

(** [call_cont k] is in [cont_calls g] for every [g] if [k] is in
    [cont_calls f]. *)
Lemma cont_calls_call_cont ge A E f k : cont_calls ge A E f k -> forall g, cont_calls ge A E g (call_cont k).
Proof.
  induction k as [| s k IH | s1 s2 k IH | s1 s2 k IH | k IH | o h e le k IH]; cbn [call_cont cont_calls];
    intros H g.
  - exact I.
  - exact (IH (proj2 H) g).
  - exact (IH (proj2 (proj2 H)) g).
  - exact (IH (proj2 (proj2 H)) g).
  - exact (IH H g).
  - exact H.
Qed.

(** [seq_of_labeled_statement sl] is in [stmt_calls] of [f] if [sl] is in
    [labeled_calls] of [f]. *)
Lemma seq_of_labeled_calls ge A E f sl :
  labeled_calls ge A E f sl -> stmt_calls ge A E f (seq_of_labeled_statement sl).
Proof.
  induction sl as [| o s sl IH]; cbn [seq_of_labeled_statement labeled_calls stmt_calls]; intros H.
  - exact I.
  - exact (conj (proj1 H) (IH (proj2 H))).
Qed.

(** [select_switch n sl] is in [labeled_calls] of [f] if [sl] is. *)
Lemma select_switch_calls ge A E f sl n : labeled_calls ge A E f sl -> labeled_calls ge A E f (select_switch n sl).
Proof.
  intros H. unfold select_switch.
  assert (D : forall sl, labeled_calls ge A E f sl -> labeled_calls ge A E f (select_switch_default sl)).
  { induction sl0 as [| [c|] s sl0 IH]; cbn [select_switch_default labeled_calls]; intros F;
      [exact F | exact (IH (proj2 F)) | exact F]. }
  assert (C : forall sl sl', labeled_calls ge A E f sl -> select_switch_case n sl = Some sl' ->
    labeled_calls ge A E f sl').
  { induction sl0 as [| [c|] s sl0 IH]; cbn [select_switch_case labeled_calls]; intros sl' F Q.
    - discriminate Q.
    - destruct (zeq c n); [injection Q as <-; exact F | exact (IH sl' (proj2 F) Q)].
    - exact (IH sl' (proj2 F) Q). }
  destruct (select_switch_case n sl) as [sl'|] eqn:Q; [exact (C sl sl' H Q) | exact (D sl H)].
Qed.

(** If [find_label lbl s k] (or [find_label_ls lbl l k]) is [Some (s', k')],
    [s] (or [l]) is in [stmt_calls] (or [labeled_calls]) of [f] and [k] is
    in [cont_calls] of [f], then [s'] is in [stmt_calls] of [f] and [k'] is
    in [cont_calls] of [f]. *)
Lemma find_label_calls ge A E f lbl :
  (forall s k s' k', find_label lbl s k = Some (s', k') -> stmt_calls ge A E f s -> cont_calls ge A E f k ->
     stmt_calls ge A E f s' /\ cont_calls ge A E f k') /\
  (forall l k s' k', find_label_ls lbl l k = Some (s', k') -> labeled_calls ge A E f l ->
     cont_calls ge A E f k -> stmt_calls ge A E f s' /\ cont_calls ge A E f k').
Proof.
  apply statement_labeled_mutind_sizes; intros; cbn [find_label find_label_ls] in *; try discriminate.
  - (* Ssequence *) destruct H2 as [F1 F2].
    destruct (find_label lbl s (Kseq s0 k)) as [[s1 k1]|] eqn:Q.
    + injection H1 as <- <-. exact (H _ _ _ Q F1 (conj F2 H3)).
    + exact (H0 _ _ _ H1 F2 H3).
  - (* Sifthenelse *) destruct H2 as [F1 F2].
    destruct (find_label lbl s k) as [[s1 k1]|] eqn:Q.
    + injection H1 as <- <-. exact (H _ _ _ Q F1 H3).
    + exact (H0 _ _ _ H1 F2 H3).
  - (* Sloop *) destruct H2 as [F1 F2].
    destruct (find_label lbl s (Kloop1 s s0 k)) as [[s1 k1]|] eqn:Q.
    + injection H1 as <- <-. exact (H _ _ _ Q F1 (conj F1 (conj F2 H3))).
    + exact (H0 _ _ _ H1 F2 (conj F1 (conj F2 H3))).
  - (* Sswitch *) exact (H _ _ _ H0 H1 H2).
  - (* Slabel *) destruct (ident_eq lbl l) as [_|_].
    + injection H0 as <- <-. exact (conj H1 H2).
    + exact (H _ _ _ H0 H1 H2).
  - (* LScons *) destruct H2 as [F1 F2].
    destruct (find_label lbl s (Kseq (seq_of_labeled_statement l) k)) as [[s1 k1]|] eqn:Q.
    + injection H1 as <- <-. exact (H _ _ _ Q F1 (conj (seq_of_labeled_calls ge A E f l F2) H3)).
    + exact (H0 _ _ _ H1 F2 H3).
Qed.

(** [step1] at [ge] preserves [state_calls] if the body of every function
    in [A] is in [stmt_calls] and [function_entry1] establishes [E]. *)
Lemma state_calls_step (ge : genv) A E S t S' :
  (forall f, A (Internal f) -> stmt_calls ge A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 ge f vargs m e le m' -> E f e) ->
  step1 ge S t S' -> state_calls ge A E S -> state_calls ge A E S'.
Proof.
  intros Pa Pe H Z. destruct H; cbn [state_calls cont_calls stmt_calls] in Z |- *.
  - (* assign *) exact Z.
  - (* set *) exact Z.
  - (* call *) destruct Z as (B & Ca & En & Fk).
    exact (conj (Ca _ _ _ _ _ En H0 H2) (fun _ => conj B (conj En Fk))).
  - (* builtin *) exact Z.
  - (* seq *) destruct Z as (B & (F1 & F2) & En & Fk). exact (conj B (conj F1 (conj En (conj F2 Fk)))).
  - (* skip_seq *) destruct Z as (B & _ & En & Fs & Fk). exact (conj B (conj Fs (conj En Fk))).
  - (* continue_seq *) destruct Z as (B & Fc & En & _ & Fk). exact (conj B (conj Fc (conj En Fk))).
  - (* break_seq *) destruct Z as (B & Fb & En & _ & Fk). exact (conj B (conj Fb (conj En Fk))).
  - (* ifthenelse *) destruct Z as (B & (F1 & F2) & En & Fk).
    destruct b; [exact (conj B (conj F1 (conj En Fk))) | exact (conj B (conj F2 (conj En Fk)))].
  - (* loop *) destruct Z as (B & (F1 & F2) & En & Fk).
    exact (conj B (conj F1 (conj En (conj F1 (conj F2 Fk))))).
  - (* skip_or_continue_loop1 *) destruct Z as (B & _ & En & F1 & F2 & Fk).
    exact (conj B (conj F2 (conj En (conj F1 (conj F2 Fk))))).
  - (* break_loop1 *) destruct Z as (B & _ & En & _ & _ & Fk). exact (conj B (conj I (conj En Fk))).
  - (* skip_loop2 *) destruct Z as (B & _ & En & F1 & F2 & Fk). exact (conj B (conj (conj F1 F2) (conj En Fk))).
  - (* break_loop2 *) destruct Z as (B & _ & En & _ & _ & Fk). exact (conj B (conj I (conj En Fk))).
  - (* return_0 *) exact (cont_calls_call_cont ge A E f k (proj2 (proj2 (proj2 Z)))).
  - (* return_1 *) exact (cont_calls_call_cont ge A E f k (proj2 (proj2 (proj2 Z)))).
  - (* skip_call *) intros g. destruct k; cbn [is_call_cont] in H; try contradiction;
      [exact I | exact (proj2 (proj2 (proj2 Z)))].
  - (* switch *) destruct Z as (B & Fl & En & Fk).
    exact (conj B (conj (seq_of_labeled_calls ge A E f _ (select_switch_calls ge A E f sl n Fl)) (conj En Fk))).
  - (* skip_break_switch *) destruct Z as (B & _ & En & Fk). exact (conj B (conj I (conj En Fk))).
  - (* continue_switch *) exact Z.
  - (* label *) exact Z.
  - (* goto *) destruct Z as (B & _ & En & Fk).
    destruct (proj1 (find_label_calls ge A E f lbl) _ _ _ _ H B (cont_calls_call_cont ge A E f k Fk f))
      as [Fs Fk'].
    exact (conj B (conj Fs (conj En Fk'))).
  - (* internal_function *) destruct Z as (Af & Fk). pose proof (Pa f Af) as B.
    exact (conj B (conj B (conj (Pe _ _ _ _ _ _ H) (Fk f)))).
  - (* external_function *) exact (proj2 Z).
  - (* returnstate *) destruct (Z f) as (B & En & Fk). exact (conj B (conj I (conj En Fk))).
Qed.

(** The invariant of the theorems: [state_fragment] and [state_calls]. *)
Definition state_allowed (ge : genv) (A : fundef -> Prop) (E : function -> env -> Prop) (S : state) : Prop :=
  state_fragment S /\ state_calls ge A E S.

(** [step1] at [ge] preserves [state_allowed] if the body of every
    internal function in [A] is in [stmt_fragment] and in [stmt_calls], and
    [function_entry1] establishes [E]. *)
Lemma state_allowed_step (ge : genv) A E S t S' :
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls ge A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 ge f vargs m e le m' -> E f e) ->
  step1 ge S t S' -> state_allowed ge A E S -> state_allowed ge A E S'.
Proof.
  intros Pa Pe H [Z C].
  pose proof (state_calls_step ge A E S t S' (fun f Af => proj2 (Pa f Af)) Pe H C) as C'.
  split; [|exact C'].
  apply (state_fragment_step_callee ge S t S' H Z). intros fd vargs k m Q. subst S'.
  destruct fd as [f | ef tys ty cc]; [exact (proj1 (Pa f (proj1 C'))) | exact I].
Qed.

(** The initial state of [cp] is in [state_allowed] if the body of every
    internal function in [A] is in [stmt_fragment] and the function of
    [prog_main] is in [A]. *)
Lemma state_allowed_initial cp A E S :
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f)) ->
  (forall b fd, Genv.find_symbol (Clight.globalenv cp) (prog_main cp) = Some b ->
     Genv.find_funct_ptr (Clight.globalenv cp) b = Some fd -> A fd) ->
  initial_state cp S -> state_allowed (Clight.globalenv cp) A E S.
Proof.
  intros Pa Pm [b fd m0 ge0 _ Hb Hf _]. pose proof (Pm b fd Hb Hf) as Afd.
  cbn [state_allowed state_fragment state_calls cont_fragment cont_calls].
  split; [split; [|exact (fun _ => I)] | exact (conj Afd (fun _ => I))].
  destruct fd as [f | ef tys ty cc]; [exact (Pa f Afd) | exact I].
Qed.

(** Every [Scall] satisfies [call_ok] if every function that
    [Genv.find_funct ge] finds is in [A]. *)
Lemma calls_of_funct (ge : genv) A E f :
  (forall v fd, Genv.find_funct ge v = Some fd -> A fd) ->
  (forall s, stmt_calls ge A E f s) /\ (forall sl, labeled_calls ge A E f sl).
Proof.
  intros Fa. apply statement_labeled_mutind_sizes; intros; cbn [stmt_calls labeled_calls];
    first [exact I | exact (conj H H0) | exact H | exact (fun e le m vf fd _ _ F => Fa vf fd F)].
Qed.

(** Every continuation is in [cont_calls] if every statement is in
    [stmt_calls] and every environment in [E]. *)
Lemma cont_calls_all ge A E :
  (forall f s, stmt_calls ge A E f s) -> (forall f e, E f e) -> forall k f, cont_calls ge A E f k.
Proof.
  intros C En k. induction k as [| s k IH | s1 s2 k IH | s1 s2 k IH | k IH | o g e le k IH]; intros f;
    cbn [cont_calls].
  - exact I.
  - exact (conj (C f s) (IH f)).
  - exact (conj (C f s1) (conj (C f s2) (IH f))).
  - exact (conj (C f s1) (conj (C f s2) (IH f))).
  - exact (IH f).
  - exact (conj (C g _) (conj (En g e) (IH g))).
Qed.

(** Under the hypothesis of [state_internal_step], [state_internal] is
    [state_allowed] at [fundef_internal] and the environment invariant
    [True]. *)
Lemma state_allowed_of_internal (ge : genv) S :
  (forall v fd, Genv.find_funct ge v = Some fd -> fundef_internal fd) ->
  state_internal S -> state_allowed ge fundef_internal (fun _ _ => True) S.
Proof.
  intros Fi [Z X]. split; [exact Z|].
  pose proof (fun f => proj1 (calls_of_funct ge fundef_internal (fun _ _ => True) f Fi)) as C.
  pose proof (cont_calls_all ge fundef_internal (fun _ _ => True) C (fun _ _ => I)) as K.
  destruct S as [f s k e le m | [f | ef tys ty cc] vargs k m | v k m]; cbn [state_calls].
  - exact (conj (C f _) (conj (C f s) (conj I (K k f)))).
  - exact (conj (proj1 Z) (fun g => K k g)).
  - exact (False_ind _ X).
  - exact (fun g => K k g).
Qed.

(** The step correspondence at a CompCert state, from CompCert to Lean:
    the conclusion of [step1_match_of_program]. *)
Definition step1_matched p r cp (S' : state) : Prop :=
  forall (S : LState p r) t S'', state_match p r S S' -> step1 (Clight.globalenv cp) S' t S'' ->
    t = E0 /\ exists L', Box (LStep p r (LFE1 p r) S (LEmpty p r) L') /\ state_match p r L' S''.

(** The step correspondence at a CompCert state, from Lean to CompCert:
    the conclusion of [step1_lean_of_program]. *)
Definition step1_lean_matched p r cp (S : state) : Prop :=
  forall (L : LState p r) E L', state_match p r L S -> Box (LStep p r (LFE1 p r) L E L') ->
    E = LEmpty p r /\ exists S', step1 (Clight.globalenv cp) S E0 S' /\ state_match p r L' S'.

(** S7 from CompCert to Lean with external functions: if the body of every
    internal function in [A] is in [stmt_fragment] and in [stmt_calls] at
    [Clight.globalenv cp], [function_entry1] establishes [E], and
    [step1_matched] holds at the [Callstate] of every external function in
    [A], every [Smallstep.star step1] there from a state in
    [state_allowed] related to a Lean state [S] has the empty trace, and
    Lean [Steps] at [FunctionEntry1] with the model's [allocator] go from
    [S], with [n] empty traces for some [n], to a state related to the
    CompCert one. *)
Theorem star_step1_match_of_calls p r cp A E (S : LState p r) S' t S'' :
  program_of_lean (LInput p) = OK cp ->
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 (Clight.globalenv cp) f vargs m e le m' -> E f e) ->
  (forall ef tys ty cc vargs k m, A (External ef tys ty cc) ->
     step1_matched p r cp (Callstate (External ef tys ty cc) vargs k m)) ->
  state_allowed (Clight.globalenv cp) A E S' -> state_match p r S S' ->
  Smallstep.star step1 (Clight.globalenv cp) S' t S'' ->
  t = E0 /\ exists n L', Box (LSteps p r S (empty_traces p r n) L') /\ state_match p r L' S''.
Proof.
  intros P Pa Pe Px Z M H. revert S M Z.
  induction H as [S1 | S1 t1 S2 t2 S3 t12 H1 H2 IH Q]; intros L M Z.
  - split; [reflexivity|]. exists O, L. split; [apply box; apply L.LeanCodegen_CompCert_V318_ClightSemantics_Steps_refl | exact M].
  - assert (St : t1 = E0 /\ exists L1, Box (LStep p r (LFE1 p r) L (LEmpty p r) L1) /\ state_match p r L1 S2).
    { destruct (state_fragment_step1_fragment S1 (proj1 Z)) as [F | (ef & tys & ty & cc & vargs & k & m & ->)].
      - exact (step1_match_of_program p r cp L S1 t1 S2 P M F H1).
      - exact (Px ef tys ty cc vargs k m (proj1 (proj2 Z)) L t1 S2 M H1). }
    destruct St as (-> & L1 & [B1] & M1).
    destruct (IH L1 M1 (state_allowed_step _ A E S1 E0 S2 Pa Pe H1 Z)) as (-> & n & L' & [B2] & M').
    split; [subst t12; reflexivity|]. exists (S n), L'. split; [|exact M'].
    apply box. exact (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps_cons _ _ _ _ _ _ _ B1 B2).
Qed.

(** S7 from Lean to CompCert with external functions: under the
    hypotheses of [star_step1_match_of_calls], with [step1_lean_matched]
    at the [Callstate] of every external function in [A], for every Lean
    [Steps] at [FunctionEntry1] with the model's [allocator] from a Lean
    state related to a state [S] in [state_allowed], its traces are [n]
    empty traces for some [n], and [Smallstep.star step1] at
    [Clight.globalenv cp] goes from [S], with the empty trace, to a state
    related to the Lean target, under [StrictProp.Squash] (as
    [star_step1_lean_of_program]). *)
Theorem star_step1_lean_of_calls p r cp A E (L : LState p r) S Es L' :
  program_of_lean (LInput p) = OK cp ->
  (forall f, A (Internal f) -> stmt_fragment f (fn_body f) /\ stmt_calls (Clight.globalenv cp) A E f (fn_body f)) ->
  (forall f vargs m e le m', function_entry1 (Clight.globalenv cp) f vargs m e le m' -> E f e) ->
  (forall ef tys ty cc vargs k m, A (External ef tys ty cc) ->
     step1_lean_matched p r cp (Callstate (External ef tys ty cc) vargs k m)) ->
  state_allowed (Clight.globalenv cp) A E S -> state_match p r L S ->
  Box (LSteps p r L Es L') ->
  Box (StrictProp.Squash ((exists n, Es = empty_traces p r n) /\
    exists S', Smallstep.star step1 (Clight.globalenv cp) S E0 S' /\ state_match p r L' S')).
Proof.
  intros P Pa Pe Px Z M [H]. apply box. revert S Z M.
  induction H as [L | L Ev L1 Es L' H1 H2 IH]; intros S Z M.
  - apply StrictProp.squash. split; [exists O; reflexivity|]. exists S. split; [apply Smallstep.star_refl | exact M].
  - assert (St : Ev = LEmpty p r /\ exists S1, step1 (Clight.globalenv cp) S E0 S1 /\ state_match p r L1 S1).
    { destruct (state_fragment_step1_fragment S (proj1 Z)) as [F | (ef & tys & ty & cc & vargs & k & m & ->)].
      - exact (step1_lean_of_program p r cp L S Ev L1 P M F (box _ H1)).
      - exact (Px ef tys ty cc vargs k m (proj1 (proj2 Z)) L Ev L1 M (box _ H1)). }
    destruct St as (-> & S1 & T1 & M1).
    destruct (IH S1 (state_allowed_step _ A E S E0 S1 Pa Pe T1 Z) M1) as [[[n ->] [S' [T2 M']]]].
    apply StrictProp.squash. split; [exists (Datatypes.S n); reflexivity|]. exists S'. split; [|exact M'].
    eapply Smallstep.star_step; [exact T1 | exact T2 | reflexivity].
Qed.

(** S7 from CompCert to Lean, the corollary of
    [star_step1_match_of_calls] at [fundef_internal]: under the hypothesis
    of [state_internal_step] at [Clight.globalenv cp], every [Smallstep.star
    step1] there from a state in [state_internal] related to a Lean state
    [S] has the empty trace, and Lean [Steps] at [FunctionEntry1] with the
    model's [allocator] go from [S], with [n] empty traces for some [n], to
    a state related to the CompCert one. *)
Theorem star_step1_match_of_program p r cp (S : LState p r) S' t S'' :
  program_of_lean (LInput p) = OK cp ->
  (forall v fd, Genv.find_funct (Clight.globalenv cp) v = Some fd -> fundef_internal fd) ->
  state_internal S' -> state_match p r S S' ->
  Smallstep.star step1 (Clight.globalenv cp) S' t S'' ->
  t = E0 /\ exists n L', Box (LSteps p r S (empty_traces p r n) L') /\ state_match p r L' S''.
Proof.
  intros P Fi Z M H.
  apply (star_step1_match_of_calls p r cp fundef_internal (fun _ _ => True) S S' t S'' P).
  - intros f Ff. exact (conj Ff (proj1 (calls_of_funct _ fundef_internal (fun _ _ => True) f Fi) _)).
  - intros; exact I.
  - intros ef tys ty cc vargs k m [].
  - exact (state_allowed_of_internal _ S' Fi Z).
  - exact M.
  - exact H.
Qed.

(** The hypothesis of [star_step1_match_of_program] at
    [return_zero_program]. *)
Example return_zero_program_internal v fd :
  Genv.find_funct (Clight.globalenv return_zero_program) v = Some fd -> fundef_internal fd.
Proof.
  intros F. apply Genv.find_funct_inversion in F. destruct F as [id [E | []]].
  injection E as <- <-. exact (return_zero_program_fragment 1%positive main_return_zero (or_introl eq_refl)).
Qed.

(** S7 from Lean to CompCert, the corollary of [star_step1_lean_of_calls]
    at [fundef_internal]: under the hypothesis of [state_internal_step] at
    [Clight.globalenv cp], for every Lean [Steps]
    at [FunctionEntry1] with the model's [allocator] from a Lean state
    related to a state [S] in [state_internal], its traces are [n] empty
    traces for some [n], and [Smallstep.star step1] at [Clight.globalenv cp]
    goes from [S], with the empty trace, to a state related to the Lean
    target.  The conclusion is under [StrictProp.Squash]: the imported
    [Steps] is an [SProp], which eliminates only into [SProp]
    ([SPropProp.v], item 5), so the CompCert run holds inside [SProp], where
    the imported [Refines] is stated, and not as a [Prop]. *)
Theorem star_step1_lean_of_program p r cp (L : LState p r) S Es L' :
  program_of_lean (LInput p) = OK cp ->
  (forall v fd, Genv.find_funct (Clight.globalenv cp) v = Some fd -> fundef_internal fd) ->
  state_internal S -> state_match p r L S ->
  Box (LSteps p r L Es L') ->
  Box (StrictProp.Squash ((exists n, Es = empty_traces p r n) /\
    exists S', Smallstep.star step1 (Clight.globalenv cp) S E0 S' /\ state_match p r L' S')).
Proof.
  intros P Fi Z M H.
  apply (star_step1_lean_of_calls p r cp fundef_internal (fun _ _ => True) L S Es L' P).
  - intros f Ff. exact (conj Ff (proj1 (calls_of_funct _ fundef_internal (fun _ _ => True) f Fi) _)).
  - intros; exact I.
  - intros ef tys ty cc vargs k m [].
  - exact (state_allowed_of_internal _ S Fi Z).
  - exact M.
  - exact H.
Qed.

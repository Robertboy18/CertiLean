(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** The memory reads and writes of a Clight location, derived from the state
    relation [mem_match] (README.md, lemmas S3, S5 and S6).

    [mem_match s m] (Memory.v) is the representation relation between the
    Lean memory [s] and CompCert's [m]: the same next block and, at every
    block and offset, the same cell and the same current and maximal
    permissions.  This file derives from it the reads and writes that Clight's
    expressions and assignments make:

    - [loadPointer_match], [storePointer_match]: Lean's [State.loadPointer]
      and [State.storePointer] are CompCert's [Mem.loadv] and [Mem.storev]
      at a pointer, for every chunk, offset and value; the stored states are
      related again.
    - [accessMode_match]: Lean's [accessMode] is CompCert's [access_mode] on
      every type.
    - [extractBitfield_match], [insertBitfield_match]: Lean's bitfield
      extraction and insertion are CompCert's [bitfield_extract] and
      [Int.bitfield_insert] on the fields that pass the range checks.
    - [deref_agree_of_mem_match]: on related states, Lean's
      [dereferenceLocation] is CompCert's [deref_loc] (computed as
      [deref_value]) at every type, block, offset and bitfield.  So the
      hypothesis [deref_agree] of EvalExpr.v holds of related states.
    - [eval_expr_lean_mem_match], [eval_lvalue_lean_mem_match],
      [eval_expr_mem_match], [eval_lvalue_mem_match]: the four theorems of
      EvalExpr.v on expressions that read memory, with [mem_match s m] as the
      only memory hypothesis; the hypotheses left at the nodes are those on
      operators ([operator_agree_lean_at], [operator_agree_at]).
    - [binary_add_pointer_match]: pointer [Oadd] ([sem_add_ptr_int],
      [sem_add_ptr_long], both operand orders) is CompCert's [sem_add] at
      every value when the element type has the same size on both sides;
      [sizes_agree p ce]: the model's [sizeOf] and [alignOf] are CompCert's at
      [ce], every type ([sizes_agree_of_program] in Layout.v); under it
      [binary_eq_add_pointer], [binary_agree_add_pointer] at every element type,
      [sizeof_agree_of_sizes], [alignof_agree_of_sizes] at every type.
    - [pointerCompare_match], [compare_pointer_match],
      [binary_compare_pointer_match]: the six comparisons at the pointer
      cases of [classify_cmp] are CompCert's [sem_cmp] ([cmp_ptr], that is
      [Val.cmplu_bool] at [Mem.valid_pointer]) on related states, at every
      pair of values, with no case excluded; [binary_eq_compare_pointer]
      is the node equation.
    - [eval_expr_s5_fragment_iff], [eval_lvalue_s5_fragment_iff]: both
      directions with no hypothesis on the operators, on [s5_fragment]
      ([s3_fragment] with variables, dereferences, field accesses,
      addresses, pointer [Oadd], pointer comparisons, [Esizeof] and
      [Ealignof]), under [sizes_agree] at the global environment.
    - [assign_match], [assign_agree_of_mem_match]: on related states, Lean's
      [assignLocation] and CompCert's [assign_loc] (computed as
      [assign_value]) both fail or both give related states, at every type
      whose access mode is not [By_copy], every block, offset, bitfield and
      value.  [assign_agree] is this relation at one type, the hypothesis
      of the assignment and parameter-binding steps (Statement.v,
      Call.v); [assign_agree_of_not_copy] proves it outside the by-copy
      case, and [assign_agree_of_composites] (Layout.v) at every type.
    - [dropPermission_match], [storeZeros_match], [storeInitData_match],
      [storeInitDataList_match], [allocateGlobal_match],
      [allocateGlobals_match]: the steps of CompCert's [Genv.init_mem]
      ([Mem.drop_perm], [store_zeros], [Genv.store_init_data],
      [Genv.store_init_data_list], [Genv.alloc_global],
      [Genv.alloc_globals]) and the Lean ones of [Global.initialMemory]: on
      related states (and symbol tables that agree, [env_symbols_match]),
      both fail or both give related states.
    - [globalenv_symbols_match]: for every input [u] with
      [program_of_lean u = OK p], the symbol table of [Global.ofProgram u]
      is the one of [Genv.globalenv p].
    - [initialMemory_match]: for every such [u] and [p],
      [Global.initialMemory u] and [Genv.init_mem p] both fail or both give
      related states.
    - [malloc_match], [malloc_sem_match]: Lean's [State.malloc] (the block
      of offsets -8 to [size], the size word at -8) and CompCert's
      [extcall_malloc_sem] preserve [mem_match] at every size, in both
      directions, and return the same pointer.
    - [mallocFree_match], [free_sem_match]: Lean's [State.mallocFree] (the
      size word read at -8, then offsets -8 to that size freed) and
      CompCert's [extcall_free_sem] at [Vptr b 0] preserve [mem_match] at
      every block, in both directions.
    - [symbols_match_of_program]: the hypothesis [symbols_match] of
      EvalExpr.v holds at [Clight.globalenv cp] for every checked program
      whose input translates to [cp].
    - Instances: [*p + 1] is in [s5_fragment] and its operator hypotheses
      hold on the empty memories; [deref_agree] holds on them; the empty
      environments agree ([env_symbols_match_empty], [env_match_empty]). *)
From Stdlib Require Import ZArith NArith Lia List.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memdata Memory Ctypes Cop Clight
  Globalenvs Errors.
From compcert Require Events.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Program Bridge.Value Bridge.Cop Bridge.Memory Bridge.Scalar
  Bridge.EvalExpr.
Require Bridge.Offsets.

Module L := Bridge.ImportStep.

Local Abbreviation LState := L.LeanCodegen_CompCert_V318_Concrete_Memory_State.
Local Abbreviation LProgram := L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram.
Local Abbreviation LRuntime := L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface.
Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LMemory p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Model_Memory (CM p r)).

(** * Pointer loads and stores *)

(** The offset of a pointer, as a Lean [Nat]: [Ptrofs.unsigned]. *)
Lemma ofs_toNat (o : ptrofs) :
  Z.of_N (Lean.N_of_Nat (L.UInt64_toNat (ofs_to_lean o))) = Ptrofs.unsigned o.
Proof.
  rewrite uint64_toNat_match. unfold ofs_to_lean. rewrite uint64_of_to.
  unfold Ptrofs.to_int64. apply Int64.unsigned_repr.
  pose proof (Ptrofs.unsigned_range_2 o) as R.
  change Ptrofs.max_unsigned with Int64.max_unsigned in R. exact R.
Qed.

(** The bound check of [State.loadPointer] and [State.storePointer] is the
    one of [Mem.loadv] and [Mem.storev]. *)
Lemma pointer_bound_match (c : L.LeanCodegen_CompCert_V318_Clight_MemoryChunk) (o : ptrofs) :
  bool_of_lean (L.Decidable_decide _ (L.Nat_decLe
    (L.HAdd_hAdd_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHAdd_inst1 Lean.Nat L.instAddNat)
       (L.UInt64_toNat (ofs_to_lean o)) (L.LeanCodegen_CompCert_V318_Concrete_Memory_chunkSize c))
    (bitvec_modulus uint64_width))) =
  proj_sumbool (zle (Ptrofs.unsigned o + size_chunk (chunk_of_lean c)) Ptrofs.modulus).
Proof.
  rewrite decide_nat_le, N_of_Nat_hadd, N_of_Nat_bitvec_modulus, zle_leb.
  change (Lean.N_of_Nat uint64_width) with 64%N.
  change Ptrofs.modulus with (Z.of_N (2 ^ 64)).
  rewrite <- ofs_toNat, chunk_size_match, <- N2Z.inj_add.
  destruct (N.leb _ _) eqn:E; symmetry.
  - apply Z.leb_le. apply N.leb_le in E. lia.
  - apply Z.leb_gt. apply N.leb_gt in E. lia.
Qed.

(** [State.loadPointer] is [Mem.loadv] at a pointer. *)
Theorem loadPointer_match s m c b o : mem_match s m ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_loadPointer s c (positive_to_lean b) (ofs_to_lean o)) =
  Mem.loadv (chunk_of_lean c) m (Vptr b o).
Proof.
  intros M. unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_loadPointer.
  rewrite ite_decide.
  change (L.HPow_hPow_inst7 Lean.Nat Lean.Nat Lean.Nat _ _ _) with (bitvec_modulus uint64_width).
  rewrite pointer_bound_match. cbn [Mem.loadv].
  destruct (zle _ _); cbn [proj_sumbool].
  - rewrite (load_match_all s m c (positive_to_lean b) _ M), positive_of_to.
    f_equal. cbn [Z_of_lean]. exact (ofs_toNat o).
  - reflexivity.
Qed.

(** [State.storePointer] is [Mem.storev] at a pointer: both fail, or both
    succeed with related states. *)
Theorem storePointer_match s m c b o v : mem_match s m ->
  option_match mem_match
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_storePointer s c (positive_to_lean b) (ofs_to_lean o) v)
    (Mem.storev (chunk_of_lean c) m (Vptr b o) (val_of_lean v)).
Proof.
  intros M. unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_storePointer.
  rewrite ite_decide.
  change (L.HPow_hPow_inst7 Lean.Nat Lean.Nat Lean.Nat _ _ _) with (bitvec_modulus uint64_width).
  rewrite pointer_bound_match. cbn [Mem.storev].
  destruct (zle _ _); cbn [proj_sumbool].
  - pose proof (store_mem_match s m c (positive_to_lean b)
      (L.Int_ofNat (L.UInt64_toNat (ofs_to_lean o))) v M) as S.
    rewrite positive_of_to in S. cbn [Z_of_lean] in S. rewrite ofs_toNat in S. exact S.
  - exact I.
Qed.

(** * Access modes *)

(** An access mode of the Lean model, as CompCert's [mode]. *)
Definition mode_of_lean (a : L.LeanCodegen_CompCert_V318_Concrete_AccessMode) : mode :=
  match a with
  | L.LeanCodegen_CompCert_V318_Concrete_AccessMode_byValue c => By_value (chunk_of_lean c)
  | L.LeanCodegen_CompCert_V318_Concrete_AccessMode_byReference => By_reference
  | L.LeanCodegen_CompCert_V318_Concrete_AccessMode_byCopy => By_copy
  | L.LeanCodegen_CompCert_V318_Concrete_AccessMode_byNothing => By_nothing
  end.

(** Lean's [accessMode] is CompCert's [access_mode] on every type. *)
Theorem accessMode_match ty :
  mode_of_lean (L.LeanCodegen_CompCert_V318_Concrete_accessMode (type_to_lean ty)) = access_mode ty.
Proof.
  destruct ty as [| sz sg a | sg a | sz a | t a | t n a | args res cc | id a | id a];
    try destruct sz; try destruct sg; reflexivity.
Qed.

(** * Reads *)

(** At a full location, [dereferenceLocation] is [deref_value]. *)
Lemma deref_full_match s m ty b o : mem_match s m ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_dereferenceLocation (type_to_lean ty) s
       (positive_to_lean b) (ofs_to_lean o) L.LeanCodegen_CompCert_V318_Concrete_Bitfield_full) =
  deref_value ty m b o Full.
Proof.
  intros M. cbn [deref_value]. rewrite <- accessMode_match.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_dereferenceLocation.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_accessMode (type_to_lean ty)) as [c| | |];
    cbn [mode_of_lean].
  - exact (loadPointer_match s m c b o M).
  - exact (f_equal Some (val_of_to (Vptr b o))).
  - exact (f_equal Some (val_of_to (Vptr b o))).
  - reflexivity.
Qed.

(** [bitSizeOfIntSize] is [bitsize_intsize]. *)
Lemma bitSizeOfIntSize_match sz :
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_bitSizeOfIntSize (intsize_to_lean sz)) = bitsize_intsize sz.
Proof. destruct sz; reflexivity. Qed.

(** [bitfieldCarrierWidth] is [bitsize_carrier]. *)
Lemma bitfieldCarrierWidth_match sz :
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_bitfieldCarrierWidth (intsize_to_lean sz)) =
  bitsize_carrier sz.
Proof. destruct sz; reflexivity. Qed.

(** [bitfieldCarrierChunk] is [chunk_for_carrier]. *)
Lemma bitfieldCarrierChunk_match sz :
  chunk_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_bitfieldCarrierChunk (intsize_to_lean sz)) =
  chunk_for_carrier sz.
Proof. destruct sz; reflexivity. Qed.

(** [bitfieldRangeValid] is the boolean conjunction of [0 <= pos], [0 < width],
    [width <= bitsize_intsize sz] and [pos + width <= bitsize_carrier sz]. *)
Lemma bitfieldRangeValid_match sz pos width :
  bool_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_bitfieldRangeValid (intsize_to_lean sz)
    (Z_to_lean pos) (Z_to_lean width)) =
  (Z.leb 0 pos && Z.ltb 0 width && Z.leb width (bitsize_intsize sz) && Z.leb (pos + width) (bitsize_carrier sz))%bool.
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_bitfieldRangeValid.
  rewrite !decide_and, !decide_le, !decide_lt, Z_of_lean_add, !Z_of_to, bitSizeOfIntSize_match,
    bitfieldCarrierWidth_match.
  change (Z_of_lean (L.OfNat_ofNat_inst1 L.Int Lean.Nat_zero (L.instOfNat Lean.Nat_zero))) with 0%Z.
  rewrite !andb_assoc. reflexivity.
Qed.

(** [bitfieldValueSignedness] is [Signed] below the full width and [sg] at it, the
    signedness that [deref_loc] and [assign_loc] require of the field type. *)
Lemma bitfieldValueSignedness_match sz sg width :
  signedness_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_bitfieldValueSignedness (intsize_to_lean sz)
    (signedness_to_lean sg) (Z_to_lean width)) =
  if zlt width (bitsize_intsize sz) then Signed else sg.
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_bitfieldValueSignedness.
  rewrite ite_decide, decide_lt, Z_of_to, bitSizeOfIntSize_match, <- zlt_ltb.
  destruct (zlt _ _); cbn [proj_sumbool]; [reflexivity | apply signedness_of_to].
Qed.

(** The Lean decision of equality of integer sizes is [intsize_eq] of the images. *)
Lemma decide_intsize_eq (a b : L.LeanCodegen_CompCert_V318_Clight_IntSize) :
  bool_of_lean (L.Decidable_decide _ (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqIntSize a b)) =
  proj_sumbool (intsize_eq (intsize_of_lean a) (intsize_of_lean b)).
Proof. destruct a, b; reflexivity. Qed.

(** The Lean decision of equality of signednesses is [signedness_eq] of the images. *)
Lemma decide_signedness_eq (a b : L.LeanCodegen_CompCert_V318_Clight_Signedness) :
  bool_of_lean (L.Decidable_decide _ (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqSignedness a b)) =
  proj_sumbool (signedness_eq (signedness_of_lean a) (signedness_of_lean b)).
Proof. destruct a, b; reflexivity. Qed.

(** [Zsign_ext n A], for [0 < n], is the representative of [A] modulo [2 ^ n]
    in [[-2 ^ (n - 1), 2 ^ (n - 1))]. *)
Lemma Zsign_ext_cases (n A : Z) : (0 < n)%Z ->
  Zbits.Zsign_ext n A =
  if (2 * (A mod 2 ^ n) <? 2 ^ n)%Z then (A mod 2 ^ n)%Z else (A mod 2 ^ n - 2 ^ n)%Z.
Proof.
  intros hn.
  pose proof (Zbits.Zsign_ext_range n A hn) as R.
  pose proof (Zbits.eqmod_Zsign_ext n A ltac:(lia)) as E.
  assert (H2 : two_p n = 2 * two_p (n - 1)) by (rewrite <- two_p_S by lia; f_equal; lia).
  rewrite two_p_equiv in R, E. rewrite !two_p_equiv in H2.
  assert (hp : (0 < 2 ^ (n - 1))%Z) by (apply Z.pow_pos_nonneg; lia).
  set (M := (2 ^ n)%Z) in *. set (h := (2 ^ (n - 1))%Z) in *.
  assert (Mp : (M > 0)%Z) by lia.
  pose proof (Z.mod_pos_bound A M ltac:(lia)) as B.
  assert (Er : Zbits.eqmod M (Zbits.Zsign_ext n A) (A mod M))
    by (eapply Zbits.eqmod_trans; [exact E | apply Zbits.eqmod_mod; exact Mp]).
  destruct (Z.ltb_spec (2 * (A mod M)) M) as [lt|ge].
  - assert (S : (Zbits.Zsign_ext n A + h = A mod M + h)%Z).
    { apply (Zbits.eqmod_small_eq M); [| lia | lia].
      apply Zbits.eqmod_add; [exact Er | apply Zbits.eqmod_refl]. }
    lia.
  - assert (S : (Zbits.Zsign_ext n A + h = A mod M - M + h)%Z).
    { apply (Zbits.eqmod_small_eq M); [| lia | lia].
      apply Zbits.eqmod_add; [| apply Zbits.eqmod_refl].
      eapply Zbits.eqmod_trans; [exact Er |]. exists 1%Z. lia. }
    lia.
Qed.

(** [UInt32.ofBitVec x] is [Int.repr] of the value of [x]. *)
Lemma uint32_of_ofBitVec (x : L.BitVec uint32_width) :
  uint32_of_lean (L.UInt32_ofBitVec x) = Int.repr (Z.of_N (bvn x)).
Proof. reflexivity. Qed.

(** [Int.toNat] of the image of a nonnegative [z] is [z]. *)
Lemma toNat_Z_to_lean (z : Z) : (0 <= z)%Z -> Z.of_N (Lean.N_of_Nat (L.Int_toNat (Z_to_lean z))) = z.
Proof. intros h. rewrite Z_of_lean_toNat, Z_of_to. lia. Qed.

(** [BitVec.truncate] to a width [k] at most [w] is the reduction modulo
    [2 ^ k]. *)
Lemma bvn_truncate (w k : Lean.Nat) (x : L.BitVec w) : (Lean.N_of_Nat k <= Lean.N_of_Nat w)%N ->
  bvn (L.BitVec_setWidth w k x) = (bvn x mod 2 ^ Lean.N_of_Nat k)%N.
Proof.
  intros h. rewrite setWidth_val.
  destruct (N.leb_spec (Lean.N_of_Nat w) (Lean.N_of_Nat k)) as [le|lt]; [|reflexivity].
  symmetry. apply N.mod_small. replace (Lean.N_of_Nat k) with (Lean.N_of_Nat w) by lia. apply bvn_lt.
Qed.

(** [FixedWidth.zeroExtend k] on [BitVec w], for [k <= w]. *)
Lemma bvn_zeroExtend (w k : Lean.Nat) (x : L.BitVec w) : (Lean.N_of_Nat k <= Lean.N_of_Nat w)%N ->
  bvn (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_zeroExtend w k x) = (bvn x mod 2 ^ Lean.N_of_Nat k)%N.
Proof.
  intros h. unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_zeroExtend, L.BitVec_zeroExtend,
    L.BitVec_truncate.
  rewrite setWidth_ge_val by exact h. exact (bvn_truncate w k x h).
Qed.

(** [FixedWidth.signExtend k] on [BitVec w], for [0 < k <= w]. *)
Lemma bvn_signExtend (w k : Lean.Nat) (x : L.BitVec w) :
  (0 < Lean.N_of_Nat k)%N -> (Lean.N_of_Nat k <= Lean.N_of_Nat w)%N ->
  Z.of_N (bvn (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signExtend w k x)) =
  (Zbits.Zsign_ext (Z.of_N (Lean.N_of_Nat k)) (Z.of_N (bvn x)) mod 2 ^ Z.of_N (Lean.N_of_Nat w))%Z.
Proof.
  intros h0 h. unfold L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_signExtend, L.BitVec_signExtend,
    L.BitVec_truncate.
  rewrite ofInt_val, toInt_val, (bvn_truncate w k x h), Zsign_ext_cases by lia.
  rewrite N_ltb_Z, N2Z.inj_mul, N2Z.inj_mod, !N2Z.inj_pow. reflexivity.
Qed.

(** [extractBitfield] is CompCert's [bitfield_extract] on a valid range. *)
Theorem extractBitfield_match sz sg pos width c :
  (0 <= pos)%Z -> (0 < width)%Z -> (width <= bitsize_intsize sz)%Z -> (pos + width <= bitsize_carrier sz)%Z ->
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_extractBitfield (intsize_to_lean sz)
    (signedness_to_lean sg) (Z_to_lean pos) (Z_to_lean width) c) =
  bitfield_extract sz sg pos width (uint32_of_lean c).
Proof.
  intros h1 h2 h3 h4.
  assert (C : (bitsize_carrier sz <= 32)%Z) by (destruct sz; cbn; lia).
  assert (W : (width <= 32)%Z) by lia.
  pose proof (toNat_Z_to_lean pos h1) as P. pose proof (toNat_Z_to_lean width ltac:(lia)) as K.
  pose proof (Int.unsigned_range (uint32_of_lean c)) as R. change Int.modulus with (2 ^ 32)%Z in R.
  assert (S : (0 <= Int.unsigned (uint32_of_lean c) / 2 ^ pos < 2 ^ 32)%Z).
  { split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]|].
    eapply Z.le_lt_trans; [apply Z.div_le_upper_bound; [apply Z.pow_pos_nonneg; lia|] | exact (proj2 R)].
    pose proof (Z.pow_pos_nonneg 2 pos ltac:(lia) h1). nia. }
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_extractBitfield, bitfield_extract.
  replace (first_bit sz pos width) with pos by reflexivity.
  cbv zeta. rewrite ite_decide, decide_or, decide_intsize_eq, decide_signedness_eq, intsize_of_to,
    signedness_of_to.
  change (intsize_of_lean L.LeanCodegen_CompCert_V318_Clight_IntSize_ibool) with IBool.
  change (signedness_of_lean L.LeanCodegen_CompCert_V318_Clight_Signedness_unsigned) with Unsigned.
  unfold Int.unsigned_bitfield_extract, Int.signed_bitfield_extract, Int.zero_ext, Int.sign_ext, Int.shru.
  rewrite (Int.unsigned_repr pos) by (change Int.max_unsigned with 4294967295%Z; lia).
  rewrite Z.shiftr_div_pow2 by exact h1.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia).
  destruct (intsize_eq sz IBool || signedness_eq sg Unsigned)%bool; rewrite uint32_of_ofBitVec.
  - rewrite bvn_zeroExtend by (numerals; apply N2Z.inj_le; rewrite K; lia).
    rewrite N2Z.inj_mod, bvn_unsignedShiftRight, N2Z.inj_div, !N2Z.inj_pow, P, K, <- uint32_unsigned.
    rewrite Zbits.Zzero_ext_mod by lia. rewrite two_p_equiv. reflexivity.
  - rewrite bvn_signExtend by (numerals; first [apply N2Z.inj_lt | apply N2Z.inj_le]; rewrite K; lia).
    rewrite K, bvn_unsignedShiftRight, N2Z.inj_div, N2Z.inj_pow, P, <- uint32_unsigned. numerals.
    apply repr_mod_modulus.
Qed.

(** The bridge reduction tactics of the location functions: [MatcherRed]
    (Memory.v) on [dereferenceLocation] or [assignLocation] and the
    nested recursor of [CType] (its name has no number). *)
Module LocationRed.
Import Ltac2.Ltac2.

(** [MatcherRed.run false] on [dereferenceLocation] and [CType_rec0]. *)
Ltac2 dereference () : unit :=
  MatcherRed.run false [reference:(L.LeanCodegen_CompCert_V318_Concrete_Memory_dereferenceLocation);
    reference:(L.LeanCodegen_CompCert_V318_Clight_CType_rec0)].

(** [MatcherRed.run false] on [assignLocation] and [CType_rec0]. *)
Ltac2 assign () : unit :=
  MatcherRed.run false [reference:(L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation);
    reference:(L.LeanCodegen_CompCert_V318_Clight_CType_rec0)].
End LocationRed.

(** Unfold [dereferenceLocation], [CType_rec0] and the helpers of the
    goal and of their bodies ([LocationRed.dereference]). *)
Ltac location_red := ltac2:(LocationRed.dereference ()).

(** At a bitfield location, [dereferenceLocation] is [deref_value]. *)
Lemma deref_bits_match s m ty b o sz sg pos width : mem_match s m ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_dereferenceLocation (type_to_lean ty) s
       (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean (Bits sz sg pos width))) =
  deref_value ty m b o (Bits sz sg pos width).
Proof.
  intros M. cbn [deref_value bitfield_to_lean].
  destruct ty as [| sz1 sg1 a | | | | | | |]; cbn [type_to_lean]; location_red; try reflexivity.
  rewrite ite_decide, decide_bool_true, !bool_of_lean_and, bitfieldRangeValid_match, decide_intsize_eq,
    decide_signedness_eq, bitfieldValueSignedness_match, !intsize_of_to, !signedness_of_to.
  rewrite <- bitfieldCarrierChunk_match, <- (loadPointer_match s m _ b o M), <- !zle_leb, <- zlt_ltb.
  destruct (intsize_eq sz1 sz), (signedness_eq _ _), (zle 0 pos), (zlt 0 width), (zle width _),
    (zle (pos + width) _); cbn [proj_sumbool andb]; try reflexivity.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_loadPointer _ _ _ _) as [|[| c | | | | ]];
    try reflexivity.
  exact (f_equal (fun i => Some (Vint i)) (extractBitfield_match sz sg pos width c ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(assumption))).
Qed.

(** On related states, [dereferenceLocation] is CompCert's [deref_loc]
    (computed as [deref_value]) at every type and location: the hypothesis
    [deref_agree] of EvalExpr.v holds. *)
Theorem deref_agree_of_mem_match p r (s : LMemory p r) m ty : mem_match s m -> deref_agree p r s m ty.
Proof.
  intros M b o [|sz sg pos width].
  - exact (deref_full_match s m ty b o M).
  - exact (deref_bits_match s m ty b o sz sg pos width M).
Qed.

(** * Pointer arithmetic, [Esizeof] and [Ealignof]

    The pointer cases of [Oadd] and the values of [Esizeof] and
    [Ealignof] at every type, structures, unions and arrays included, at
    every composite environment where the model's sizes and alignments
    are CompCert's ([sizes_agree]). *)

(** Lean's [Offset.ofInt] is [Ptrofs.repr]. *)
Lemma ofs_ofInt_match (i : L.Int) :
  Ptrofs.of_int64 (uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Offset_ofInt i)) =
  Ptrofs.repr (Z_of_lean i).
Proof.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Offset_ofInt.
  rewrite uint64_ofNat_match, Z_of_lean_toNat.
  rewrite Z_of_lean_emod_pos by (rewrite Bridge.Offsets.Z_of_lean_int_pow; vm_compute; reflexivity).
  rewrite Bridge.Offsets.Z_of_lean_int_pow.
  match goal with |- context [Z.of_N (Lean.N_of_Nat ?a ^ Lean.N_of_Nat ?b)] =>
    replace (Z.of_N (Lean.N_of_Nat a ^ Lean.N_of_Nat b)) with Int64.modulus by (vm_compute; reflexivity) end.
  rewrite Z.max_r by (apply Z.mod_pos_bound; reflexivity).
  unfold Ptrofs.of_int64. apply Ptrofs.eqm_samerepr. unfold Ptrofs.eqm.
  rewrite Ptrofs.modulus_eq64 by reflexivity.
  eapply Zbits.eqmod_trans; [apply Zbits.eqmod_sym, Int64.eqm_unsigned_repr|].
  apply Zbits.eqmod_sym, (Zbits.eqmod_mod Int64.modulus Int64.modulus_pos).
Qed.

(** [Word64.repr] is [Int64.repr]. *)
Lemma uint64_of_repr (i : L.Int) :
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word64_repr i) = Int64.repr (Z_of_lean i).
Proof. exact (uint64_of_ofInt i). Qed.

(** The element type of a pointer [Oadd], the type [sizeof] scales the
    integer operand by: [Some ty] at the four pointer cases of
    [classify_add], [None] at [add_default]. *)
Definition add_element (t1 t2 : type) : option type :=
  match classify_add t1 t2 with
  | add_case_pi ty _ | add_case_pl ty | add_case_ip _ ty | add_case_lp ty => Some ty
  | add_default => None
  end.

(** The target is x86_64: [Archi.ptr64 = true].  The pointer cases of
    [sem_add] (the scaling of [ptrofs_of_int], the [Vlong] case) and
    [Vptrofs] depend on it. *)
Lemma ptr64_x86_64 : Archi.ptr64 = true.
Proof. reflexivity. Qed.

(** The model's [scaledOffset] at its own [sizeOf] is [Int64.mul] of
    [Int64.repr] of CompCert's [sizeof], when the two sizes agree. *)
Lemma scaledOffset_match c (ce : composite_env) ty n :
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_sizeOf c (type_to_lean ty)) = sizeof ce ty ->
  uint64_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Scalar_scaledOffset
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_Context_sizeOf _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (type_to_lean ty)) n) =
  Int64.mul (Int64.repr (sizeof ce ty)) (uint64_of_lean n).
Proof.
  intros Z. change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_Context_sizeOf _
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (type_to_lean ty))
    with (L.LeanCodegen_CompCert_V318_Concrete_sizeOf c (type_to_lean ty)).
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_scaledOffset.
  rewrite word64_mul_match, uint64_of_repr, Z. reflexivity.
Qed.

(** On x86_64, [Ptrofs.of_int64] of [o + z * y] is [Ptrofs.of_int64 o + z * x]
    for [x] and [y] with the same unsigned value. *)
Lemma ptrofs_add_scaled (o : int64) (z : Z) (x : ptrofs) (y : int64) :
  Ptrofs.agree64 x y ->
  Ptrofs.of_int64 (Int64.add o (Int64.mul (Int64.repr z) y)) =
  Ptrofs.add (Ptrofs.of_int64 o) (Ptrofs.mul (Ptrofs.repr z) x).
Proof.
  intros X. apply Ptrofs.agree64_of_int_eq.
  apply (Ptrofs.agree64_add ptr64_x86_64); [apply (Ptrofs.agree64_of_int ptr64_x86_64)|].
  apply (Ptrofs.agree64_mul ptr64_x86_64); [apply (Ptrofs.agree64_repr ptr64_x86_64)|exact X].
Qed.

(** [ptrofs_of_int] and [cast_int_long] have the same unsigned value on x86_64. *)
Lemma ptrofs_of_int_agree si n : Ptrofs.agree64 (ptrofs_of_int si n) (cast_int_long si n).
Proof. destruct si; apply (Ptrofs.agree64_repr ptr64_x86_64). Qed.

(** Pointer [Oadd] (the [sem_add_ptr_int] and [sem_add_ptr_long] cases
    of [sem_add], in both operand orders): Lean's [Scalar.binary] read back
    through [option_of_lean val_of_lean] is CompCert's
    [sem_binary_operation ce Oadd] at every value, memory and state, when
    the element type has the same size on both sides.  The result is
    [Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (sizeof ce ty)) n))],
    and [Vlong] of the same sum at a [Vlong] operand; the 32-bit
    [Vint + Vint] case is [None] on both sides ([Archi.ptr64 = true]). *)
Theorem binary_add_pointer_match c ce s m (v1 v2 : L.LeanCodegen_CompCert_V318_Concrete_Value) t1 t2 ty :
  add_element t1 t2 = Some ty ->
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_sizeOf c (type_to_lean ty)) = sizeof ce ty ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean Oadd)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binary_operation ce Oadd (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  intros A Z. cbn [sem_binary_operation binary_operation_to_lean].
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary; scalar_red.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_add, sem_add.
  rewrite classifyAdd_eq. unfold add_element in A.
  destruct (classify_add t1 t2) as [ty' si|ty'|si ty'|ty'|]; try discriminate A; injection A as <-;
    cbn [add_case_to_lean]; scalar_red;
    unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_addPointerInt, sem_add_ptr_int,
      L.LeanCodegen_CompCert_V318_Concrete_Scalar_addPointerLong, sem_add_ptr_long;
    destruct v1, v2; cbn [val_of_lean]; scalar_red; cbn [option_of_lean val_of_lean];
    rewrite ?ptr64_x86_64; try reflexivity.
  all: unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_offsetOfWord32;
    rewrite word64_add_match, (scaledOffset_match _ _ _ _ Z), ?word32_toLong_match;
    rewrite ?(ptrofs_add_scaled _ _ _ _ (ptrofs_of_int_agree _ _)),
      ?(ptrofs_add_scaled _ _ _ _ (Ptrofs.agree64_of_int ptr64_x86_64 _)); try reflexivity.
Qed.

(** The model's [sizeValue] and [alignValue], [integer64Value], is
    [Vptrofs] of [Ptrofs.repr] on x86_64. *)
Lemma integer64Value_ofs (i : L.Int) :
  L.LeanCodegen_CompCert_V318_Concrete_integer64Value i = val_to_lean (Vptrofs (Ptrofs.repr (Z_of_lean i))).
Proof.
  unfold Vptrofs. rewrite ptr64_x86_64. unfold L.LeanCodegen_CompCert_V318_Concrete_integer64Value.
  cbn [val_to_lean]. rewrite <- ofs_ofInt_match, Ptrofs.to_int64_of_int64 by reflexivity.
  rewrite uint64_to_of.
  reflexivity.
Qed.

(** The model's [sizeOf] and [alignOf] at the composite table of the
    checked program [p] are CompCert's [sizeof] and [alignof] at [ce], at
    every type.  Layout.v proves it at every composite environment that
    agrees with the table ([sizes_agree_of_composites]), so at
    [Clight.globalenv cp] for every checked program whose input translates
    to [cp] ([sizes_agree_of_program]). *)
Definition sizes_agree p (ce : composite_env) : Prop :=
  forall t,
    Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_sizeOf
      (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) (type_to_lean t)) = sizeof ce t /\
    Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_alignOf
      (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p) (type_to_lean t)) = alignof ce t.

(** The hypothesis [sizeof_agree] of EvalExpr.v (the value of [Esizeof])
    holds at every type under [sizes_agree]. *)
Lemma sizeof_agree_of_sizes p r ce t : sizes_agree p ce -> sizeof_agree p r ce t.
Proof. intros S. unfold sizeof_agree. rewrite <- (proj1 (S t)), <- integer64Value_ofs. reflexivity. Qed.

(** The hypothesis [alignof_agree] of EvalExpr.v (the value of
    [Ealignof]), the same. *)
Lemma alignof_agree_of_sizes p r ce t : sizes_agree p ce -> alignof_agree p r ce t.
Proof. intros S. unfold alignof_agree. rewrite <- (proj2 (S t)), <- integer64Value_ofs. reflexivity. Qed.

(** The node equation of a pointer [Oadd] ([add_element] defined), at
    every element type under [sizes_agree]. *)
Lemma binary_eq_add_pointer p r ce (s : LMemory p r) m t1 t2 :
  sizes_agree p ce -> add_element t1 t2 <> None -> binary_eq p r ce s m Oadd t1 t2.
Proof.
  intros S. destruct (add_element t1 t2) as [ty|] eqn:A; [intros _ v1 v2 | intros N; contradiction N; reflexivity].
  pose proof (binary_add_pointer_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
    ce s m (val_to_lean v1) (val_to_lean v2) t1 t2 ty A (proj1 (S ty))) as N.
  rewrite !val_of_to in N. exact N.
Qed.

(** The same, from CompCert to Lean. *)
Lemma binary_agree_add_pointer p r ce (s : LMemory p r) m t1 t2 :
  sizes_agree p ce -> add_element t1 t2 <> None -> binary_agree p r ce s m Oadd t1 t2.
Proof. intros S F. apply binary_agree_of_eq, binary_eq_add_pointer; assumption. Qed.

(** * Pointer comparisons

    The six comparisons at the five pointer cases of [classify_cmp]
    ([cmp_case_pp], [cmp_case_pi], [cmp_case_ip], [cmp_case_pl],
    [cmp_case_lp]): Lean's [Scalar.compare] is CompCert's [sem_cmp] on
    related states at every comparison and every pair of values; no case
    is excluded.  [pointerCompare_match]: Lean's [pointerCompare] is
    CompCert's [Val.cmplu_bool] at [Mem.valid_pointer]: two [long]s
    compare unsigned; a [long] against a pointer (either order) is
    [cmp_different_blocks] when the [long] is zero and the pointer weakly
    valid, else undefined; two pointers in one block compare their offsets
    unsigned when both are weakly valid, in two blocks they are
    [cmp_different_blocks] when both are valid, else undefined; every other
    pair is undefined.  [compare_pointer_match]: an [int] operand is
    widened by [Word32.toLong] where [sem_cmp] widens it by
    [ptrofs_of_int] (the same value, [ptrofs_of_int_agree]); a pointer
    where the [int] is expected, and every value other than an [int], a
    [long] or a pointer where the pointer cases read one, is undefined on
    both sides ([Archi.ptr64 = true]).  [binary_compare_pointer_match]:
    the same through [Scalar.binary] and [sem_binary_operation]. *)

(** [Ptrofs.cmpu] of [Ptrofs.of_int64] is [Int64.cmpu] on x86_64. *)
Lemma ptrofs_cmpu_of_int64 c (x y : int64) :
  Ptrofs.cmpu c (Ptrofs.of_int64 x) (Ptrofs.of_int64 y) = Int64.cmpu c x y.
Proof.
  unfold Ptrofs.cmpu, Int64.cmpu, Ptrofs.eq, Ptrofs.ltu, Int64.eq, Int64.ltu.
  rewrite !ptrofs_unsigned_of_int64. reflexivity.
Qed.

Lemma compareDifferentBlocks_match c :
  option_of_lean bool_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_compareDifferentBlocks (comparison_to_lean c)) =
  Val.cmp_different_blocks c.
Proof. destruct c; reflexivity. Qed.

(** The offset [validPointer] reads in [pointerCompare]. *)
Lemma offset_unsigned_match (o : L.UInt64) :
  Z_of_lean (L.Int_ofNat (L.UInt64_toNat o)) = Ptrofs.unsigned (Ptrofs.of_int64 (uint64_of_lean o)).
Proof. rewrite ptrofs_unsigned_of_int64, <- uint64_toNat_match. reflexivity. Qed.

(** [pointerCompare] is [Val.cmplu_bool (Mem.valid_pointer m)] on related
    states, at every comparison and every pair of values. *)
Theorem pointerCompare_match c s m cmp (v1 v2 : L.LeanCodegen_CompCert_V318_Concrete_Value) :
  mem_match s m ->
  option_of_lean bool_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_pointerCompare _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) s (comparison_to_lean cmp) v1 v2) =
  Val.cmplu_bool (Mem.valid_pointer m) cmp (val_of_lean v1) (val_of_lean v2).
Proof.
  intros M. unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_pointerCompare, Val.cmplu_bool.
  destruct v1, v2; cbn [val_of_lean]; scalar_red; cbn [negb Archi.ptr64]; try reflexivity.
  - cbn [option_of_lean]. rewrite (compareWord64_match Unsigned). reflexivity.
  - rewrite ite_decide, decide_bool_true, bool_of_lean_and, word64_equal_match, word64_zero_match,
      (weakValidPointer_match c s m _ _ M).
    unfold Mem.weak_valid_pointer. destruct (_ && _); [apply compareDifferentBlocks_match | reflexivity].
  - rewrite ite_decide, decide_bool_true, bool_of_lean_and, word64_equal_match, word64_zero_match,
      (weakValidPointer_match c s m _ _ M).
    unfold Mem.weak_valid_pointer. destruct (_ && _); [apply compareDifferentBlocks_match | reflexivity].
  - rewrite ite_decide, decide_positive_eq. unfold eq_block. destruct (peq _ _); cbn [proj_sumbool].
    + rewrite ite_decide, decide_bool_true, bool_of_lean_and, !(weakValidPointer_match c s m _ _ M).
      unfold Mem.weak_valid_pointer. destruct (_ && _); cbn [option_of_lean]; [|reflexivity].
      rewrite ptrofs_cmpu_of_int64, (compareWord64_match Unsigned). reflexivity.
    + rewrite ite_decide, decide_bool_true, bool_of_lean_and.
      change (L.LeanCodegen_CompCert_V318_Concrete_Scalar_Context_validPointer _
        (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c))
        with L.LeanCodegen_CompCert_V318_Concrete_Memory_State_validPointer.
      rewrite !(validPointer_match s m _ _ M), !offset_unsigned_match.
      destruct (_ && _); [apply compareDifferentBlocks_match | reflexivity].
Qed.

Lemma option_map_valueOfBool (x : L.Option_inst1 L.Bool) :
  option_of_lean val_of_lean
    (L.Option_map_inst3 L.Bool _ L.LeanCodegen_CompCert_V318_Concrete_Scalar_valueOfBool x) =
  option_map Val.of_bool (option_of_lean bool_of_lean x).
Proof. destruct x; try reflexivity. rewrite option_of_lean_map_some, valueOfBool_match. reflexivity. Qed.

(** [Scalar.compare] is [sem_cmp] on related states at the pointer cases
    of [classify_cmp], every comparison and every pair of values. *)
Theorem compare_pointer_match c s m cmp (v1 v2 : L.LeanCodegen_CompCert_V318_Concrete_Value) t1 t2 :
  mem_match s m -> classify_cmp t1 t2 <> cmp_default ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_compare _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (comparison_to_lean cmp)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_cmp cmp (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  intros M D. unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_compare, sem_cmp, cmp_ptr.
  rewrite classifyCompare_eq.
  destruct (classify_cmp t1 t2) as [|si|si| | |]; [..|contradiction D; reflexivity];
    cbn [cmp_case_to_lean]; scalar_red; cbn [Archi.ptr64].
  - rewrite option_map_valueOfBool, (pointerCompare_match c s m cmp v1 v2 M). reflexivity.
  - destruct v2; cbn [val_of_lean]; scalar_red; try reflexivity.
    rewrite option_map_valueOfBool, (pointerCompare_match c s m cmp _ _ M). cbn [val_of_lean Vptrofs Archi.ptr64].
    rewrite word32_toLong_match, (Ptrofs.agree64_to_int_eq _ _ (ptrofs_of_int_agree si _)). reflexivity.
  - destruct v1; cbn [val_of_lean]; scalar_red; try reflexivity.
    rewrite option_map_valueOfBool, (pointerCompare_match c s m cmp _ _ M). cbn [val_of_lean Vptrofs Archi.ptr64].
    rewrite word32_toLong_match, (Ptrofs.agree64_to_int_eq _ _ (ptrofs_of_int_agree si _)). reflexivity.
  - destruct v2; cbn [val_of_lean]; scalar_red; try reflexivity;
      rewrite option_map_valueOfBool, (pointerCompare_match c s m cmp _ _ M); cbn [val_of_lean Vptrofs Archi.ptr64];
      rewrite ?(Ptrofs.to_int64_of_int64 ptr64_x86_64); reflexivity.
  - destruct v1; cbn [val_of_lean]; scalar_red; try reflexivity;
      rewrite option_map_valueOfBool, (pointerCompare_match c s m cmp _ _ M); cbn [val_of_lean Vptrofs Archi.ptr64];
      rewrite ?(Ptrofs.to_int64_of_int64 ptr64_x86_64); reflexivity.
Qed.

(** [Scalar.binary] is [sem_binary_operation] on related states at the six
    comparisons ([word_comparison] defined) and the pointer cases of
    [classify_cmp], every pair of values. *)
Theorem binary_compare_pointer_match c ce s m op (v1 v2 : L.LeanCodegen_CompCert_V318_Concrete_Value) t1 t2 :
  mem_match s m -> word_comparison op <> None -> classify_cmp t1 t2 <> cmp_default ->
  option_of_lean val_of_lean
    (L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary _
       (L.LeanCodegen_CompCert_V318_Concrete_Memory_scalarContext c) (binary_operation_to_lean op)
       v1 (type_to_lean t1) v2 (type_to_lean t2) s) =
  sem_binary_operation ce op (val_of_lean v1) t1 (val_of_lean v2) t2 m.
Proof.
  intros M W D.
  destruct op; try (contradiction W; reflexivity); cbn [sem_binary_operation binary_operation_to_lean];
    unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_binary; scalar_red;
    unfold L.LeanCodegen_CompCert_V318_Concrete_Scalar_comparisonOfOperation;
    lazy beta iota zeta delta [L.Option_casesOn_inst2 L.Option_inst1_recl]; scalar_red;
    match goal with |- _ = sem_cmp ?k _ _ _ _ _ => exact (compare_pointer_match c s m k v1 v2 t1 t2 M D) end.
Qed.

(** The node equation of a pointer comparison, on related states. *)
Lemma binary_eq_compare_pointer p r ce (s : LMemory p r) m op t1 t2 :
  mem_match s m -> word_comparison op <> None -> classify_cmp t1 t2 <> cmp_default ->
  binary_eq p r ce s m op t1 t2.
Proof.
  intros M W D v1 v2.
  pose proof (binary_compare_pointer_match (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_composites p)
    ce s m op (val_to_lean v1) (val_to_lean v2) t1 t2 M W D) as N.
  rewrite !val_of_to in N. exact N.
Qed.

(** * Expressions with [mem_match] as the only memory hypothesis

    [memory_agree_lean_at] and [memory_agree_at] (EvalExpr.v) take
    [deref_agree] at every node that reads memory; [mem_match] gives it
    ([deref_agree_of_mem_match]).  What remains are the hypotheses on the
    operators, [operator_agree_lean_at] and [operator_agree_at], which hold
    on [s5_fragment] under [mem_match]. *)

(** The hypotheses of [memory_agree_lean_at] at the operator nodes. *)
Fixpoint operator_agree_lean_at p r (ce : composite_env) (s : LMemory p r) (m : mem) (a : expr) : Prop :=
  match a with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Etempvar _ _ | Evar _ _ => True
  | Eunop op a1 _ => unary_agree_lean p r s m op (typeof a1) /\ operator_agree_lean_at p r ce s m a1
  | Ebinop op a1 a2 _ =>
      binary_agree_lean p r ce s m op (typeof a1) (typeof a2) /\
      operator_agree_lean_at p r ce s m a1 /\ operator_agree_lean_at p r ce s m a2
  | Ecast a1 t => cast_agree_lean p r s m (typeof a1) t /\ operator_agree_lean_at p r ce s m a1
  | Esizeof t' _ => sizeof_agree p r ce t'
  | Ealignof t' _ => alignof_agree p r ce t'
  | Ederef a1 _ | Efield a1 _ _ => operator_agree_lean_at p r ce s m a1
  | Eaddrof a1 _ =>
      match a1 with
      | Ederef a2 _ | Efield a2 _ _ => operator_agree_lean_at p r ce s m a2
      | _ => True
      end
  end.

(** The hypotheses of [memory_agree_at] at the operator nodes. *)
Fixpoint operator_agree_at p r (ce : composite_env) (s : LMemory p r) (m : mem) (a : expr) : Prop :=
  match a with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Etempvar _ _ | Evar _ _ => True
  | Eunop op a1 _ => unary_agree p r s m op (typeof a1) /\ operator_agree_at p r ce s m a1
  | Ebinop op a1 a2 _ =>
      binary_agree p r ce s m op (typeof a1) (typeof a2) /\
      operator_agree_at p r ce s m a1 /\ operator_agree_at p r ce s m a2
  | Ecast a1 t => cast_agree p r s m (typeof a1) t /\ operator_agree_at p r ce s m a1
  | Esizeof t' _ => sizeof_agree p r ce t'
  | Ealignof t' _ => alignof_agree p r ce t'
  | Ederef a1 _ | Efield a1 _ _ => operator_agree_at p r ce s m a1
  | Eaddrof a1 _ =>
      match a1 with
      | Ederef a2 _ | Efield a2 _ _ => operator_agree_at p r ce s m a2
      | _ => True
      end
  end.

(** On related states, [operator_agree_lean_at] gives [memory_agree_lean_at]. *)
Lemma memory_agree_lean_at_of_mem_match p r ce (s : LMemory p r) m a :
  mem_match s m -> operator_agree_lean_at p r ce s m a -> memory_agree_lean_at p r ce s m a.
Proof.
  intros M. pose proof (fun ty => deref_agree_of_mem_match p r s m ty M) as D.
  induction a; cbn [operator_agree_lean_at memory_agree_lean_at]; intros; repeat split; try apply D; try tauto.
  all: match goal with H : context [match ?x with _ => _ end] |- _ => destruct x end;
    cbn [operator_agree_lean_at memory_agree_lean_at] in *; tauto.
Qed.

(** On related states, [operator_agree_at] gives [memory_agree_at]. *)
Lemma memory_agree_at_of_mem_match p r ce (s : LMemory p r) m a :
  mem_match s m -> operator_agree_at p r ce s m a -> memory_agree_at p r ce s m a.
Proof.
  intros M. pose proof (fun ty => deref_agree_of_mem_match p r s m ty M) as D.
  induction a; cbn [operator_agree_at memory_agree_at]; intros; repeat split; try apply D; try tauto.
  all: match goal with H : context [match ?x with _ => _ end] |- _ => destruct x end;
    cbn [operator_agree_at memory_agree_at] in *; tauto.
Qed.

(** On related states, [operator_agree_lean_at] gives [lvalue_agree_lean_at]. *)
Lemma lvalue_agree_lean_at_of_mem_match p r ce (s : LMemory p r) m a :
  mem_match s m -> operator_agree_lean_at p r ce s m a -> lvalue_agree_lean_at p r ce s m a.
Proof.
  intros M. destruct a; cbn [operator_agree_lean_at lvalue_agree_lean_at]; try tauto;
    apply memory_agree_lean_at_of_mem_match; exact M.
Qed.

(** On related states, [operator_agree_at] gives [lvalue_agree_at]. *)
Lemma lvalue_agree_at_of_mem_match p r ce (s : LMemory p r) m a :
  mem_match s m -> operator_agree_at p r ce s m a -> lvalue_agree_at p r ce s m a.
Proof.
  intros M. destruct a; cbn [operator_agree_at lvalue_agree_at]; try tauto;
    apply memory_agree_at_of_mem_match; exact M.
Qed.

(** Lean's evaluation gives CompCert's ([eval_expr_lean_memory] with
    [mem_match s m] in place of [deref_agree] at the nodes that read
    memory). *)
Theorem eval_expr_lean_mem_match p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a v' :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  mem_match s m -> operator_agree_lean_at p r ge s m a ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s (expr_to_lean a) v' ->
  exists v, eval_expr ge e le m a v /\ val_to_lean v = v'.
Proof.
  intros T Lc Sy Fm M A. apply (eval_expr_lean_memory p r ge e le m locals temps s a v' T Lc Sy Fm).
  exact (memory_agree_lean_at_of_mem_match p r ge s m a M A).
Qed.

(** The same for an lvalue and its location. *)
Theorem eval_lvalue_lean_mem_match p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a blk ofs bf :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  mem_match s m -> operator_agree_lean_at p r ge s m a ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue (CM p r) locals temps s (expr_to_lean a) blk ofs bf ->
  exists b o bf', eval_lvalue ge e le m a b o bf' /\ loc_to_lean (b, o, bf') = (blk, ofs, bf).
Proof.
  intros T Lc Sy Fm M A. apply (eval_lvalue_lean_memory p r ge e le m locals temps s a blk ofs bf T Lc Sy Fm).
  exact (lvalue_agree_lean_at_of_mem_match p r ge s m a M A).
Qed.

(** CompCert's evaluation gives Lean's ([eval_expr_memory] with
    [mem_match s m] in place of [deref_agree]). *)
Theorem eval_expr_mem_match p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a v :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  mem_match s m -> operator_agree_at p r ge s m a -> eval_expr ge e le m a v ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s
    (expr_to_lean a) (val_to_lean v).
Proof.
  intros T Lc Sy Fm M A. apply (eval_expr_memory p r ge e le m locals temps s a v T Lc Sy Fm).
  exact (memory_agree_at_of_mem_match p r ge s m a M A).
Qed.

(** The same for an lvalue and its location. *)
Theorem eval_lvalue_mem_match p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a b o bf :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  mem_match s m -> operator_agree_at p r ge s m a -> eval_lvalue ge e le m a b o bf ->
  L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue (CM p r) locals temps s
    (expr_to_lean a) (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf).
Proof.
  intros T Lc Sy Fm M A. apply (eval_lvalue_memory p r ge e le m locals temps s a b o bf T Lc Sy Fm).
  exact (lvalue_agree_at_of_mem_match p r ge s m a M A).
Qed.

(** [s3_fragment] (EvalExpr.v) closed under [Evar], [Ederef], [Efield] and
    [Eaddrof]: the operators are those of [s3_fragment], under the same
    conditions on their types, with pointer [Oadd] at every element type
    ([add_element] defined: a pointer and an integer, in either order),
    the six comparisons at the pointer cases of [classify_cmp] (a pointer
    against a pointer, an [int] or a [long], in either order), [Esizeof]
    and [Ealignof] of every type.  The operator hypotheses of pointer
    [Oadd], [Esizeof] and [Ealignof] read the sizes of types
    ([sizes_agree]). *)
Fixpoint s5_fragment (a : expr) : Prop :=
  match a with
  | Econst_int _ _ | Econst_float _ _ | Econst_single _ _ | Econst_long _ _ | Etempvar _ _ | Evar _ _ => True
  | Eunop Onotbool a1 _ =>
      classify_bool (typeof a1) <> bool_case_f /\ classify_bool (typeof a1) <> bool_case_s /\
      s5_fragment a1
  | Eunop Oneg a1 _ =>
      classify_neg (typeof a1) <> neg_case_f /\ classify_neg (typeof a1) <> neg_case_s /\
      s5_fragment a1
  | Eunop Onotint a1 _ => s5_fragment a1
  | Eunop _ _ _ => False
  | Ebinop op a1 a2 _ =>
      (word_operation op = true /\ binarith_word (classify_binarith (typeof a1) (typeof a2)) \/
       word_division op = true /\ binarith_word (classify_binarith (typeof a1) (typeof a2)) \/
       op = Oshl \/ op = Oshr \/
       bitwise_operation op = true /\ binarith_word (classify_binarith (typeof a1) (typeof a2)) \/
       op = Oadd /\ add_element (typeof a1) (typeof a2) <> None \/
       word_comparison op <> None /\ classify_cmp (typeof a1) (typeof a2) <> cmp_default) /\
      s5_fragment a1 /\ s5_fragment a2
  | Ecast a1 t => cast_float_free (classify_cast (typeof a1) t) /\ s5_fragment a1
  | Ederef a1 _ | Efield a1 _ _ => s5_fragment a1
  | Eaddrof a1 _ =>
      match a1 with
      | Ederef a2 _ | Efield a2 _ _ => s5_fragment a2
      | _ => True
      end
  | Esizeof _ _ | Ealignof _ _ => True
  end.

(** On related states, under [sizes_agree] (pointer [Oadd], [Esizeof]
    and [Ealignof] read the sizes of types), [s5_fragment] gives
    [operator_agree_lean_at]. *)
Lemma s5_fragment_agree_lean p r ce (s : LMemory p r) m a :
  sizes_agree p ce -> mem_match s m -> s5_fragment a -> operator_agree_lean_at p r ce s m a.
Proof.
  intros S M. induction a; cbn [s5_fragment operator_agree_lean_at]; try tauto.
  - match goal with |- context [match ?x with _ => _ end] => destruct x end;
      cbn [s5_fragment operator_agree_lean_at] in *; tauto.
  - destruct u; try tauto.
    + intros (nf & ns & F). split; [apply unary_agree_lean_of_eq, unary_eq_notbool|]; auto.
    + intros F. split; [apply unary_agree_lean_of_eq, unary_eq_notint|]; auto.
    + intros (nf & ns & F). split; [apply unary_agree_lean_of_eq, unary_eq_neg|]; auto.
  - intros ([[W B]|[[W U]|[O|[O|[[W B]|[[O A]|[W C]]]]]]] & F1 & F2); (split; [apply binary_agree_lean_of_eq|auto]).
    + apply binary_eq_word; assumption.
    + apply binary_eq_division; assumption.
    + rewrite O. apply binary_eq_shiftLeft.
    + rewrite O. apply binary_eq_shiftRight.
    + apply binary_eq_bitwise; assumption.
    + rewrite O. apply binary_eq_add_pointer; assumption.
    + apply binary_eq_compare_pointer; assumption.
  - intros (F & F1). split; [apply cast_agree_lean_of_eq, cast_eq_float_free|]; auto.
  - intros _. apply sizeof_agree_of_sizes; exact S.
  - intros _. apply alignof_agree_of_sizes; exact S.
Qed.

(** On related states, under [sizes_agree], [s5_fragment] gives
    [operator_agree_at]. *)
Lemma s5_fragment_agree p r ce (s : LMemory p r) m a :
  sizes_agree p ce -> mem_match s m -> s5_fragment a -> operator_agree_at p r ce s m a.
Proof.
  intros S M. induction a; cbn [s5_fragment operator_agree_at]; try tauto.
  - match goal with |- context [match ?x with _ => _ end] => destruct x end;
      cbn [s5_fragment operator_agree_at] in *; tauto.
  - destruct u; try tauto.
    + intros (nf & ns & F). split; [apply unary_agree_notbool|]; auto.
    + intros F. split; [apply unary_agree_notint|]; auto.
    + intros (nf & ns & F). split; [apply unary_agree_neg|]; auto.
  - intros ([[W B]|[[W U]|[O|[O|[[W B]|[[O A]|[W C]]]]]]] & F1 & F2); (split; [|auto]).
    + apply binary_agree_word; assumption.
    + apply binary_agree_division; assumption.
    + rewrite O. apply binary_agree_shiftLeft.
    + rewrite O. apply binary_agree_shiftRight.
    + apply binary_agree_bitwise; assumption.
    + rewrite O. apply binary_agree_add_pointer; assumption.
    + apply binary_agree_of_eq, binary_eq_compare_pointer; assumption.
  - intros (F & F1). split; [apply cast_agree_float_free|]; auto.
  - intros _. apply sizeof_agree_of_sizes; exact S.
  - intros _. apply alignof_agree_of_sizes; exact S.
Qed.

(** Both directions on [s5_fragment]: under the relations of the
    environments ([temps_match], [locals_match], [symbols_match],
    [fields_match]), of the sizes ([sizes_agree]) and of the memories
    ([mem_match]), CompCert evaluates
    [a] to a value that [val_to_lean] maps to [v'] if and only if Lean
    evaluates [expr_to_lean a] to [v']. *)
Theorem eval_expr_s5_fragment_iff p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a v' :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  sizes_agree p ge -> mem_match s m -> s5_fragment a ->
  ((exists v, eval_expr ge e le m a v /\ val_to_lean v = v') <->
   Box (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalExpr (CM p r) locals temps s
          (expr_to_lean a) v')).
Proof.
  intros T Lc Sy Fm Sz M F. split.
  - intros (v & H & <-). apply box.
    exact (eval_expr_mem_match p r ge e le m locals temps s a v T Lc Sy Fm M
      (s5_fragment_agree p r ge s m a Sz M F) H).
  - intros [D]. exact (eval_expr_lean_mem_match p r ge e le m locals temps s a v' T Lc Sy Fm M
      (s5_fragment_agree_lean p r ge s m a Sz M F) D).
Qed.

(** The same for an lvalue and its location. *)
Theorem eval_lvalue_s5_fragment_iff p r (ge : genv) e le m
    (locals : L.LeanCodegen_CompCert_V318_ClightSemantics_LocalEnvironment (CM p r))
    (temps : L.LeanCodegen_CompCert_V318_ClightSemantics_TempEnvironment (CM p r))
    (s : LMemory p r) a blk ofs bf :
  temps_match p r temps le -> locals_match p r locals e -> symbols_match p r ge -> fields_match p r ge ->
  sizes_agree p ge -> mem_match s m -> s5_fragment a ->
  ((exists b o bf', eval_lvalue ge e le m a b o bf' /\ loc_to_lean (b, o, bf') = (blk, ofs, bf)) <->
   Box (L.LeanCodegen_CompCert_V318_ClightSemantics_EvalLValue (CM p r) locals temps s
          (expr_to_lean a) blk ofs bf)).
Proof.
  intros T Lc Sy Fm Sz M F. split.
  - intros (b & o & bf' & H & E). injection E as <- <- <-. apply box.
    exact (eval_lvalue_mem_match p r ge e le m locals temps s a b o bf' T Lc Sy Fm M
      (s5_fragment_agree p r ge s m a Sz M F) H).
  - intros [D]. exact (eval_lvalue_lean_mem_match p r ge e le m locals temps s a blk ofs bf T Lc Sy Fm M
      (s5_fragment_agree_lean p r ge s m a Sz M F) D).
Qed.

(** * Assignment

    [assignLocation] against CompCert's [assign_loc] outside the by-copy
    case (a store through the access chunk, or a bitfield store), for the
    same type, location and value: both fail, or both succeed with states
    related by [mem_match]. *)

Lemma bvn_ofNat (w x : Lean.Nat) : bvn (L.BitVec_ofNat w x) = (Lean.N_of_Nat x mod 2 ^ Lean.N_of_Nat w)%N.
Proof.
  unfold bvn. change (L.BitVec_toNat w (L.BitVec_ofNat w x)) with (Lean.val _ (L.toFin _ (L.BitVec_ofNat w x))).
  apply bitvec_ofNat_val.
Qed.

(** [insertBitfield] is CompCert's [Int.bitfield_insert] for a field of
    width [width] at bit [pos] of a 32-bit carrier. *)
Theorem insertBitfield_match pos width c n :
  (0 <= pos)%Z -> (0 < width)%Z -> (pos + width <= 32)%Z ->
  uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_insertBitfield (Z_to_lean pos) (Z_to_lean width) c n) =
  Int.bitfield_insert pos width (uint32_of_lean c) (uint32_of_lean n).
Proof.
  intros h1 h2 h3.
  pose proof (toNat_Z_to_lean pos h1) as P. pose proof (toNat_Z_to_lean width ltac:(lia)) as K.
  assert (hw : (0 < 2 ^ width)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (hp : (0 < 2 ^ pos)%Z) by (apply Z.pow_pos_nonneg; lia).
  assert (hwp : (2 ^ width * 2 ^ pos <= 2 ^ 32)%Z).
  { rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  assert (hw32 : (2 ^ width <= 2 ^ 32)%Z) by nia.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_insertBitfield. cbv zeta.
  match goal with |- uint32_of_lean (L.UInt32_ofBitVec (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_bitOr _ ?X
      (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_bitAnd _ _
         (L.LeanCodegen_CompCert_V318_Concrete_FixedWidth_bitNot _ ?Y)))) = _ =>
    transitivity (uint32_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Word32_bitOr (L.UInt32_ofBitVec X)
      (L.LeanCodegen_CompCert_V318_Concrete_Word32_bitAnd c
         (L.LeanCodegen_CompCert_V318_Concrete_Word32_bitNot (L.UInt32_ofBitVec Y))))); [reflexivity|];
    rewrite word32_bitOr_match, word32_bitAnd_match, word32_bitNot_match, (uint32_of_ofBitVec X),
      (uint32_of_ofBitVec Y) end.
  unfold Int.bitfield_insert, Int.shl, Int.zero_ext.
  rewrite (Int.unsigned_repr pos) by (change Int.max_unsigned with 4294967295%Z; lia).
  pose proof (Int.unsigned_range (uint32_of_lean n)) as R. change Int.modulus with (2 ^ 32)%Z in R.
  rewrite Zbits.Zzero_ext_mod by lia. rewrite two_p_equiv.
  assert (R1 : (0 <= Int.unsigned (uint32_of_lean n) mod 2 ^ width < 2 ^ width)%Z) by (apply Z.mod_pos_bound; lia).
  rewrite (Int.unsigned_repr (Int.unsigned (uint32_of_lean n) mod 2 ^ width))
    by (change Int.max_unsigned with 4294967295%Z; lia).
  rewrite (Int.unsigned_repr (2 ^ width - 1)) by (change Int.max_unsigned with 4294967295%Z; lia).
  rewrite !Z.shiftl_mul_pow2 by exact h1.
  f_equal; [|do 2 f_equal].
  - rewrite bvn_shiftLeft, bvn_zeroExtend by (numerals; apply N2Z.inj_le; rewrite K; lia).
    rewrite N2Z.inj_mod, N2Z.inj_mul, N2Z.inj_mod, !N2Z.inj_pow, P, K, <- uint32_unsigned. numerals.
    apply repr_mod_modulus.
  - rewrite bvn_shiftLeft, bvn_ofNat, N_of_Nat_hsub, N_of_Nat_hpow. numerals.
    rewrite N2Z.inj_mod, N2Z.inj_mul, N2Z.inj_mod, N2Z.inj_sub, !N2Z.inj_pow, P, K.
    2: { apply N2Z.inj_le. rewrite N2Z.inj_pow, K. cbn. lia. }
    rewrite (Z.mod_small (2 ^ width - 1)) by lia. apply repr_mod_modulus.
Qed.

(** CompCert's [assign_loc] outside the by-copy case, as a function of the
    memory: a store through the access chunk at a [Full] location, and the
    load, [Int.bitfield_insert] and store of [store_bitfield] at a bitfield
    location. *)
Definition assign_value (ty : type) (m : mem) (b : block) (o : ptrofs) (bf : bitfield) (v : val) : option mem :=
  match bf with
  | Full =>
      match access_mode ty with
      | By_value chunk => Mem.storev chunk m (Vptr b o) v
      | _ => None
      end
  | Bits sz sg pos width =>
      match ty, v with
      | Tint sz1 sg1 _, Vint n =>
          if intsize_eq sz1 sz then
          if signedness_eq sg1 (if zlt width (bitsize_intsize sz) then Signed else sg) then
          if zle 0 pos then if zlt 0 width then if zle width (bitsize_intsize sz) then
          if zle (pos + width) (bitsize_carrier sz) then
            match Mem.loadv (chunk_for_carrier sz) m (Vptr b o) with
            | Some (Vint c) =>
                Mem.storev (chunk_for_carrier sz) m (Vptr b o)
                  (Vint (Int.bitfield_insert (first_bit sz pos width) width c n))
            | _ => None
            end
          else None else None else None else None else None else None
      | _, _ => None
      end
  end.

(** [assign_value] gives [assign_loc]. *)
Lemma assign_value_sound ce ty m b o bf v m' :
  assign_value ty m b o bf v = Some m' -> assign_loc ce ty m b o bf v m'.
Proof.
  destruct bf as [|sz sg pos width]; cbn [assign_value].
  - destruct (access_mode ty) eqn:A; try discriminate. intros S. eapply assign_loc_value; eassumption.
  - destruct ty as [| sz1 sg1 a | | | | | | |]; try discriminate. destruct v; try discriminate.
    destruct (intsize_eq sz1 sz) as [<-|]; [|discriminate].
    destruct (signedness_eq _ _) as [E|]; [|discriminate].
    destruct (zle 0 pos); [|discriminate]. destruct (zlt 0 width); [|discriminate].
    destruct (zle width _); [|discriminate]. destruct (zle (pos + width) _); [|discriminate].
    destruct (Mem.loadv _ _ _) as [[| c | | | | ]|] eqn:Ld; try discriminate.
    intros S. subst sg1. eapply assign_loc_bitfield, store_bitfield_intro; try eassumption; try lia.
    reflexivity.
Qed.

(** [assign_loc] at a type whose access mode is not [By_copy] gives [assign_value]. *)
Lemma assign_value_of_assign_loc ce ty m b o bf v m' :
  access_mode ty <> By_copy -> assign_loc ce ty m b o bf v m' -> assign_value ty m b o bf v = Some m'.
Proof.
  intros NC H. destruct H as [v chunk m' A S | | sz sg pos width v m' v' SB].
  - cbn [assign_value]. rewrite A. exact S.
  - contradiction.
  - inversion SB; subst. cbn [assign_value].
    destruct (intsize_eq sz sz); [|congruence]. destruct (signedness_eq _ _); [|congruence].
    rewrite zle_true, zlt_true, zle_true, zle_true by lia.
    match goal with Ld : Mem.loadv _ _ _ = Some (Vint _) |- _ => rewrite Ld end. assumption.
Qed.

(** Unfold [assignLocation], [CType_rec0] and the helpers of the goal
    and of their bodies ([LocationRed.assign]). *)
Ltac assign_red := ltac2:(LocationRed.assign ()).

(** On related states, [assignLocation] is [assign_value] outside the
    by-copy case, for every composite environment of the Lean side. *)
Theorem assign_match comp s m ty b o bf v : mem_match s m -> access_mode ty <> By_copy ->
  option_match mem_match
    (L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation comp (type_to_lean ty) s
       (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf) (val_to_lean v))
    (assign_value ty m b o bf v).
Proof.
  intros M NC. destruct bf as [|sz sg pos width]; cbn [assign_value bitfield_to_lean].
  - rewrite <- accessMode_match in *. assign_red.
    destruct (L.LeanCodegen_CompCert_V318_Concrete_accessMode (type_to_lean ty)) as [c| | |];
      cbn [mode_of_lean] in *.
    + pose proof (storePointer_match s m c b o (val_to_lean v) M) as S. rewrite val_of_to in S. exact S.
    + exact I.
    + contradiction.
    + exact I.
  - destruct ty as [| sz1 sg1 a | | | | | | |]; cbn [type_to_lean]; assign_red; try exact I.
    destruct v; cbn [val_to_lean]; assign_red; try exact I.
    rewrite ite_decide, decide_bool_true, !bool_of_lean_and, bitfieldRangeValid_match, decide_intsize_eq,
      decide_signedness_eq, bitfieldValueSignedness_match, !intsize_of_to, !signedness_of_to.
    rewrite <- !zle_leb, <- zlt_ltb.
    destruct (intsize_eq sz1 sz), (signedness_eq _ _), (zle 0 pos), (zlt 0 width), (zle width _),
      (zle (pos + width) _); cbn [proj_sumbool andb]; try exact I.
    rewrite <- bitfieldCarrierChunk_match, <- (loadPointer_match s m _ b o M).
    destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_loadPointer _ _ _ _) as [|[| c | | | | ]];
      cbn [option_of_lean val_of_lean]; try exact I.
    replace (first_bit sz pos width) with pos by reflexivity.
    assert (C : (bitsize_carrier sz <= 32)%Z) by (destruct sz; cbn; lia).
    pose proof (storePointer_match s m (L.LeanCodegen_CompCert_V318_Concrete_Memory_bitfieldCarrierChunk
      (intsize_to_lean sz)) b o (L.LeanCodegen_CompCert_V318_Concrete_Value_int
        (L.LeanCodegen_CompCert_V318_Concrete_Memory_insertBitfield (Z_to_lean pos) (Z_to_lean width) c
           (uint32_to_lean i))) M) as S.
    cbn [val_of_lean] in S. rewrite insertBitfield_match, uint32_of_to in S by lia. exact S.
Qed.

(** The relational form: on related states, outside the by-copy case,
    Lean's assignment succeeds if and only if CompCert's [assign_loc] does,
    and the resulting states are related. *)
Theorem assign_agree_of_mem_match ce comp s m ty b o bf v : mem_match s m -> access_mode ty <> By_copy ->
  (forall s', L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation comp (type_to_lean ty) s
       (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf) (val_to_lean v) = L.Option_some_inst1 _ s' ->
     exists m', assign_loc ce ty m b o bf v m' /\ mem_match s' m') /\
  (forall m', assign_loc ce ty m b o bf v m' ->
     exists s', L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation comp (type_to_lean ty) s
       (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf) (val_to_lean v) = L.Option_some_inst1 _ s' /\
     mem_match s' m').
Proof.
  intros M NC. pose proof (assign_match comp s m ty b o bf v M NC) as A. split.
  - intros s' E. rewrite E in A. destruct (assign_value ty m b o bf v) as [m'|] eqn:V; [|contradiction].
    exists m'. split; [apply assign_value_sound; exact V | exact A].
  - intros m' H. rewrite (assign_value_of_assign_loc ce ty m b o bf v m' NC H) in A.
    destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation _ _ _ _ _ _ _) as [|s'];
      [contradiction|]. exists s'. split; [reflexivity | exact A].
Qed.

(** The assignment at the type [ty]: on related states, at every block,
    offset, bit-field and value, Lean's [assignLocation] at the composite
    table [comp] succeeds if and only if CompCert's [assign_loc] at the
    composite environment [ce] does, and the resulting states are
    related.  It holds outside the by-copy case
    ([assign_agree_of_not_copy]) and, when [comp] and [ce] agree, at every
    type ([assign_agree_of_composites], Layout.v). *)
Definition assign_agree (ce : composite_env) comp (ty : type) : Prop :=
  forall s m b o bf v, mem_match s m ->
  (forall s', L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation comp (type_to_lean ty) s
       (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf) (val_to_lean v) = L.Option_some_inst1 _ s' ->
     exists m', assign_loc ce ty m b o bf v m' /\ mem_match s' m') /\
  (forall m', assign_loc ce ty m b o bf v m' ->
     exists s', L.LeanCodegen_CompCert_V318_Concrete_Memory_assignLocation comp (type_to_lean ty) s
       (positive_to_lean b) (ofs_to_lean o) (bitfield_to_lean bf) (val_to_lean v) = L.Option_some_inst1 _ s' /\
     mem_match s' m').

(** [assign_agree] holds at every composite environment and table at a
    type whose access mode is not [By_copy]. *)
Corollary assign_agree_of_not_copy ce comp ty : access_mode ty <> By_copy -> assign_agree ce comp ty.
Proof. intros NC s m b o bf v M. exact (assign_agree_of_mem_match ce comp s m ty b o bf v M NC). Qed.

(** * Heap allocation: [State.malloc] and [extcall_malloc_sem]

    [State.malloc] (Memory/Basic.lean) allocates the block of offsets -8 to [size]
    and stores the size word at offset -8 with chunk [Int64], CompCert's
    [extcall_malloc_sem] on x86_64 ([Mptr] is [Mint64], [size_chunk Mptr]
    is 8). *)

(** The size word of [State.malloc]: [.long (Offset.ofInt size)] is
    [Vptrofs (Ptrofs.repr size)]. *)
Lemma long_ofInt_match (i : L.Int) :
  val_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Value_long (L.LeanCodegen_CompCert_V318_Concrete_Offset_ofInt i)) =
  Vptrofs (Ptrofs.repr (Z_of_lean i)).
Proof.
  unfold Vptrofs. rewrite ptr64_x86_64, <- ofs_ofInt_match, (Ptrofs.to_int64_of_int64 ptr64_x86_64).
  reflexivity.
Qed.

(** [Vptrofs] is injective on x86_64. *)
Lemma vptrofs_inj a b : Vptrofs a = Vptrofs b -> a = b.
Proof.
  intros E. change (Vlong (Ptrofs.to_int64 a) = Vlong (Ptrofs.to_int64 b)) in E.
  assert (T : Ptrofs.to_int64 a = Ptrofs.to_int64 b)
    by exact (f_equal (fun v => match v with Vlong x => x | _ => Int64.zero end) E).
  rewrite <- (Ptrofs.of_int64_to_int64 ptr64_x86_64 a), T. apply (Ptrofs.of_int64_to_int64 ptr64_x86_64).
Qed.

(** [State.malloc] is CompCert's allocation and size-word store at every
    Lean size [size] (negative and over-wide sizes included): on related
    states, [State.malloc s size] and [Mem.store Mptr] at offset
    [- size_chunk Mptr] of the block of [Mem.alloc m (- size_chunk Mptr) size],
    with the value [Vptrofs (Ptrofs.repr size)], both fail, or both succeed
    with related states. *)
Theorem malloc_match s m size : mem_match s m ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_malloc s size)
    (Mem.store Mptr (fst (Mem.alloc m (- size_chunk Mptr) (Z_of_lean size)))
       (snd (Mem.alloc m (- size_chunk Mptr) (Z_of_lean size))) (- size_chunk Mptr)
       (Vptrofs (Ptrofs.repr (Z_of_lean size)))).
Proof.
  intros M. pose proof M as (Hn & _).
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_malloc.
  match goal with |- context [L.LeanCodegen_CompCert_V318_Concrete_Memory_State_allocate s ?lo size] =>
    destruct (allocate_match s m lo size M) as (s' & b & A & M' & _);
    replace (- size_chunk Mptr) with (Z_of_lean lo) by reflexivity end.
  rewrite A, <- long_ofInt_match. revert M'.
  match goal with |- context [Mem.alloc m ?lo ?hi] => destruct (Mem.alloc m lo hi) as [m' b'] eqn:E end.
  cbn [fst snd]. intros M'. rewrite (Mem.alloc_result _ _ _ _ _ E), <- Hn.
  exact (store_mem_match s' m' L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int64 _ _ _ M').
Qed.

(** The shape of every [extcall_malloc_sem] result at a size word [sz]. *)
Lemma malloc_sem_inv ge sz m t v m' : Events.extcall_malloc_sem ge (Vptrofs sz :: nil) m t v m' ->
  t = Events.E0 /\ exists m1 b, Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz) = (m1, b) /\
    Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs sz) = Some m' /\ v = Vptr b Ptrofs.zero.
Proof.
  intros H. remember (Vptrofs sz :: nil) as args eqn:Ea. revert Ea.
  destruct H as [sz0 m0 m1 b m2 A S]. intros Ea.
  pose proof (f_equal (fun l => hd Vundef l) Ea) as E1. cbn beta iota in E1.
  apply vptrofs_inj in E1. subst sz0. split; [reflexivity|]. exists m1, b. split; [exact A|]. split; [exact S|reflexivity].
Qed.

(** [mem_match] is preserved by malloc, at every size word [sz] and every
    Lean size [size] with [Z_of_lean size = Ptrofs.unsigned sz], on related
    states [s] and [m]: (1) every result [v], [m'] of CompCert's
    [extcall_malloc_sem] at [Vptrofs sz] has the trace [E0], [v] is offset 0
    of the Lean block [nextBlock s], and [State.malloc s size] succeeds with
    a state related to [m']; (2) when [State.malloc s size] succeeds with
    [s'], [extcall_malloc_sem] returns that pointer and a memory related to
    [s']. *)
Theorem malloc_sem_match ge s m size sz : mem_match s m -> Z_of_lean size = Ptrofs.unsigned sz ->
  (forall t v m', Events.extcall_malloc_sem ge (Vptrofs sz :: nil) m t v m' ->
     exists s', L.LeanCodegen_CompCert_V318_Concrete_Memory_State_malloc s size = L.Option_some_inst1 _ s' /\
       mem_match s' m' /\ t = Events.E0 /\
       v = Vptr (positive_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_nextBlock s)) Ptrofs.zero) /\
  (forall s', L.LeanCodegen_CompCert_V318_Concrete_Memory_State_malloc s size = L.Option_some_inst1 _ s' ->
     exists m', mem_match s' m' /\
       Events.extcall_malloc_sem ge (Vptrofs sz :: nil) m Events.E0
         (Vptr (positive_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_nextBlock s)) Ptrofs.zero) m').
Proof.
  intros M Z. pose proof (malloc_match s m size M) as R. pose proof M as (Hn & _).
  rewrite Z, Ptrofs.repr_unsigned in R. split.
  - intros t v m' H. destruct (malloc_sem_inv ge sz m t v m' H) as (Et & m1 & b & A & S & Ev). subst t v.
    rewrite A in R; cbn [fst snd] in R; rewrite S in R; rewrite (Mem.alloc_result _ _ _ _ _ A), <- Hn.
    destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_malloc s size) as [|s']; [contradiction R|].
    exists s'. split; [reflexivity|]. split; [exact R|]. split; reflexivity.
  - intros s' E. rewrite E in R.
    destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz)) as [m1 b] eqn:A. cbn [fst snd] in R.
    destruct (Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs sz)) as [m2|] eqn:S; [|contradiction R].
    exists m2. split; [exact R|]. rewrite Hn, <- (Mem.alloc_result _ _ _ _ _ A).
    eapply Events.extcall_malloc_sem_intro; eassumption.
Qed.

(** [State.mallocFree] is CompCert's [extcall_free_sem] step at every
    block [b]: on related states, [State.mallocFree s b] and, when
    [Mem.load Mptr] at offset [- size_chunk Mptr] of [b] gives a 64-bit
    integer [i], [Mem.free] of the offsets [- size_chunk Mptr] to
    [Int64.unsigned i] ([None] otherwise), both fail, or both succeed with
    related states. *)
Theorem mallocFree_match s m b : mem_match s m ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_mallocFree s b)
    (match Mem.load Mptr m (positive_of_lean b) (- size_chunk Mptr) with
     | Some (Vlong i) => Mem.free m (positive_of_lean b) (- size_chunk Mptr) (Int64.unsigned i)
     | _ => None
     end).
Proof.
  intros M. unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_mallocFree.
  match goal with |- context [L.LeanCodegen_CompCert_V318_Concrete_Memory_State_load s ?c b ?lo] =>
    pose proof (load_match_all s m c b lo M) as Ld; pose proof (fun hi => free_match s m b lo hi M) as F;
    change (chunk_of_lean c) with Mptr in Ld; change (Z_of_lean lo) with (- size_chunk Mptr) in Ld, F end.
  rewrite <- Ld.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_load _ _ _ _) as [|v]; [exact I|].
  destruct v; try exact I.
  cbn [option_of_lean val_of_lean]. rewrite <- uint64_toNat_match. exact (F _).
Qed.

(** The shape of every [extcall_free_sem] result at a pointer of offset 0
    (the null-pointer case is not at a [Vptr]). *)
Lemma free_sem_inv ge b m t v m' : Events.extcall_free_sem ge (Vptr b Ptrofs.zero :: nil) m t v m' ->
  t = Events.E0 /\ v = Vundef /\ exists sz, Mem.load Mptr m b (- size_chunk Mptr) = Some (Vptrofs sz) /\
    Mem.free m b (- size_chunk Mptr) (Ptrofs.unsigned sz) = Some m'.
Proof.
  intros H. remember (Vptr b Ptrofs.zero :: nil) as args eqn:Ea. revert Ea.
  destruct H as [b0 sz m0 m1 Ld F | m0]; intros Ea;
    pose proof (f_equal (fun l => hd Vundef l) Ea) as E1; cbn beta iota in E1.
  - assert (Eb : b0 = b) by exact (f_equal (fun v => match v with Vptr x _ => x | _ => b0 end) E1).
    subst b0. split; [reflexivity|]. split; [reflexivity|]. exists sz. split; assumption.
  - change (Vlong Int64.zero = Vptr b Ptrofs.zero) in E1. discriminate E1.
Qed.

(** [mem_match] is preserved by free, at every Lean block [b], on related
    states [s] and [m]: (1) every result [v], [m'] of CompCert's
    [extcall_free_sem] at [Vptr b 0] has the trace [E0] and [v = Vundef],
    and [State.mallocFree s b] succeeds with a state related to [m']; (2)
    when [State.mallocFree s b] succeeds with [s'], [extcall_free_sem] at
    [Vptr b 0] gives a memory related to [s']. *)
Theorem free_sem_match ge s m b : mem_match s m ->
  (forall t v m', Events.extcall_free_sem ge (Vptr (positive_of_lean b) Ptrofs.zero :: nil) m t v m' ->
     exists s', L.LeanCodegen_CompCert_V318_Concrete_Memory_State_mallocFree s b = L.Option_some_inst1 _ s' /\
       mem_match s' m' /\ t = Events.E0 /\ v = Vundef) /\
  (forall s', L.LeanCodegen_CompCert_V318_Concrete_Memory_State_mallocFree s b = L.Option_some_inst1 _ s' ->
     exists m', mem_match s' m' /\
       Events.extcall_free_sem ge (Vptr (positive_of_lean b) Ptrofs.zero :: nil) m Events.E0 Vundef m').
Proof.
  intros M. pose proof (mallocFree_match s m b M) as R. split.
  - intros t v m' H. destruct (free_sem_inv ge _ m t v m' H) as (Et & Ev & sz & Ld & F). subst t v.
    rewrite Ld in R. change (Vptrofs sz) with (Vlong (Ptrofs.to_int64 sz)) in R. cbv iota beta in R.
    rewrite <- (Ptrofs.agree64_to_int ptr64_x86_64 sz), F in R.
    destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_mallocFree s b) as [|s']; [contradiction R|].
    exists s'. split; [reflexivity|]. split; [exact R|]. split; reflexivity.
  - intros s' E. rewrite E in R.
    destruct (Mem.load Mptr m (positive_of_lean b) (- size_chunk Mptr)) as [v|] eqn:Ld; [|contradiction R].
    destruct v; try contradiction R.
    destruct (Mem.free m (positive_of_lean b) (- size_chunk Mptr) (Int64.unsigned i)) as [m'|] eqn:F;
      [|contradiction R].
    exists m'. split; [exact R|].
    apply Events.extcall_free_sem_ptr with (sz := Ptrofs.of_int64 i).
    + rewrite Ld. change (Some (Vlong i) = Some (Vlong (Ptrofs.to_int64 (Ptrofs.of_int64 i)))).
      rewrite (Ptrofs.to_int64_of_int64 ptr64_x86_64). reflexivity.
    + rewrite (Ptrofs.agree64_of_int ptr64_x86_64 i). exact F.
Qed.

(** * Instances

    [*p + 1] for a temporary [p] of type [int *] is in [s5_fragment]; the
    empty memories are related ([empty_match], Memory.v); so on them the
    operator hypotheses hold for that expression under [sizes_agree], and
    the access mode of [int] is not [By_copy]. *)
(** [*p + 1] is in [s5_fragment]. *)
Example s5_fragment_deref_add :
  s5_fragment (Ebinop Oadd
    (Ederef (Etempvar 1%positive (Tpointer (Tint I32 Signed noattr) noattr)) (Tint I32 Signed noattr))
    (Econst_int Int.one (Tint I32 Signed noattr)) (Tint I32 Signed noattr)).
Proof. cbn. split; [left; split; [reflexivity | exact I] | split; exact I]. Qed.

(** The operator hypotheses of [*p + 1] hold on the empty memories. *)
Example operator_agree_deref_add p r ce : sizes_agree p ce ->
  operator_agree_at p r ce L.LeanCodegen_CompCert_V318_Concrete_Memory_empty Mem.empty
    (Ebinop Oadd
      (Ederef (Etempvar 1%positive (Tpointer (Tint I32 Signed noattr) noattr)) (Tint I32 Signed noattr))
      (Econst_int Int.one (Tint I32 Signed noattr)) (Tint I32 Signed noattr)).
Proof. intros S. apply s5_fragment_agree; [exact S | exact empty_match | exact s5_fragment_deref_add]. Qed.

(** [deref_agree] holds on the empty memories at every type. *)
Example deref_agree_empty p r ty :
  deref_agree p r L.LeanCodegen_CompCert_V318_Concrete_Memory_empty Mem.empty ty.
Proof. exact (deref_agree_of_mem_match p r _ Mem.empty ty empty_match). Qed.

(** The access mode of [int] is not [By_copy]. *)
Example access_mode_int_not_copy : access_mode (Tint I32 Signed noattr) <> By_copy.
Proof. discriminate. Qed.

(** * Initial memory: the permission drop

    [State.dropPermission] and [Mem.drop_perm], the last step of CompCert's
    [alloc_global] for every global: both fail, or both succeed with related
    states. *)
Theorem dropPermission_match s m b lo hi pr : mem_match s m ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_dropPermission s b lo hi pr)
    (Mem.drop_perm m (positive_of_lean b) (Z_of_lean lo) (Z_of_lean hi) (perm_of_lean pr)).
Proof.
  intros M. pose proof M as (Hn & Hc & Hcur & Hmax).
  pose proof (rangePermission_match s m L.LeanCodegen_CompCert_V318_Concrete_Memory_PermissionKind_current
    b lo hi L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_freeable M) as R.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Memory_State_dropPermission, Mem.drop_perm. cbv zeta.
  rewrite ite_decide, decide_bool_true.
  destruct (Mem.range_perm_dec m (positive_of_lean b) (Z_of_lean lo) (Z_of_lean hi) Cur Freeable) as [r|r].
  - rewrite (proj2 R r). cbn [option_match].
    apply mem_match_mk; cbn [Mem.nextblock Mem.mem_contents Mem.mem_access]; [exact Hn | exact Hc | |];
      intros q o; rewrite ite_decide, decide_and, decide_and, decide_positive_eq, decide_le, decide_lt,
        PMap.gsspec;
      (destruct (peq _ _) as [e|ne]; cbn [proj_sumbool andb];
       [rewrite zle_leb, zlt_ltb; destruct (_ && _)%bool; [reflexivity|]; rewrite <- e | ]);
      first [apply Hcur | apply Hmax].
  - generalize (proj1 R). destruct (bool_of_lean _); intros h;
      [exfalso; exact (r (h eq_refl)) | first [exact I | reflexivity]].
Qed.

(** * Initial memory: the zero fill

    Lean's [storeZeros] is [storeZeroBytes] at [Int.toNat] of the count;
    CompCert's [store_zeros] is a well-founded recursion on the [Z]
    count.  Both store [Vzero] at [Mint8unsigned] byte by byte. *)

(** The zero of [UInt32] that [storeZeroBytes] stores. *)
Local Abbreviation LZero32 :=
  (L.OfNat_ofNat_inst1 L.UInt32 Lean.Nat_zero (L.UInt32_instOfNat Lean.Nat_zero)).

(** The integer [1] that [storeZeroBytes] adds to the offset. *)
Local Abbreviation LIntOne :=
  (L.OfNat_ofNat_inst1 L.Int (Lean.Nat_succ Lean.Nat_zero) (L.instOfNat (Lean.Nat_succ Lean.Nat_zero))).

(** One step of [storeZeroBytes]: one byte store, then the rest. *)
Lemma storeZeroBytes_succ s b o k :
  L.LeanCodegen_CompCert_V318_Concrete_Global_storeZeroBytes s b o (Lean.Nat_succ k) =
  match L.LeanCodegen_CompCert_V318_Concrete_Memory_State_store s
          L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int8Unsigned b o
          (L.LeanCodegen_CompCert_V318_Concrete_Value_int LZero32) with
  | L.Option_none_inst1 _ => L.Option_none_inst1 _
  | L.Option_some_inst1 _ st =>
      L.LeanCodegen_CompCert_V318_Concrete_Global_storeZeroBytes st b
        (L.HAdd_hAdd_inst7 L.Int L.Int L.Int (L.instHAdd_inst1 L.Int L.Int_instAdd) o LIntOne) k
  end.
Proof. reflexivity. Qed.

(** The zero of [UInt32] is [Int.zero]. *)
Lemma uint32_of_zero_literal : uint32_of_lean LZero32 = Int.zero.
Proof.
  change LZero32 with (L.UInt32_ofNat Lean.Nat_zero). rewrite uint32_ofNat_match. reflexivity.
Qed.

(** [storeZeroBytes] at a Lean [Nat] count is [store_zeros] at the same
    count, on related states. *)
Lemma storeZeroBytes_match b k : forall s m o, mem_match s m ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Global_storeZeroBytes s b o k)
    (store_zeros m (positive_of_lean b) (Z_of_lean o) (Z.of_N (Lean.N_of_Nat k))).
Proof.
  induction k as [|k IH]; intros s m o M; rewrite store_zeros_equation.
  - change (Z.of_N (Lean.N_of_Nat Lean.Nat_zero)) with 0%Z. cbn [zle Z_le_gt_dec]. exact M.
  - rewrite N_of_Nat_succ. destruct (zle (Z.of_N (N.succ (Lean.N_of_Nat k))) 0) as [l|_]; [lia|].
    rewrite storeZeroBytes_succ.
    pose proof (store_mem_match s m L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int8Unsigned b o
      (L.LeanCodegen_CompCert_V318_Concrete_Value_int LZero32) M) as S.
    cbn [chunk_of_lean val_of_lean] in S. rewrite uint32_of_zero_literal in S. unfold Vzero.
    destruct (L.LeanCodegen_CompCert_V318_Concrete_Memory_State_store _ _ _ _ _) as [|st];
      destruct (Mem.store _ _ _ _ _) as [m'|]; cbn [option_match] in S |- *; try contradiction; [exact I|].
    replace (Z.of_N (N.succ (Lean.N_of_Nat k)) - 1)%Z with (Z.of_N (Lean.N_of_Nat k)) by lia.
    rewrite <- Z_of_lean_succ. exact (IH st m' _ S).
Qed.

(** [Global.storeZeros] and [store_zeros]: on related states, both fail
    or both give related states, at every block, offset and count (a
    nonpositive count leaves both memories unchanged). *)
Theorem storeZeros_match s m b o n : mem_match s m ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Global_storeZeros s b o n)
    (store_zeros m (positive_of_lean b) (Z_of_lean o) (Z_of_lean n)).
Proof.
  intros M. pose proof (storeZeroBytes_match b (L.Int_toNat n) s m o M) as S.
  rewrite Z_of_lean_toNat in S.
  change (L.LeanCodegen_CompCert_V318_Concrete_Global_storeZeros s b o n)
    with (L.LeanCodegen_CompCert_V318_Concrete_Global_storeZeroBytes s b o (L.Int_toNat n)).
  assert (E : forall z, (z <= 0)%Z -> store_zeros m (positive_of_lean b) (Z_of_lean o) z = Some m)
    by (intros z h; rewrite store_zeros_equation; destruct (zle z 0); [reflexivity | lia]).
  destruct (Z_le_gt_dec (Z_of_lean n) 0) as [l|l].
  - rewrite Z.max_l in S by lia. rewrite E in S by lia. rewrite E by lia. exact S.
  - rewrite Z.max_r in S by lia. exact S.
Qed.

(** * Initial memory: the initializers *)

(** The symbol tables of a Lean global environment and of a CompCert one
    agree: the same block, or none, for every identifier. *)
Definition env_symbols_match {F V : Type}
    (env : L.LeanCodegen_CompCert_V318_Concrete_Global_Environment) (ge : Genv.t F V) : Prop :=
  forall id,
    L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findSymbol env id =
    option_to_lean positive_to_lean (Genv.find_symbol ge (positive_of_lean id)).

(** [Global.storeInitData] and [Genv.store_init_data]: on related states and
    agreeing symbol tables, both fail or both give related states, at every
    block, offset and initializer. *)
Theorem storeInitData_match {F V : Type} env (ge : Genv.t F V) s m b o d :
  mem_match s m -> env_symbols_match env ge ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Global_storeInitData env s b o d)
    (Genv.store_init_data ge m (positive_of_lean b) (Z_of_lean o) (init_data_of_lean d)).
Proof.
  intros M Sym. destruct d as [x|x|x|x|x|x|n|x off]; cbn [init_data_of_lean Genv.store_init_data].
  - exact (store_mem_match s m L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int8Unsigned b o
      (L.LeanCodegen_CompCert_V318_Concrete_Value_int x) M).
  - exact (store_mem_match s m L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int16Unsigned b o
      (L.LeanCodegen_CompCert_V318_Concrete_Value_int x) M).
  - exact (store_mem_match s m L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int32 b o
      (L.LeanCodegen_CompCert_V318_Concrete_Value_int x) M).
  - exact (store_mem_match s m L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int64 b o
      (L.LeanCodegen_CompCert_V318_Concrete_Value_long x) M).
  - exact (store_mem_match s m L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_float32 b o
      (L.LeanCodegen_CompCert_V318_Concrete_Value_single x) M).
  - exact (store_mem_match s m L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_float64 b o
      (L.LeanCodegen_CompCert_V318_Concrete_Value_float x) M).
  - exact M.
  - change (L.LeanCodegen_CompCert_V318_Concrete_Global_storeInitData env s b o
        (L.LeanCodegen_CompCert_V318_Clight_InitData_addressOf x off))
      with (match L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findSymbol env x with
            | L.Option_none_inst1 _ => L.Option_none_inst1 LState
            | L.Option_some_inst1 _ t =>
                L.LeanCodegen_CompCert_V318_Concrete_Memory_State_store s
                  L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int64 b o
                  (L.LeanCodegen_CompCert_V318_Concrete_Value_pointer t
                     (L.LeanCodegen_CompCert_V318_Concrete_Offset_ofInt off))
            end).
    rewrite Sym. destruct (Genv.find_symbol ge (positive_of_lean x)) as [b'|]; cbn [option_to_lean];
      [|exact I].
    pose proof (store_mem_match s m L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int64 b o
      (L.LeanCodegen_CompCert_V318_Concrete_Value_pointer (positive_to_lean b')
         (L.LeanCodegen_CompCert_V318_Concrete_Offset_ofInt off)) M) as S.
    cbn [chunk_of_lean val_of_lean] in S. rewrite positive_of_to, ofs_ofInt_match in S. exact S.
Qed.

(** The integer [0] of the Lean model. *)
Local Abbreviation LIntZero :=
  (L.OfNat_ofNat_inst1 L.Int Lean.Nat_zero (L.instOfNat Lean.Nat_zero)).

(** Lean's [max] on [Int] is [Z.max]. *)
Lemma Z_of_lean_max (a b : L.Int) :
  Z_of_lean (L.Max_max_inst1 L.Int L.Int_instMax a b) = Z.max (Z_of_lean a) (Z_of_lean b).
Proof.
  change (L.Max_max_inst1 L.Int L.Int_instMax a b)
    with (L.ite L.Int (L.LE_le_inst1 L.Int L.Int_instLEInt a b) (L.Int_decLe a b) b a).
  rewrite ite_decide, decide_le. destruct (Z.leb_spec (Z_of_lean a) (Z_of_lean b)); lia.
Qed.

(** [Global.initDataSize] is [init_data_size]. *)
Lemma initDataSize_match d :
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataSize d) =
  init_data_size (init_data_of_lean d).
Proof.
  destruct d as [x|x|x|x|x|x|n|x off]; try reflexivity.
  change (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataSize
      (L.LeanCodegen_CompCert_V318_Clight_InitData_space n))
    with (L.Max_max_inst1 L.Int L.Int_instMax n LIntZero).
  rewrite Z_of_lean_max. reflexivity.
Qed.

(** [Global.initDataListSize] is [init_data_list_size]. *)
Lemma initDataListSize_match l :
  Z_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataListSize l) =
  init_data_list_size (list_of_lean init_data_of_lean l).
Proof.
  induction l as [|d rest IH]; [reflexivity|].
  change (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataListSize (L.List_cons_inst1 _ d rest))
    with (L.HAdd_hAdd_inst7 L.Int L.Int L.Int (L.instHAdd_inst1 L.Int L.Int_instAdd)
            (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataSize d)
            (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataListSize rest)).
  rewrite Z_of_lean_add, initDataSize_match, IH. reflexivity.
Qed.

(** [Global.storeInitDataList] and [Genv.store_init_data_list]: on related
    states and agreeing symbol tables, both fail or both give related states,
    at every block, offset and initializer list. *)
Theorem storeInitDataList_match {F V : Type} env (ge : Genv.t F V) b l : forall s m o,
  mem_match s m -> env_symbols_match env ge ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Global_storeInitDataList env b s o l)
    (Genv.store_init_data_list ge m (positive_of_lean b) (Z_of_lean o) (list_of_lean init_data_of_lean l)).
Proof.
  induction l as [|d rest IH]; intros s m o M Sym; [exact M|].
  change (L.LeanCodegen_CompCert_V318_Concrete_Global_storeInitDataList env b s o (L.List_cons_inst1 _ d rest))
    with (match L.LeanCodegen_CompCert_V318_Concrete_Global_storeInitData env s b o d with
          | L.Option_none_inst1 _ => L.Option_none_inst1 LState
          | L.Option_some_inst1 _ st =>
              L.LeanCodegen_CompCert_V318_Concrete_Global_storeInitDataList env b st
                (L.HAdd_hAdd_inst7 L.Int L.Int L.Int (L.instHAdd_inst1 L.Int L.Int_instAdd) o
                   (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataSize d)) rest
          end).
  cbn [list_of_lean Genv.store_init_data_list].
  pose proof (storeInitData_match env ge s m b o d M Sym) as S.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Global_storeInitData env s b o d) as [|st];
    destruct (Genv.store_init_data ge m _ _ _) as [m'|]; cbn [option_match] in S |- *;
    try contradiction; [exact I|].
  rewrite <- initDataSize_match, <- Z_of_lean_add. exact (IH st m' _ S Sym).
Qed.

(** [Global.globalPermission] is [Genv.perm_globvar]. *)
Lemma globalPermission_match gv :
  perm_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Global_globalPermission gv) =
  Genv.perm_globvar (globvar_of_lean gv).
Proof. destruct gv as [info inits ro vol]. destruct ro, vol; reflexivity. Qed.

(** Sequencing two related optional steps: if the first steps are related and
    the second steps are related on related results, the composites are. *)
Lemma option_match_bind {A B C D : Type} (R : A -> B -> Prop) (R' : C -> D -> Prop)
    (x : L.Option_inst1 A) (y : option B) (f : A -> L.Option_inst1 C) (g : B -> option D) :
  option_match R x y -> (forall a b, R a b -> option_match R' (f a) (g b)) ->
  option_match R'
    (match x with L.Option_none_inst1 _ => L.Option_none_inst1 C | L.Option_some_inst1 _ a => f a end)
    (match y with None => None | Some b => g b end).
Proof. destruct x as [|a], y as [b|]; cbn [option_match]; try contradiction; auto. Qed.

(** * Initial memory: the globals *)

(** [Global.allocateGlobal] and [Genv.alloc_global]: on related states and
    agreeing symbol tables, both fail or both give related states, for every
    global definition. *)
Theorem allocateGlobal_match env (ge : Genv.t fundef type) s m e :
  mem_match s m -> env_symbols_match env ge ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Global_allocateGlobal env s e)
    (Genv.alloc_global ge m (entry_of_lean e)).
Proof.
  intros M Sym. destruct e as [id [f|gv]].
  - lazymatch goal with |- context [L.LeanCodegen_CompCert_V318_Concrete_Global_allocateGlobal env s ?e] =>
      change (L.LeanCodegen_CompCert_V318_Concrete_Global_allocateGlobal env s e)
        with (match L.LeanCodegen_CompCert_V318_Concrete_Memory_State_allocate s LIntZero LIntOne with
              | L.Prod_mk_inst3 _ _ a blk =>
                  L.LeanCodegen_CompCert_V318_Concrete_Memory_State_dropPermission a blk LIntZero LIntOne
                    L.LeanCodegen_CompCert_V318_Concrete_Memory_Permission_nonempty
              end);
      change (Genv.alloc_global ge m (entry_of_lean e))
        with (let (m1, b1) := Mem.alloc m 0 1 in Mem.drop_perm m1 b1 0 1 Nonempty)
    end.
    destruct (allocate_match s m LIntZero LIntOne M) as (s1 & b & E & M1 & B). rewrite E.
    change (Z_of_lean LIntZero) with 0%Z in M1, B. change (Z_of_lean LIntOne) with 1%Z in M1, B.
    destruct (Mem.alloc m 0 1) as [m1 b1]. cbn [fst snd] in M1, B. subst b1.
    exact (dropPermission_match s1 m1 b LIntZero LIntOne _ M1).
  - lazymatch goal with |- context [L.LeanCodegen_CompCert_V318_Concrete_Global_allocateGlobal env s ?e] =>
      change (L.LeanCodegen_CompCert_V318_Concrete_Global_allocateGlobal env s e)
        with (match L.LeanCodegen_CompCert_V318_Concrete_Memory_State_allocate s LIntZero
                      (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataListSize (L.initializers _ gv)) with
              | L.Prod_mk_inst3 _ _ a blk =>
                  match L.LeanCodegen_CompCert_V318_Concrete_Global_storeZeros a blk LIntZero
                          (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataListSize (L.initializers _ gv)) with
                  | L.Option_none_inst1 _ => L.Option_none_inst1 LState
                  | L.Option_some_inst1 _ z =>
                      match L.LeanCodegen_CompCert_V318_Concrete_Global_storeInitDataList env blk z LIntZero
                              (L.initializers _ gv) with
                      | L.Option_none_inst1 _ => L.Option_none_inst1 LState
                      | L.Option_some_inst1 _ i =>
                          L.LeanCodegen_CompCert_V318_Concrete_Memory_State_dropPermission i blk LIntZero
                            (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataListSize (L.initializers _ gv))
                            (L.LeanCodegen_CompCert_V318_Concrete_Global_globalPermission gv)
                      end
                  end
              end);
      change (Genv.alloc_global ge m (entry_of_lean e))
        with (let (m1, b1) := Mem.alloc m 0 (init_data_list_size (list_of_lean init_data_of_lean (L.initializers _ gv))) in
              match store_zeros m1 b1 0 (init_data_list_size (list_of_lean init_data_of_lean (L.initializers _ gv))) with
              | None => None
              | Some m2 =>
                  match Genv.store_init_data_list ge m2 b1 0 (list_of_lean init_data_of_lean (L.initializers _ gv)) with
                  | None => None
                  | Some m3 =>
                      Mem.drop_perm m3 b1 0 (init_data_list_size (list_of_lean init_data_of_lean (L.initializers _ gv)))
                        (Genv.perm_globvar (globvar_of_lean gv))
                  end
              end)
    end.
    destruct (allocate_match s m LIntZero
      (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataListSize (L.initializers _ gv)) M)
      as (s1 & b & E & M1 & B). rewrite E. cbv beta iota.
    rewrite initDataListSize_match in M1, B. change (Z_of_lean LIntZero) with 0%Z in M1, B.
    destruct (Mem.alloc m 0 _) as [m1 b1]. cbn [fst snd] in M1, B. subst b1.
    pose proof (storeZeros_match s1 m1 b LIntZero
      (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataListSize (L.initializers _ gv)) M1) as Z.
    rewrite initDataListSize_match in Z. change (Z_of_lean LIntZero) with 0%Z in Z.
    refine (option_match_bind _ _ _ _ _ _ Z _). intros z m2 Z2.
    pose proof (storeInitDataList_match env ge b (L.initializers _ gv) z m2 LIntZero Z2 Sym) as Hi.
    change (Z_of_lean LIntZero) with 0%Z in Hi.
    refine (option_match_bind _ _ _ _ _ _ Hi _). intros i m3 Hi3.
    pose proof (dropPermission_match i m3 b LIntZero
      (L.LeanCodegen_CompCert_V318_Concrete_Global_initDataListSize (L.initializers _ gv))
      (L.LeanCodegen_CompCert_V318_Concrete_Global_globalPermission gv) Hi3) as D.
    rewrite initDataListSize_match, globalPermission_match in D. exact D.
Qed.

(** [Global.allocateGlobals] and [Genv.alloc_globals]: on related states and
    agreeing symbol tables, both fail or both give related states, for every
    list of global definitions. *)
Theorem allocateGlobals_match env (ge : Genv.t fundef type) l : forall s m,
  mem_match s m -> env_symbols_match env ge ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Global_allocateGlobals env s l)
    (Genv.alloc_globals ge m (list_of_lean entry_of_lean l)).
Proof.
  induction l as [|e rest IH]; intros s m M Sym; [exact M|].
  change (L.LeanCodegen_CompCert_V318_Concrete_Global_allocateGlobals env s (L.List_cons_inst1 _ e rest))
    with (match L.LeanCodegen_CompCert_V318_Concrete_Global_allocateGlobal env s e with
          | L.Option_none_inst1 _ => L.Option_none_inst1 LState
          | L.Option_some_inst1 _ a => L.LeanCodegen_CompCert_V318_Concrete_Global_allocateGlobals env a rest
          end).
  cbn [list_of_lean Genv.alloc_globals].
  pose proof (allocateGlobal_match env ge s m e M Sym) as A.
  destruct (L.LeanCodegen_CompCert_V318_Concrete_Global_allocateGlobal env s e) as [|a];
    destruct (Genv.alloc_global ge m (entry_of_lean e)) as [m'|]; cbn [option_match] in A |- *;
    try contradiction; [exact I|].
  exact (IH a m' A Sym).
Qed.

(** * Initial memory: the symbol table *)

(** The empty Lean environment and the empty CompCert one have agreeing
    symbol tables. *)
Lemma env_symbols_match_empty {F V : Type} pubs pubs' :
  env_symbols_match (L.LeanCodegen_CompCert_V318_Concrete_Global_empty pubs) (Genv.empty_genv F V pubs').
Proof. intros id. reflexivity. Qed.

(** A Lean global environment and a CompCert one agree: the same symbol
    table and the same next block. *)
Definition env_match {F V : Type}
    (env : L.LeanCodegen_CompCert_V318_Concrete_Global_Environment) (ge : Genv.t F V) : Prop :=
  env_symbols_match env ge /\
  positive_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_nextBlock env) = Genv.genv_next ge.

(** The empty environments agree. *)
Example env_match_empty {F V : Type} pubs pubs' :
  env_match (L.LeanCodegen_CompCert_V318_Concrete_Global_empty pubs) (Genv.empty_genv F V pubs').
Proof. split; [apply env_symbols_match_empty | reflexivity]. Qed.

(** [Environment.add] and [Genv.add_global] preserve [env_match]. *)
Lemma env_add_match env (ge : Genv.t fundef type) e :
  env_match env ge ->
  env_match (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env e)
    (Genv.add_global ge (entry_of_lean e)).
Proof.
  intros [S N]. destruct e as [id d]. split.
  - intros q.
    lazymatch goal with |- L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findSymbol
                             (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env ?e) q = _ =>
      change (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findSymbol
                (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env e) q)
        with (L.ite _ (Lean.eq q id) (L.LeanCodegen_CompCert_V318_Clight_instDecidableEqPositive q id)
                (L.Option_some_inst1 _ (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_nextBlock env))
                (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_findSymbol env q));
      change (Genv.find_symbol (Genv.add_global ge (entry_of_lean e)) (positive_of_lean q))
        with (PTree.get (positive_of_lean q)
                (PTree.set (positive_of_lean id) (Genv.genv_next ge) (Genv.genv_symb ge)))
    end.
    rewrite ite_decide, decide_positive_eq, PTree.gsspec.
    destruct (peq (positive_of_lean q) (positive_of_lean id)); cbn [proj_sumbool].
    + cbn [option_to_lean]. rewrite <- N, positive_to_of. reflexivity.
    + exact (S q).
  - lazymatch goal with |- positive_of_lean (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_nextBlock
                             (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env ?e)) = _ =>
      change (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_nextBlock
                (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env e))
        with (L.LeanCodegen_CompCert_V318_FrontendHelpers_positiveSucc
                (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_nextBlock env))
    end.
    rewrite positive_of_lean_succ, N. reflexivity.
Qed.

(** Folding [Environment.add] and [Genv.add_global] over the same
    definitions preserves [env_match]. *)
Lemma env_add_fold_match l : forall env (ge : Genv.t fundef type),
  env_match env ge ->
  env_match
    (L.List_foldl_inst3 L.LeanCodegen_CompCert_V318_Concrete_Global_Environment
       (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident L.LeanCodegen_CompCert_V318_Clight_GlobDef)
       L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env l)
    (Genv.add_globals ge (list_of_lean entry_of_lean l)).
Proof.
  induction l as [|e rest IH]; intros env ge H; [exact H|].
  change (L.List_foldl_inst3 L.LeanCodegen_CompCert_V318_Concrete_Global_Environment
       (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident L.LeanCodegen_CompCert_V318_Clight_GlobDef)
       L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env (L.List_cons_inst1 _ e rest))
    with (L.List_foldl_inst3 L.LeanCodegen_CompCert_V318_Concrete_Global_Environment
       (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident L.LeanCodegen_CompCert_V318_Clight_GlobDef)
       L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add
       (L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add env e) rest).
  cbn [list_of_lean].
  change (Genv.add_globals ge (entry_of_lean e :: list_of_lean entry_of_lean rest))
    with (Genv.add_globals (Genv.add_global ge (entry_of_lean e)) (list_of_lean entry_of_lean rest)).
  apply IH, env_add_match, H.
Qed.

(** For every input [u] that translates to a Clight program [p], the symbol
    table of [Global.ofProgram u] agrees with the one of [Genv.globalenv p]. *)
Theorem globalenv_symbols_match u p :
  program_of_lean u = OK p ->
  env_symbols_match (L.LeanCodegen_CompCert_V318_Concrete_Global_ofProgram u) (Genv.globalenv p).
Proof.
  intros P. apply make_program_fields in P. destruct P as (_ & D & Pb & _).
  change (Genv.globalenv p)
    with (Genv.add_globals (Genv.empty_genv fundef type (Ctypes.prog_public p)) (Ctypes.prog_defs p)).
  rewrite D, Pb.
  change (L.LeanCodegen_CompCert_V318_Concrete_Global_ofProgram u)
    with (L.List_foldl_inst3 L.LeanCodegen_CompCert_V318_Concrete_Global_Environment
       (L.Prod_inst3 L.LeanCodegen_CompCert_V318_Clight_Ident L.LeanCodegen_CompCert_V318_Clight_GlobDef)
       L.LeanCodegen_CompCert_V318_Concrete_Global_Environment_add
       (L.LeanCodegen_CompCert_V318_Concrete_Global_empty (L.publicNames u)) (L.definitions u)).
  apply env_add_fold_match, env_match_empty.
Qed.

(** The initial memory: for every input [u] that translates to a Clight
    program [p], Lean's [Global.initialMemory u] and CompCert's
    [Genv.init_mem p] both fail or both give related states. *)
Theorem initialMemory_match u p :
  program_of_lean u = OK p ->
  option_match mem_match (L.LeanCodegen_CompCert_V318_Concrete_Global_initialMemory u) (Genv.init_mem p).
Proof.
  intros P. pose proof (globalenv_symbols_match u p P) as Sym.
  apply make_program_fields in P. destruct P as (_ & D & _).
  change (Genv.init_mem p) with (Genv.alloc_globals (Genv.globalenv p) Mem.empty (Ctypes.prog_defs p)).
  rewrite D.
  change (L.LeanCodegen_CompCert_V318_Concrete_Global_initialMemory u)
    with (L.LeanCodegen_CompCert_V318_Concrete_Global_allocateGlobals
            (L.LeanCodegen_CompCert_V318_Concrete_Global_ofProgram u)
            L.LeanCodegen_CompCert_V318_Concrete_Memory_empty (L.definitions u)).
  exact (allocateGlobals_match _ _ _ _ _ empty_match Sym).
Qed.

(** The hypothesis [symbols_match] of EvalExpr.v at CompCert's global
    environment: for every checked program [p] whose input translates to a
    Clight program [cp], and every runtime [r], the model's [findSymbol]
    agrees with [Genv.find_symbol] of [Clight.globalenv cp]. *)
Theorem symbols_match_of_program p r cp :
  program_of_lean (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p) = OK cp ->
  symbols_match p r (Clight.globalenv cp).
Proof.
  intros P id. pose proof (globalenv_symbols_match _ _ P (positive_to_lean id)) as S.
  rewrite positive_of_to in S. exact S.
Qed.

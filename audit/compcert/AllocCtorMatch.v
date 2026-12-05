(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The Lean allocation of [lean_alloc_ctor] and the CompCert contract (premise P)

  The Lean side of a call of [lean_alloc_ctor(tag, num_objs, scalar_sz)] is
  [Runtime.ConstructorAllocationMemory s s' tag objectFields usizeFields scalarBytes]
  (LeanCodegen/Runtime/Concrete/Alloc.lean), the transition of the generated runtime's
  allocation rule [ConstructorRuntimeLayer.Call.allocation]
  (LeanCodegen/Simulation/Concrete/Layers.lean): [State.malloc] of the aligned size, the
  carrier [sizeFieldCarrier] at offset 4, the zeroed last word when the size was rounded up,
  the reference count 1 at offset 0, and the header word [setHeaderTagOther] of the carrier
  read back at offset 4.  The CompCert side is the field [contract_alloc_ctor]
  ([answer_alloc_init ctor_spec], LeanRuntimeContracts.v): [Mem.alloc], the size word, the
  zeroed last word, the reference count and the header word.  The two store lists differ
  (the Lean side writes offset 4 twice), so the connection goes through the final memories,
  not through a syntactic equality of the store lists:
  - [block_bytes_Z], [allocation_bytes_Z]: the Lean block size
    [alignObjectSize (constructorAllocationBytes ...)] is [object_size] of the allocation
    size [lean_ctor_object_size + 8 * num_objs + scalar_sz].
  - [size_carrier_match], [set_header_match]: the Lean carrier and header words are
    [Int.repr] of the block size and [header_word] of the block size, [num_objs] and the tag
    ([Bridge.Access.insertBitfield_match]).
  - [alloc_ctor_fields_match]: the two fields of [ConstructorAllocationMemoryCore] and the
    outcome [m2] of [answer_alloc_init ctor_spec] at the arguments
    [Vint itag :: Vint ino :: Vint iss :: nil], with [Int.unsigned itag], [Int.unsigned ino]
    and [Int.unsigned iss = 8 * usizeFields + scalarBytes] the Lean naturals, from related
    memories ([mem_match]), end in related memories.  The Lean stores are mirrored by CompCert
    stores ([malloc_match], [store_mem_match]), the carrier read back is the one written
    ([load_match_all]), and the mirrored memory is [m2] (HelperAlloc.v
    [lean_order_ctor_stores], through [mem_exact]).
  - [uint32_to_lean_ofNat]: the argument encoding [.int (UInt32.ofNat n)] of the generated
    call gives [Int.unsigned i = n] below [2 ^ 32].
  Scope: every state, every pair of related memories, every tag, field count and scalar size
  (the bounds are those [ctor_spec] admits; outside them the field has no outcome), every
  Lean transition.

  Compiled with compose/run.sh's include flags after Bridge.HelperAlloc,
  before compose/ContractEntry.v. *)

From Stdlib Require Import ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memory Events.
From LeanImport Require Lean.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Value Bridge.Memory.
Require Bridge.ImportStep Bridge.EvalExpr Bridge.Scalar Bridge.Access Bridge.Call.
Require Import Bridge.LeanHeaderConstants.
Require Bridge.LeanRuntimeContracts Bridge.HelperAlloc.

Module L := Bridge.ImportStep.
Import Bridge.EvalExpr.

Local Abbreviation LMem := L.LeanCodegen_CompCert_V318_Concrete_Memory_State.
Local Abbreviation State_nextBlock := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_nextBlock.
Local Abbreviation alignObjectSize := L.LeanCodegen_CompCert_V318_Concrete_Runtime_alignObjectSize.
Local Abbreviation allocationBytes := L.LeanCodegen_CompCert_V318_Concrete_Runtime_constructorAllocationBytes.
Local Abbreviation sizeFieldCarrier := L.LeanCodegen_CompCert_V318_Concrete_Runtime_sizeFieldCarrier.
Local Abbreviation setHeaderTagOther := L.LeanCodegen_CompCert_V318_Concrete_Runtime_setHeaderTagOther.
Local Abbreviation insertBitfield := L.LeanCodegen_CompCert_V318_Concrete_Memory_insertBitfield.
Local Abbreviation blockMemory := L.LeanCodegen_CompCert_V318_Concrete_Runtime_constructorBlockMemory.
Local Abbreviation State_store := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_store.
Local Abbreviation State_load := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_load.
Local Abbreviation Mint32L := L.LeanCodegen_CompCert_V318_Clight_MemoryChunk_int32.
Local Abbreviation Value_int := L.LeanCodegen_CompCert_V318_Concrete_Value_int.
Local Abbreviation Word32_one := L.LeanCodegen_CompCert_V318_Concrete_Word32_one.

(** [Int] literals of the imported terms as [Int.ofNat]. *)
Local Ltac int_literals :=
  repeat match goal with |- context [L.OfNat_ofNat_inst1 L.Int ?k (L.instOfNat ?k)] =>
    change (L.OfNat_ofNat_inst1 L.Int k (L.instOfNat k)) with (L.Int_ofNat k) end.

(** Lean [Nat] literals (unary [Lean.Nat_succ] chains) under [Lean.N_of_Nat] and
    [Z.of_N] as [Z] and [N] literals. *)
Local Ltac succ_numerals :=
  repeat match goal with |- context [Z.of_N (Lean.N_of_Nat ?k)] =>
    let v := eval vm_compute in (Z.of_N (Lean.N_of_Nat k)) in
    lazymatch v with Z0 => idtac | Zpos _ => idtac end;
    change (Z.of_N (Lean.N_of_Nat k)) with v end;
  repeat match goal with |- context [Lean.N_of_Nat ?k] =>
    let v := eval vm_compute in (Lean.N_of_Nat k) in
    lazymatch v with N0 => idtac | Npos _ => idtac end;
    change (Lean.N_of_Nat k) with v end.

(** [align z 8] in the form of Lean's [alignObjectSize]. *)
Lemma align8_eq (z : Z) : 0 <= z ->
  align z 8 = z / 8 * 8 + 8 * (if zeq (z mod 8) 0 then 0 else 1).
Proof.
  intros h. unfold align. pose proof (Z.div_mod z 8 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound z 8 ltac:(lia)) as B.
  destruct (zeq (z mod 8) 0) as [e|n].
  - replace ((z + 8 - 1) / 8) with (z / 8); [lia|].
    apply (Z.div_unique_pos _ _ _ 7); lia.
  - replace ((z + 8 - 1) / 8) with (z / 8 + 1); [lia|].
    apply (Z.div_unique_pos _ _ _ (z mod 8 - 1)); lia.
Qed.

(** Lean's [alignObjectSize] at a natural size is [align _ 8]. *)
Lemma align_object_size_Z (n : Lean.Nat) :
  Z_of_lean (alignObjectSize (L.Int_ofNat n)) = align (Z.of_N (Lean.N_of_Nat n)) 8.
Proof.
  unfold alignObjectSize. int_literals.
  rewrite Z_of_lean_add, !Bridge.Call.Z_of_lean_mul, ite_decide, decide_int_eq, Z_of_lean_emod
    by (succ_numerals; discriminate).
  match goal with |- context [L.HDiv_hDiv_inst7 L.Int L.Int L.Int ?i (L.Int_ofNat n) (L.Int_ofNat ?k)] =>
    change (L.HDiv_hDiv_inst7 L.Int L.Int L.Int i (L.Int_ofNat n) (L.Int_ofNat k)) with
      (L.Int_ofNat (L.HDiv_hDiv_inst7 Lean.Nat Lean.Nat Lean.Nat (L.instHDiv_inst1 Lean.Nat L.Nat_instDiv) n k)) end.
  cbn [Z_of_lean]. rewrite N_of_Nat_hdiv by (succ_numerals; discriminate).
  rewrite N2Z.inj_div. succ_numerals. rewrite align8_eq by lia.
  destruct (zeq (Z.of_N (Lean.N_of_Nat n) mod 8) 0); cbn [proj_sumbool Z_of_lean]; succ_numerals; lia.
Qed.

(** The Lean block size is [object_size] of the allocation size. *)
Lemma block_bytes_Z (no uf sb : Lean.Nat) :
  Z_of_lean (alignObjectSize (allocationBytes no uf sb)) =
  LeanRuntimeContracts.object_size
    (8 + 8 * Z.of_N (Lean.N_of_Nat no) + (8 * Z.of_N (Lean.N_of_Nat uf) + Z.of_N (Lean.N_of_Nat sb))).
Proof.
  unfold allocationBytes. rewrite align_object_size_Z.
  unfold L.LeanCodegen_CompCert_V318_Concrete_Runtime_constructorScalarBytes.
  rewrite !N_of_Nat_hadd, !N_of_Nat_hmul. numerals. unfold LeanRuntimeContracts.object_size.
  f_equal. lia.
Qed.

(** The Lean allocation size. *)
Lemma allocation_bytes_Z (no uf sb : Lean.Nat) :
  Z_of_lean (allocationBytes no uf sb) =
  8 + 8 * Z.of_N (Lean.N_of_Nat no) + (8 * Z.of_N (Lean.N_of_Nat uf) + Z.of_N (Lean.N_of_Nat sb)).
Proof.
  unfold allocationBytes, L.LeanCodegen_CompCert_V318_Concrete_Runtime_constructorScalarBytes.
  cbn [Z_of_lean]. rewrite !N_of_Nat_hadd, !N_of_Nat_hmul. numerals. lia.
Qed.

(** The argument encoding of the generated call: [uint32_to_lean i = UInt32.ofNat n] gives
    [Int.unsigned i = n] below [2 ^ 32]. *)
Lemma uint32_to_lean_ofNat (i : int) (n : Lean.Nat) :
  uint32_to_lean i = L.UInt32_ofNat n -> Z.of_N (Lean.N_of_Nat n) < Int.modulus ->
  Int.unsigned i = Z.of_N (Lean.N_of_Nat n).
Proof.
  intros E B. apply (f_equal uint32_of_lean) in E. rewrite uint32_of_to, uint32_ofNat_match in E.
  subst i. apply Int.unsigned_repr. unfold Int.max_unsigned. lia.
Qed.

(** The carrier of [sizeFieldCarrier] is [Int.repr] of a block size below [2 ^ 16]. *)
Lemma size_carrier_match (bs : L.Int) : 0 <= Z_of_lean bs < 65536 ->
  uint32_of_lean (sizeFieldCarrier bs) = Int.repr (Z_of_lean bs).
Proof.
  intros B. unfold sizeFieldCarrier.
  change (L.OfNat_ofNat_inst1 L.Int Lean.Nat_zero (L.instOfNat Lean.Nat_zero)) with (Z_to_lean 0).
  match goal with |- context [insertBitfield _ (L.OfNat_ofNat_inst1 L.Int ?k ?i)] =>
    change (L.OfNat_ofNat_inst1 L.Int k i) with (Z_to_lean 16) end.
  rewrite Bridge.Access.insertBitfield_match by lia.
  rewrite !uint32_ofNat_match, Z_of_lean_toNat. numerals.
  rewrite Z.max_r by lia. change (Int.repr (Z.of_N 0)) with Int.zero.
  apply Int.same_bits_eq. intros i I. change Int.zwordsize with 32 in I.
  rewrite Int.bits_bitfield_insert by (change Int.zwordsize with 32; lia).
  rewrite Int.bits_zero, !Int.testbit_repr by (change Int.zwordsize with 32; lia).
  replace (i - 0) with i by lia.
  destruct (zle 0 i) as [Z0|]; [|lia]. destruct (zlt i (0 + 16)) as [Z1|G]; cbn [proj_sumbool andb];
    [reflexivity|].
  symmetry. apply (Z.testbit_false _ i); [lia|]. rewrite Z.div_small; [reflexivity|].
  split; [lia|]. apply (Z.lt_le_trans _ (2 ^ 16)); [lia|]. apply Z.pow_le_mono_r; lia.
Qed.

(** The header word of [setHeaderTagOther] at a carrier whose low 16 bits are those of [a]
    is [header_word]. *)
Lemma set_header_match (carrier : L.UInt32) (tag no : Lean.Nat) (a : int) :
  (forall i, 0 <= i < 16 -> Int.testbit (uint32_of_lean carrier) i = Int.testbit a i) ->
  Int.unsigned a < 65536 -> Z.of_N (Lean.N_of_Nat no) < 256 -> Z.of_N (Lean.N_of_Nat tag) < 256 ->
  uint32_of_lean (setHeaderTagOther carrier tag no) =
  LeanRuntimeContracts.header_word (Int.unsigned a) (Z.of_N (Lean.N_of_Nat no)) (Z.of_N (Lean.N_of_Nat tag)).
Proof.
  intros LOW A N T. unfold setHeaderTagOther.
  match goal with |- context [insertBitfield (L.OfNat_ofNat_inst1 L.Int ?k ?i) (L.OfNat_ofNat_inst1 L.Int ?k' ?i') (insertBitfield _ _ _ _)] =>
    change (L.OfNat_ofNat_inst1 L.Int k i) with (Z_to_lean 24); change (L.OfNat_ofNat_inst1 L.Int k' i') with (Z_to_lean 8) end.
  match goal with |- context [insertBitfield (L.OfNat_ofNat_inst1 L.Int ?k ?i) (Z_to_lean 8) carrier] =>
    change (L.OfNat_ofNat_inst1 L.Int k i) with (Z_to_lean 16) end.
  rewrite !Bridge.Access.insertBitfield_match by lia. rewrite !uint32_ofNat_match.
  transitivity (Int.bitfield_insert lean_object_m_other_bit 8
    (Int.bitfield_insert lean_object_m_tag_bit 8 (uint32_of_lean carrier) (Int.repr (Z.of_N (Lean.N_of_Nat tag))))
    (Int.repr (Z.of_N (Lean.N_of_Nat no)))).
  - apply Int.same_bits_eq. intros i I. change Int.zwordsize with 32 in I.
    unfold lean_object_m_other_bit, lean_object_m_tag_bit.
    rewrite !Int.bits_bitfield_insert by (change Int.zwordsize with 32; lia).
    destruct (zle 24 i); destruct (zlt i (24 + 8)); destruct (zle 16 i); destruct (zlt i (16 + 8));
      cbn [proj_sumbool andb]; first [reflexivity | lia].
  - rewrite HelperAlloc.header_word_insert_low with (a := a) by
      (first [exact LOW | exact A | rewrite Int.unsigned_repr by (unfold Int.max_unsigned; cbn; lia); lia]).
    rewrite !Int.unsigned_repr by (unfold Int.max_unsigned; cbn; lia). reflexivity.
Qed.

(** [object_size z] is the multiple of 8 in [[z, z + 7]]. *)
Lemma object_size_range (z : Z) : 0 <= z ->
  z <= LeanRuntimeContracts.object_size z <= z + 7 /\ LeanRuntimeContracts.object_size z mod 8 = 0.
Proof.
  intros h. unfold LeanRuntimeContracts.object_size, lean_object_size_delta.
  rewrite align8_eq by lia. destruct (zeq (z mod 8) 0); Z.div_mod_to_equations; lia.
Qed.

(** [Some] of a pair is injective, without simplifying the components (unlike [injection]). *)
Lemma some_pair_inj {A B : Type} (a c : A) (b d : B) : Some (a, b) = Some (c, d) -> a = c /\ b = d.
Proof. intros h. injection h. auto. Qed.

(** [Some (Vint _)] is injective, without unfolding [Int.repr] (unlike [injection]). *)
Lemma some_vint_inj (a c : int) : Some (Vint a) = Some (Vint c) -> a = c.
Proof. intros h. injection h. auto. Qed.

(** A successful [Option.bind]. *)
Lemma bind_some {A B : Type} (o : L.Option_inst1 A) (f : A -> L.Option_inst1 B) (y : B) :
  L.Option_bind_inst3 A B o f = L.Option_some_inst1 _ y ->
  exists x, o = L.Option_some_inst1 _ x /\ f x = L.Option_some_inst1 _ y.
Proof. destruct o as [|x]; cbn; intros h; [discriminate h | exists x; split; [reflexivity | exact h]]. Qed.

(** [Z_of_lean] of the closed [Int] terms (the literals) in [H] as [Z] literals. *)
Local Ltac z_literals_in H :=
  repeat match type of H with context [Z_of_lean ?k] =>
    let v := eval vm_compute in (Z_of_lean k) in
    lazymatch v with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end;
    change (Z_of_lean k) with v in H end.

(** The CompCert store that mirrors the Lean store [H] at the related memory [M]
    ([store_mem_match]), as the store [S] into the memory [mn] and the relation [R] after it. *)
Local Ltac mirror H M S R mn :=
  lazymatch type of H with
  | L.LeanCodegen_CompCert_V318_Concrete_Memory_State_store ?s ?c ?b ?o ?v = L.Option_some_inst1 _ ?s2 =>
      let R0 := fresh in
      pose proof (store_mem_match s _ c b o v M) as R0; rewrite H in R0;
      cbn [chunk_of_lean val_of_lean] in R0;
      lazymatch type of R0 with option_match _ _ (Mem.store ?ch ?m ?bb ?oo ?vv) =>
        destruct (Mem.store ch m bb oo vv) as [mn|] eqn:S; cbn [option_match] in R0;
        [rename R0 into R | contradiction R0] end;
      z_literals_in S
  end.

(** The memory transition of a call of [lean_alloc_ctor], field by field
    ([ConstructorAllocationMemoryCore]'s [referenceCountStore] and [packedHeaderStore], at the
    intermediate memory [rcm] and the carrier [carrier] read back), and the outcome [m2] of
    [contract_alloc_ctor] ([answer_alloc_init ctor_spec]) at the arguments
    [Vint itag :: Vint ino :: Vint iss :: nil] whose unsigned values are [tag], [objectFields]
    and [constructorScalarBytes usizeFields scalarBytes = 8 * usizeFields + scalarBytes], from
    related memories [s] and [m], end in related memories.  Every state, every pair of related
    memories, every argument triple (outside the bounds of [ctor_spec] the field has no
    outcome), every Lean outcome.  The proof goes through the final memories: the CompCert
    stores that mirror the Lean ones ([malloc_match], [store_mem_match], [load_match_all]) end
    in [m2] (HelperAlloc.v [lean_order_ctor_stores]).  Stated without the structure
    [ConstructorAllocationMemoryCore], whose import carries an unsafe-hierarchy flag. *)
Theorem alloc_ctor_fields_match (s s' rcm : LMem) (carrier : L.UInt32) (tag no uf sb : Lean.Nat)
    (itag ino iss : int) (m m2 : mem) :
  Int.unsigned itag = Z.of_N (Lean.N_of_Nat tag) ->
  Int.unsigned ino = Z.of_N (Lean.N_of_Nat no) ->
  Int.unsigned iss = 8 * Z.of_N (Lean.N_of_Nat uf) + Z.of_N (Lean.N_of_Nat sb) ->
  L.Option_bind_inst3 LMem LMem (blockMemory s (allocationBytes no uf sb))
    (fun bm => State_store bm Mint32L (State_nextBlock s) (Z_to_lean 0) (Value_int Word32_one)) =
    L.Option_some_inst1 _ rcm ->
  State_load rcm Mint32L (State_nextBlock s) (Z_to_lean 4) = L.Option_some_inst1 _ (Value_int carrier) ->
  State_store rcm Mint32L (State_nextBlock s) (Z_to_lean 4) (Value_int (setHeaderTagOther carrier tag no)) =
    L.Option_some_inst1 _ s' ->
  mem_match s m ->
  LeanRuntimeContracts.answer_alloc_init LeanRuntimeContracts.ctor_spec
    (Vint itag :: Vint ino :: Vint iss :: nil) m = Some (E0, Vptr (Mem.nextblock m) Ptrofs.zero, m2) ->
  mem_match s' m2.
Proof.
  intros Ht Hn Hs R1 Ld Sh M ANS.
  apply LeanRuntimeContracts.answer_alloc_init_inv in ANS.
  destruct ANS as (sz & l & m1 & b & SP & AL & SL & _ & _).
  unfold LeanRuntimeContracts.ctor_spec in SP. cbv beta iota zeta in SP.
  destruct (Z.leb (Int.unsigned itag) lean_max_ctor_tag && Z.ltb (Int.unsigned ino) lean_max_ctor_fields
            && Z.ltb (Int.unsigned iss) lean_max_ctor_scalars_size) eqn:BD; [|discriminate SP].
  destruct (some_pair_inj _ _ _ _ SP) as [<- <-]. clear SP.
  apply andb_prop in BD as [BD BS]. apply andb_prop in BD as [BT BN].
  apply Z.leb_le in BT. apply Z.ltb_lt in BN, BS.
  unfold lean_max_ctor_tag, lean_max_ctor_fields, lean_max_ctor_scalars_size in BT, BN, BS.
  unfold LeanRuntimeContracts.object_stores, LeanRuntimeContracts.padding_stores,
    LeanRuntimeContracts.header_stores in SL.
  set (S := lean_ctor_object_size + 8 * Int.unsigned ino + Int.unsigned iss) in *.
  assert (ES : 8 + 8 * Z.of_N (Lean.N_of_Nat no) + (8 * Z.of_N (Lean.N_of_Nat uf) + Z.of_N (Lean.N_of_Nat sb)) = S)
    by (unfold S, lean_ctor_object_size; lia).
  assert (RS : 8 <= S <= 3071) by (unfold S, lean_ctor_object_size; pose proof (Int.unsigned_range ino); pose proof (Int.unsigned_range iss); lia).
  destruct (object_size_range S ltac:(lia)) as [RO MO].
  set (OS := LeanRuntimeContracts.object_size S) in *.
  assert (EB : Z_of_lean (alignObjectSize (allocationBytes no uf sb)) = OS)
    by (rewrite block_bytes_Z, ES; reflexivity).
  clearbody OS S.
  assert (MU : 4096 <= Ptrofs.max_unsigned) by (vm_compute; intros h; discriminate h).
  assert (IMU : Int.max_unsigned = 4294967295) by reflexivity.
  rewrite Ptrofs.unsigned_repr in AL by lia.
  pose proof (Mem.alloc_result _ _ _ _ _ AL) as Eb. pose proof M as (Hnb & _).
  rewrite <- Hnb in Eb. subst b.
  (* The Lean transition. *)
  apply bind_some in R1 as (bm & CB & RC).
  unfold blockMemory in CB. cbv zeta in CB.
  apply bind_some in CB as (sized & CB & PD).
  apply bind_some in CB as (a1 & ML & ST1).
  (* The malloc. *)
  pose proof (Bridge.Access.malloc_match s m (alignObjectSize (allocationBytes no uf sb)) M) as MM.
  rewrite ML, EB, AL in MM. cbn [fst snd] in MM.
  destruct (Mem.store Mptr m1 (positive_of_lean (State_nextBlock s)) (- size_chunk Mptr)
    (Vptrofs (Ptrofs.repr OS))) as [ma1|] eqn:S1; cbn [option_match] in MM; [|contradiction MM].
  (* The carrier at 4. *)
  mirror ST1 MM S2 M2 ma2.
  rewrite size_carrier_match, EB in S2 by lia.
  (* The padding. *)
  rewrite ite_decide, decide_lt, allocation_bytes_Z, EB, ES in PD.
  revert SL PD. destruct (Z.ltb S OS) eqn:Pd; intros SL PD.
  - assert (P16 : 16 <= OS) by (apply Z.ltb_lt in Pd; clear - Pd RS MO; Z.div_mod_to_equations; lia).
    mirror PD M2 S3 M3 ma3. rewrite Z_of_lean_sub, EB in S3. z_literals_in S3.
    mirror RC M3 S4 M4 ma4.
    lazymatch type of Ld with L.LeanCodegen_CompCert_V318_Concrete_Memory_State_load ?r ?c ?bb ?o = _ =>
      pose proof (load_match_all r _ c bb o M4) as LD end. rewrite Ld in LD. cbn [option_of_lean val_of_lean chunk_of_lean] in LD.
    z_literals_in LD.
    rewrite (Mem.load_store_other _ _ _ _ _ _ S4) in LD by (right; right; cbn; lia).
    rewrite (Mem.load_store_other _ _ _ _ _ _ S3) in LD by (right; left; cbn; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ S2) in LD. cbn [Val.load_result] in LD.
    apply some_vint_inj in LD as LC.
    mirror Sh M4 S5 M5 ma5.
    rewrite (set_header_match carrier tag no (Int.repr OS)) in S5 by
      (first [ intros ? ?; rewrite LC; reflexivity | rewrite Int.unsigned_repr by lia; lia | lia ]).
    rewrite Int.unsigned_repr, <- Hn, <- Ht in S5 by lia.
    pose proof (HelperAlloc.lean_order_ctor_stores _ _ _ OS true _ _ _ _ _ _ _ S1 S2 S3 S4 S5
      ltac:(intros _; exact P16)) as F.
    assert (E : Some m2 = Some ma5) by (rewrite <- SL, <- F; reflexivity).
    injection E as <-. exact M5.
  - injection PD as <-.
    mirror RC M2 S4 M4 ma3.
    lazymatch type of Ld with L.LeanCodegen_CompCert_V318_Concrete_Memory_State_load ?r ?c ?bb ?o = _ =>
      pose proof (load_match_all r _ c bb o M4) as LD end. rewrite Ld in LD. cbn [option_of_lean val_of_lean chunk_of_lean] in LD.
    z_literals_in LD.
    rewrite (Mem.load_store_other _ _ _ _ _ _ S4) in LD by (right; right; cbn; lia).
    rewrite (Mem.load_store_same _ _ _ _ _ _ S2) in LD. cbn [Val.load_result] in LD.
    apply some_vint_inj in LD as LC.
    mirror Sh M4 S5 M5 ma4.
    rewrite (set_header_match carrier tag no (Int.repr OS)) in S5 by
      (first [ intros ? ?; rewrite LC; reflexivity | rewrite Int.unsigned_repr by lia; lia | lia ]).
    rewrite Int.unsigned_repr, <- Hn, <- Ht in S5 by lia.
    pose proof (HelperAlloc.lean_order_ctor_stores _ _ _ OS false _ _ _ _ _ _ _ S1 S2 eq_refl S4 S5
      ltac:(intros h; discriminate h)) as F.
    assert (E : Some m2 = Some ma4) by (rewrite <- SL, <- F; reflexivity).
    injection E as <-. exact M5.
Qed.

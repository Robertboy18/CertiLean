(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The field read of an object that lean_alloc_ctor returns
  [alloc_set_load]: after [contract_alloc_ctor] ([alloc_init_sem ctor_spec]) on a memory related
  to a Lean state ([mem_match]) and [contract_ctor_set] at field [i] ([ctor_set_out]), the result
  is Lean's next block at offset 0 and its [Mptr] cell at [field_offset i] holds the stored
  value.  [alloc_set_word_read] and [alloc_set_byte_read]: the field entry's read of a boxed
  scalar there, [(uint32_t)( *((uint64_t * )t + k) >> 1)] and
  [(uint32_t)( *(uint64_t * )((char * )t + k) >> 1)] (Bridge.FieldWord), is [Vint x].
  [wrapOf_word_read] and [wrapOf_byte_read]: WrapOf.wrapOf's instances (field 0; word 1, the
  Clight form; byte 8, its C text).  Every allocation [ctor_spec] accepts,
  every field index, every [x], every program and environment; the CompCert side only (the
  Lean-side read is Bridge.Access's [eval_expr_s5_fragment_iff] at [mem_match]).
  [record_table_alloc_ctor] and [record_alloc_ctor_lean]: the Lean side of a call of
  [lean_alloc_ctor] at the contract runtime of HelperAlloc.v's [record_table] is one of
  HelperAccess.v's [ctor_lean] outcomes, Lean memory equal (Leibniz), from a related memory: the
  premise of [HelperAccess.alloc_ctor_call_compcert] at that runtime; [record_alloc_ctor_call]:
  that theorem at that runtime, its runtime premise discharged.
  Compiled with compose/run.sh's include flags after HelperAccess.v, ContractEntry.v and
  FieldWord.v. *)
From Stdlib Require Import ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memory Ctypes Cop Clight Globalenvs Events.
Require Import Bridge.Types Bridge.Stmt Bridge.Value Bridge.EvalExpr Bridge.Memory.
Require Bridge.ImportStep Bridge.HelperBodies Bridge.HelperHeader Bridge.HelperAccess Bridge.HelperAlloc
  Bridge.LeanRuntimeContracts Bridge.LeanHeaderConstants Bridge.External Bridge.ShortPath Bridge.ContractEntry.
Require Import Bridge.FieldWord.

Module L := Bridge.ImportStep.
Local Abbreviation State_nextBlock := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_nextBlock.
Local Abbreviation pulong := (Tpointer (Tlong Unsigned noattr) noattr).

(** [field_offset i] (lean.h's [lean_ctor_obj_cptr(o) + i], byte [8 + 8 i]) is the pointer
    offset [c * k] of a [Tpointer] add whose element size is [c], at every [c] and [k] with
    [c * signed k = 8 + 8 i]: word [1 + i] of a [uint64_t *] ([c = 8]) or byte [8 + 8 i] of a
    [char *] ([c = 1]). *)
Lemma field_offset_mul (i k : int) (c : Z) : 0 <= c <= Ptrofs.max_unsigned ->
  c * Int.signed k = 8 + 8 * Int.unsigned i ->
  LeanRuntimeContracts.field_offset i = Ptrofs.mul (Ptrofs.repr c) (Ptrofs.of_ints k).
Proof.
  intros R E. unfold LeanRuntimeContracts.field_offset, Ptrofs.of_ints, Ptrofs.mul.
  unfold LeanHeaderConstants.lean_ctor_object_m_objs_offset.
  rewrite (Ptrofs.unsigned_repr c R). apply Ptrofs.eqm_samerepr.
  rewrite <- E. apply Ptrofs.eqm_mult; [apply Ptrofs.eqm_refl | apply Ptrofs.eqm_unsigned_repr].
Qed.

(** The object that [lean_alloc_ctor] returns ([contract_alloc_ctor], [alloc_init_sem ctor_spec])
    on a state related to Lean's ([mem_match]), after [lean_ctor_set] stores [w] at field [i]: the pointer is Lean's next block at offset 0, and
    the [Mptr] cell at [field_offset i] holds [w].  Every allocation [ctor_spec] accepts, every
    field index, every stored value. *)
Theorem alloc_set_load: forall (se: Senv.t) s m vargs t v m1 i w t' u m2,
  mem_match s m -> LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m1 ->
  HelperBodies.ctor_set_out (v :: Vint i :: w :: nil) m1 t' u m2 ->
  v = Vptr (positive_of_lean (State_nextBlock s)) Ptrofs.zero /\
  Mem.loadv Mptr m2 (Vptr (positive_of_lean (State_nextBlock s)) (LeanRuntimeContracts.field_offset i)) = Some w.
Proof.
  intros se s m vargs t v m1 i w t' u m2 M A S.
  destruct (HelperAccess.alloc_ctor_state se s m vargs t v m1 M A) as (_ & _ & _ & _ & _ & V & _).
  subst v. split; [reflexivity|].
  rewrite <- (Ptrofs.add_zero_l (LeanRuntimeContracts.field_offset i)).
  exact (HelperHeader.ctor_set_load _ _ _ _ _ _ _ _ S).
Qed.

(** The field entry's read [(uint32_t)( *((uint64_t * )t + k) >> 1)] of that object, with the
    boxed scalar of [x] stored at field [i] and [8 k = 8 + 8 i], is [Vint x]. *)
Corollary alloc_set_word_read: forall (se: Senv.t) s m vargs t v m1 i x t' u m2 ge e le tmp ty k,
  mem_match s m -> LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m1 ->
  HelperBodies.ctor_set_out (v :: Vint i :: Vlong (Int64.repr (2 * Int.unsigned x + 1)) :: nil) m1 t' u m2 ->
  le ! tmp = Some v -> classify_cast ty pulong = cast_case_pointer -> 8 * Int.signed k = 8 + 8 * Int.unsigned i ->
  eval_expr ge e le m2 (unbox_word (word_addr tmp ty k)) (Vint x).
Proof.
  intros se s m vargs t v m1 i x t' u m2 ge e le tmp ty k M A S T C K.
  destruct (alloc_set_load se s m vargs t v m1 i _ t' u m2 M A S) as (-> & L).
  eapply field_word_eval; [exact T | exact C |].
  assert (P: Ptrofs.max_unsigned = 18446744073709551615) by reflexivity.
  rewrite Ptrofs.add_zero_l, <- (field_offset_mul i k 8) by (exact K || lia).
  exact L.
Qed.

(** The same read through a [char *] ([(uint32_t)( *(uint64_t * )((char * )t + k) >> 1)], the C
    text of the field entry) with [k = 8 + 8 i], at either [char] signedness. *)
Corollary alloc_set_byte_read: forall (se: Senv.t) s m vargs t v m1 i x t' u m2 ge e le tmp ty sg k,
  mem_match s m -> LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m1 ->
  HelperBodies.ctor_set_out (v :: Vint i :: Vlong (Int64.repr (2 * Int.unsigned x + 1)) :: nil) m1 t' u m2 ->
  le ! tmp = Some v -> classify_cast ty (Tpointer (Tint I8 sg noattr) noattr) = cast_case_pointer ->
  Int.signed k = 8 + 8 * Int.unsigned i ->
  eval_expr ge e le m2 (unbox_word (byte_addr tmp ty sg k)) (Vint x).
Proof.
  intros se s m vargs t v m1 i x t' u m2 ge e le tmp ty sg k M A S T C K.
  destruct (alloc_set_load se s m vargs t v m1 i _ t' u m2 M A S) as (-> & L).
  eapply field_byte_eval; [exact T | exact C |].
  assert (P: Ptrofs.max_unsigned = 18446744073709551615) by reflexivity.
  rewrite Ptrofs.add_zero_l, <- (field_offset_mul i k 1) by (exact K || lia).
  exact L.
Qed.

(** The instance of WrapOf.wrapOf's C0 wrapper: field 0, word 1 (its Clight form)
    or byte 8 (its C text). *)
Corollary wrapOf_word_read: forall (se: Senv.t) s m vargs t v m1 x t' u m2 ge e le tmp ty,
  mem_match s m -> LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m1 ->
  HelperBodies.ctor_set_out (v :: Vint Int.zero :: Vlong (Int64.repr (2 * Int.unsigned x + 1)) :: nil) m1 t' u m2 ->
  le ! tmp = Some v -> classify_cast ty pulong = cast_case_pointer ->
  eval_expr ge e le m2 (unbox_word (word_addr tmp ty (Int.repr 1))) (Vint x).
Proof. intros. eapply alloc_set_word_read; eauto; reflexivity. Qed.
Corollary wrapOf_byte_read: forall (se: Senv.t) s m vargs t v m1 x t' u m2 ge e le tmp ty sg,
  mem_match s m -> LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m1 ->
  HelperBodies.ctor_set_out (v :: Vint Int.zero :: Vlong (Int64.repr (2 * Int.unsigned x + 1)) :: nil) m1 t' u m2 ->
  le ! tmp = Some v -> classify_cast ty (Tpointer (Tint I8 sg noattr) noattr) = cast_case_pointer ->
  eval_expr ge e le m2 (unbox_word (byte_addr tmp ty sg (Int.repr 8))) (Vint x).
Proof. intros. eapply alloc_set_byte_read; eauto; reflexivity. Qed.

(** [lean_alloc_ctor] in [record_table] (HelperAlloc.v) is [contract_alloc_ctor]'s field: an
    outcome of the table at the name is an outcome of [alloc_init_sem ctor_spec], at every
    signature (the oracle answers only at [sig_alloc_ctor]; the helper table has no entry at the
    name).  Every initializer list, helper relation, external semantics and environment. *)
Lemma record_table_alloc_ctor inits init_run mark_run io_error sem sg se vargs m t v m' :
  Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem "lean_alloc_ctor"%string sg se
    vargs m t v m' ->
  LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m'.
Proof.
  intros [A|A].
  - unfold Bridge.HelperAlloc.answer_out, LeanRuntimeContracts.contract_answer,
      LeanRuntimeContracts.uint_answer in A.
    cbn - [LeanRuntimeContracts.answer_alloc_init LeanRuntimeContracts.ctor_spec] in A.
    destruct (signature_eq sg LeanRuntimeContracts.sig_alloc_ctor); [|discriminate].
    apply LeanRuntimeContracts.answer_alloc_init_inv in A as (sz & l & m1 & b & S & AL & ST & -> & ->).
    eapply LeanRuntimeContracts.alloc_init_sem_intro; eassumption.
  - unfold Bridge.HelperAlloc.helper_record_table, Bridge.HelperAlloc.table_entry in A. cbn in A. destruct A.
Qed.

(** The Lean side of a call of [lean_alloc_ctor] at the contract runtime of [record_table]
    (ContractEntry.v), from a Lean memory related to a CompCert one: the trace is the empty one
    and the outcome is one of [HelperAccess.ctor_lean] ([State.malloc], then the field's stores),
    with Leibniz equality of the final Lean memory ([External.mem_match_unique]).  This is the
    premise of [HelperAccess.alloc_ctor_call_compcert] at this runtime, with the relation
    [mem_match s m] that its proof has at hand.  Every external [n] of that name and every
    signature [sg] (the table has no outcome at another one), initializer list, helper
    relation, external semantics and environment. *)
Theorem record_alloc_ctor_lean: forall inits init_run mark_run io_error sem se n sg vargs s m E v s',
  string_of_lean n = "lean_alloc_ctor"%string -> mem_match s m ->
  Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall
    (Bridge.ContractEntry.contract_runtime (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) se)
    (L.LeanCodegen_CompCert_V318_Clight_ExternalFunction_external n sg) (list_to_lean val_to_lean vargs) s E v s') ->
  E = L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_emptyTrace
    (Bridge.ContractEntry.contract_runtime (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) se) /\
  HelperAccess.ctor_lean vargs s (val_of_lean v) s'.
Proof.
  intros inits init_run mark_run io_error sem se n sg vargs s m E v s' Hn M [X].
  destruct (Bridge.ShortPath.box_squash _ (box _ X) m vargs M eq_refl) as (vres & m' & Tb & -> & M').
  unfold Bridge.ContractEntry.table_at in Tb. cbn [ef_of_lean] in Tb. rewrite Hn in Tb.
  destruct (proj1 (HelperAccess.alloc_ctor_match se s m vargs M) _ _ _ (record_table_alloc_ctor _ _ _ _ _ _ _ _ _ _ _ _ Tb))
    as (_ & s'' & C & M'').
  rewrite (Bridge.External.mem_match_unique s' s'' m' M' M''), val_of_to.
  split; [destruct E; reflexivity | exact C].
Qed.

(** The bridge step at [lean_alloc_ctor] ([External.external_call_compcert]) at one runtime,
    ContractEntry's contract runtime of HelperAlloc.v's [record_table]: every call of the
    external [n], [sg] of that name and signature from a Lean memory related to a CompCert one
    is a call of CompCert's [external_functions_sem] with a related final memory.
    [HelperAccess.alloc_ctor_call_compcert] with its runtime premise discharged by
    [record_alloc_ctor_lean].  Covers every argument list [ctor_spec] accepts (at the others the
    call has no outcome), every initializer list, helper relation and external semantics of the
    table, every environment [se] of the runtime and [ge] of the call, and every trace relation
    that relates the empty traces; the premise that stays is the record [LeanRuntimeContracts]
    of [external_functions_sem]. *)
Theorem record_alloc_ctor_call: forall inits init_run mark_run io_error sem se (ge: Clight.genv) tr n sg,
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  string_of_lean n = "lean_alloc_ctor"%string ->
  signature_of_lean sg = LeanRuntimeContracts.sig_alloc_ctor ->
  tr (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_emptyTrace
    (Bridge.ContractEntry.contract_runtime (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) se)) E0 ->
  Bridge.External.external_call_compcert
    (Bridge.ContractEntry.contract_runtime (Bridge.HelperAlloc.record_table inits init_run mark_run io_error sem) se)
    ge tr (L.LeanCodegen_CompCert_V318_Clight_ExternalFunction_external n sg).
Proof.
  intros inits init_run mark_run io_error sem se ge tr n sg C Hn Hs.
  apply (HelperAccess.alloc_ctor_call_compcert _ ge tr n sg C Hn Hs).
  intros vargs s m E v s' M X. exact (record_alloc_ctor_lean inits init_run mark_run io_error sem se n sg vargs s m E v s' Hn M X).
Qed.

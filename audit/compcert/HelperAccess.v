(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The allocation contracts on the Lean side's memory

  The allocation and free outcome relations of audit/compcert/HelperBodies.v and HelperAlloc.v
  start with CompCert's [extcall_malloc_sem] and are [extcall_free_sem] (HelperHeader.v:
  [ctor_alloc_malloc_sem], [core_malloc_sem], [alloc_big_malloc_sem],
  [header_alloc_malloc_sem], [free_out_free_sem]); Bridge.Access relates those two steps to
  the Lean side's [State.malloc] and [State.mallocFree] ([malloc_sem_match],
  [free_sem_match]).  This file composes them, on states related by [mem_match]:
  - [free_out_state]: an outcome of [free_out] (the outcome of [contract_dec_ref] and
    [contract_dec_ref_cold]) at a Lean block is [State.mallocFree] there.
  - [alloc_ctor_state]: an outcome of the field [contract_alloc_ctor]
    ([alloc_init_sem ctor_spec], which lean.h's body meets with the same final memory:
    HelperAlloc.v [alloc_ctor_out_exact], HelperCtor.v [alloc_ctor_field_iff]) is
    [State.malloc] at the Lean block [nextBlock s], followed by the field's header and
    padding stores ([store_list]) as CompCert stores.
  - [lean_stores], [lean_stores_match]: the Lean side of [store_list] ([State.store] of each
    store at the image chunk, offset and value); on related states both fail or both give
    related states, at every store list and block.
  - [ctor_lean], [alloc_ctor_match]: the Lean side of the field, [State.malloc] at the
    field's size and then [lean_stores] of its header and padding stores at the new block;
    both directions: every outcome of the field is one of [ctor_lean] with a related final
    memory, and every outcome of [ctor_lean] is one of the field with a related final memory.
  - [alloc_ctor_call_compcert]: the bridge step at [lean_alloc_ctor]
    ([external_call_compcert], Bridge.External): every call of a Lean runtime whose calls of
    [lean_alloc_ctor] from a Lean memory related to a CompCert one are [ctor_lean] with the
    empty trace is a call of CompCert's [external_functions_sem] there, from the record
    [LeanRuntimeContracts] alone.
  Scope: every Lean and CompCert state related by [mem_match], every argument list (at the
  arguments [ctor_spec] rejects the field and [ctor_lean] have no outcome), every block.
  What stays a premise: the contracts on the externals (an allocation always succeeds; the
  size word at [- size_chunk Mptr], which mimalloc does not keep) and [mem_match] of the
  states before the call.

  Compiled with compose/run.sh's include flags (Bridge.Access needs the LeanImport plugin),
  after Bridge.External and Bridge.HelperHeader. *)

From Stdlib Require Import String ZArith.
From compcert Require Import Coqlib Maps Integers Values AST Memory Globalenvs Events.
Require Import Bridge.Types Bridge.Stmt Bridge.Value Bridge.Memory.
Require Bridge.ImportStep Bridge.EvalExpr Bridge.Access Bridge.External Bridge.HelperBodies Bridge.HelperHeader
  Bridge.LeanRuntimeContracts.

Module L := Bridge.ImportStep.

Local Abbreviation LMem := L.LeanCodegen_CompCert_V318_Concrete_Memory_State.
Local Abbreviation LBlock := L.LeanCodegen_CompCert_V318_Concrete_Block.
Local Abbreviation LOption := L.Option_inst1.
Local Abbreviation State_malloc := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_malloc.
Local Abbreviation State_mallocFree := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_mallocFree.
Local Abbreviation State_nextBlock := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_nextBlock.
Local Abbreviation State_store := L.LeanCodegen_CompCert_V318_Concrete_Memory_State_store.

(** [free_out] (the outcome of [contract_dec_ref] and [contract_dec_ref_cold]) at a Lean
    block: [State.mallocFree] succeeds with a state related to the memory after it. *)
Theorem free_out_state: forall s m b t v m',
  mem_match s m ->
  HelperBodies.free_out (Vptr (positive_of_lean b) Ptrofs.zero :: nil) m t v m' ->
  exists s', State_mallocFree s b = L.Option_some_inst1 _ s' /\ mem_match s' m' /\
    t = E0 /\ v = Vundef.
Proof.
  intros s m b t v m' M F. pose (se := Genv.to_senv (Genv.empty_genv unit unit nil)).
  exact (proj1 (Bridge.Access.free_sem_match se s m b M) t v m'
    (HelperHeader.free_out_free_sem se _ _ _ _ _ F)).
Qed.

(** An outcome of [contract_alloc_ctor] ([alloc_init_sem ctor_spec]) on related states:
    the block is the Lean side's next block, the [malloc] step of the field is
    [State.malloc] at every Lean size of the field's size word, and the field's stores
    follow it to the final memory. *)
Theorem alloc_ctor_state: forall (se: Senv.t) s m vargs t v m',
  mem_match s m ->
  LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m' ->
  exists sz l m2,
    LeanRuntimeContracts.ctor_spec vargs = Some (sz, l) /\ t = E0 /\
    v = Vptr (positive_of_lean (State_nextBlock s)) Ptrofs.zero /\
    LeanRuntimeContracts.store_list m2 (positive_of_lean (State_nextBlock s)) l = Some m' /\
    forall size, Z_of_lean size = Ptrofs.unsigned sz ->
      exists s2, State_malloc s size = L.Option_some_inst1 _ s2 /\ mem_match s2 m2.
Proof.
  intros se s m vargs t v m' M H.
  destruct (HelperHeader.ctor_alloc_malloc_sem se _ _ _ _ _ H)
    as (sz & l & b & m2 & S & -> & -> & MS & L3).
  assert (B: b = positive_of_lean (State_nextBlock s)).
  { destruct (Bridge.Access.malloc_sem_inv se sz m _ _ _ MS) as (_ & m1 & b' & A & _ & Ev).
    injection Ev as <-. destruct M as (N & _). rewrite N. exact (Mem.alloc_result _ _ _ _ _ A). }
  subst b. exists sz, l, m2. split; [exact S|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact L3|].
  intros size Z. destruct (proj1 (Bridge.Access.malloc_sem_match se s m size sz M Z) _ _ _ MS)
    as (s2 & E & M2 & _ & _). exists s2. split; [exact E | exact M2].
Qed.

(** The Lean side of [store_list]: [State.store] of each store, at the image of its chunk,
    offset and value, in order, at the Lean block [b]. *)
Fixpoint lean_stores (s: LMem) (b: LBlock) (l: list (memory_chunk * Z * val)) : LOption LMem :=
  match l with
  | nil => L.Option_some_inst1 _ s
  | (c, o, v) :: l' =>
      match State_store s (chunk_to_lean c) b (Z_to_lean o) (val_to_lean v) with
      | L.Option_some_inst1 _ s' => lean_stores s' b l'
      | L.Option_none_inst1 _ => L.Option_none_inst1 _
      end
  end.

(** [lean_stores] and [store_list]: on related states both fail, or both succeed with
    related states, at every store list and block. *)
Theorem lean_stores_match: forall l s m b, mem_match s m ->
  option_match mem_match (lean_stores s b l)
    (LeanRuntimeContracts.store_list m (positive_of_lean b) l).
Proof.
  induction l as [|[[c o] v] l IH]; intros s m b M; [exact M|].
  pose proof (store_mem_match s m (chunk_to_lean c) b (Z_to_lean o) (val_to_lean v) M) as R.
  rewrite chunk_of_to, Z_of_to, val_of_to in R. cbn [lean_stores LeanRuntimeContracts.store_list].
  revert R. destruct (State_store _ _ _ _ _) as [|s'], (Mem.store c m (positive_of_lean b) o v) as [m'|];
    cbn [option_match]; intros R; first [contradiction R | exact I | exact (IH s' m' b R)].
Qed.

(** The Lean side of [contract_alloc_ctor]: [State.malloc] at the field's size, then the
    field's header and padding stores ([lean_stores]) at the new block [nextBlock s]. *)
Definition ctor_lean (vargs: list val) (s: LMem) (v: val) (s': LMem) : Prop :=
  exists sz l s2, LeanRuntimeContracts.ctor_spec vargs = Some (sz, l) /\
    State_malloc s (Z_to_lean (Ptrofs.unsigned sz)) = L.Option_some_inst1 _ s2 /\
    lean_stores s2 (State_nextBlock s) l = L.Option_some_inst1 _ s' /\
    v = Vptr (positive_of_lean (State_nextBlock s)) Ptrofs.zero.

(** [contract_alloc_ctor]'s outcome is [ctor_lean] on related states, in both directions:
    (1) every outcome of the field has the empty trace and is an outcome of [ctor_lean] whose
    final Lean memory is related to the field's final memory; (2) every outcome of
    [ctor_lean] is an outcome of the field with the empty trace and a related final memory.
    Every argument list, symbol environment and pair of related states. *)
Theorem alloc_ctor_match: forall (se: Senv.t) s m vargs, mem_match s m ->
  (forall t v m', LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m' ->
     t = E0 /\ exists s', ctor_lean vargs s v s' /\ mem_match s' m') /\
  (forall v s', ctor_lean vargs s v s' ->
     exists m', LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m E0 v m' /\
       mem_match s' m').
Proof.
  intros se s m vargs M. split.
  - intros t v m' H. destruct (alloc_ctor_state se s m vargs t v m' M H)
      as (sz & l & m2 & S & -> & -> & L3 & F).
    destruct (F _ (Z_of_to _)) as (s2 & E & M2). split; [reflexivity|].
    pose proof (lean_stores_match l s2 m2 (State_nextBlock s) M2) as R. rewrite L3 in R.
    destruct (lean_stores s2 (State_nextBlock s) l) as [|s'] eqn:LS; [contradiction R|].
    exists s'. split; [exists sz, l, s2; auto | exact R].
  - intros v s' (sz & l & s2 & S & E & LS & ->).
    destruct (proj2 (Bridge.Access.malloc_sem_match se s m _ sz M (Z_of_to _)) s2 E) as (m2 & M2 & MS).
    destruct (Bridge.Access.malloc_sem_inv se sz m _ _ _ MS) as (_ & m1 & b & A & St & Ev).
    pose proof (lean_stores_match l s2 m2 (State_nextBlock s) M2) as R. rewrite LS in R.
    destruct (LeanRuntimeContracts.store_list m2 (positive_of_lean (State_nextBlock s)) l)
      as [m'|] eqn:L3; [|contradiction R].
    exists m'. split; [|exact R]. rewrite Ev.
    injection Ev as <-.
    apply LeanRuntimeContracts.alloc_init_sem_intro with (sz := sz) (l := l) (m1 := m1); [exact S | exact A|].
    cbn [LeanRuntimeContracts.object_stores LeanRuntimeContracts.store_list]. rewrite St. exact L3.
Qed.

(** The bridge step at [lean_alloc_ctor] from Lean to CompCert ([external_call_compcert],
    Bridge.External): at a Lean runtime [r] whose calls of [lean_alloc_ctor] (the external
    [n], [sg] of that name and signature) from a Lean memory related to a CompCert one
    ([mem_match], the relation [external_call_compcert] starts from) have the empty trace and
    are outcomes of [ctor_lean], every call is a call of CompCert's [external_functions_sem]
    with a related final memory, from the record [LeanRuntimeContracts] (its field
    [contract_alloc_ctor]).  Every runtime, environment and trace relation that relates the
    empty traces. *)
Theorem alloc_ctor_call_compcert: forall r (ge: Clight.genv) tr n sg,
  LeanRuntimeContracts.LeanRuntimeContracts external_functions_sem ->
  string_of_lean n = "lean_alloc_ctor"%string ->
  signature_of_lean sg = LeanRuntimeContracts.sig_alloc_ctor ->
  (forall vargs (s: LMem) m E v s', mem_match s m ->
     Bridge.EvalExpr.Box (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_externalCall r
       (L.LeanCodegen_CompCert_V318_Clight_ExternalFunction_external n sg)
       (list_to_lean val_to_lean vargs) s E v s') ->
     E = L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_emptyTrace r /\
     ctor_lean vargs s (val_of_lean v) s') ->
  tr (L.LeanCodegen_CompCert_V318_Concrete_Runtime_Interface_emptyTrace r) E0 ->
  Bridge.External.external_call_compcert r ge tr
    (L.LeanCodegen_CompCert_V318_Clight_ExternalFunction_external n sg).
Proof.
  intros r ge tr n sg C Hn Hs Hr Tr vargs s m E v s' M X.
  destruct (Hr _ _ _ _ _ _ M X) as (-> & CL).
  destruct (proj2 (alloc_ctor_match (Genv.to_senv (Clight.genv_genv ge)) s m vargs M) _ _ CL) as (m' & A & M').
  exists E0, (val_of_lean v), m'. split; [|split; [symmetry; apply val_to_of | split; [exact Tr | exact M']]].
  cbn [ef_of_lean external_call]. rewrite Hn, Hs. revert A. generalize (val_of_lean v) as w.
  intros w A. destruct A. eapply LeanRuntimeContracts.contract_alloc_ctor; eassumption.
Qed.

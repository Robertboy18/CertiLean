(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * Contracts of the runtime helpers that lean.h's inline functions call, and a model of them

  The nine functions of this file are
  functions of the Lean 4.35 runtime ([lib/lean/libleanrt.a]).
  Four [LEAN_EXPORT] functions are called by inline functions of the pinned [lean.h]: [lean_dec_ref_cold]
  ([lean.h:718]) from the inline [lean_dec_ref] ([:721]);
  [lean_alloc_small_object_core] ([:502]) from the inline
  [lean_alloc_small_object] ([:509]) and so from [lean_alloc_ctor] under
  [LEAN_MIMALLOC]; [lean_alloc_object] ([:587]) from the inline allocators
  of closures, arrays, scalar arrays and strings ([:960], [:1006], [:1216],
  [:1401]); and [lean_obj_once_cold] ([:3514]) from the inline
  [lean_obj_once] ([:3516]).  Two are called by the emitted C itself, on
  its error paths: [lean_io_result_show_error] ([:3188]), which the
  emitted [main] calls on an error result of the program's [main]
  (LeanCodegen/EmitC/Main.lean), and [lean_internal_panic_unreachable]
  ([:428], [LEAN_NORETURN]), the C of the IR statement [unreachable]
  (LeanCodegen/EmitC/Direct/Body.lean, in [emitBasicBlock]).  Three are the
  externals of the branch of the inline [lean_alloc_small_object] for a size above
  [MI_SMALL_SIZE_MAX] in the pinned
  build ([LEAN_MIMALLOC], include/lean/config.h:10): the [LEAN_EXPORT] function
  [lean_inc_heartbeat] ([:490], called at [:515]), mimalloc's [mi_malloc]
  (include/lean/mimalloc.h:109, called at [:517]; mimalloc.cpp.o of libleanrt.a) and
  the [LEAN_EXPORT] function [lean_internal_panic_out_of_memory] ([:427],
  [LEAN_NORETURN], called at [:518] when [mi_malloc] returns [NULL]).
  For ccomp each is an [EF_external] call,
  given meaning only by CompCert's [Parameter] [external_functions_sem], so
  each contract is a field of the record [LeanRuntimeHelperContracts],
  which a theorem can only take as a premise; no axiom states one.
  HelperBodies.v's [core_field_allows] takes the record (for [alloc_small_meets]); no
  other theorem of audit/bridge takes it yet.

  The theorem of the file about the record holds for every list of module
  initializers whose names differ from those of the runtime functions and
  of the helpers: [helper_contracts_satisfiable], the model [helper_model]
  ([lean_runtime_model] of LeanRuntimeContracts.v with an entry for each
  helper) has CompCert's [extcall_properties] at every name and signature
  and satisfies [LeanRuntimeContracts], [ModuleInitializerContracts] and
  [LeanRuntimeHelperContracts] at [init_run = init_box0],
  [mark_run = mark_scalar] and every [io_error].  So the fields are
  consistent with CompCert's axiom [external_functions_properties] and with
  the other contracts at that [init_run] (no vacuity there).  It does not show that the real
  runtime satisfies the fields, nor consistency at another
  [init_run].  Both disjointness premises hold at every list of names
  that start with [initialize_], Lean's names of module initializers
  ([helpers_disjoint_initializers], and [initializers_disjoint_initializers]
  of LeanRuntimeContracts.v), so [helper_contracts_satisfiable_initializers]
  states the theorem at every such list; EntryHelpers.v instantiates both
  at the initializers [EntryCompose.entry_inits] of the entry program.

  The allocators are stated at CompCert's malloc layout: an object of [sz] bytes is a block with bounds
  [-8, sz) whose word at [-8] holds [sz], as in [extcall_malloc_sem], and
  [contract_dec_ref] frees it with [extcall_free_sem].  The real runtime
  ([LEAN_MIMALLOC]) gives the object the bytes [0, sz) of a mimalloc block
  and keeps no size word at [-8]: that word is the model's bookkeeping, as
  in CompCert's model of [malloc], and a C program that reads it has
  undefined behaviour. *)

From Coq Require Import String List ZArith Bool Lia.
Require Import Coqlib Errors Maps Integers Floats Values AST Memory.
Require Import Events Globalenvs Smallstep Behaviors Ctypes Cop Clight.
Require Import ClightExec LeanHeaderConstants LeanRuntimeContracts.

Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope asttyp_scope.

(** ** A semantics of loads and stores at pointer arguments

  [run_actions args m l] runs the list [l] of checks and stores, each at an
  offset from one of the pointer arguments: a check loads a value and
  fails unless it is the given one, a store stores the given value.  With
  numeric values only, the run commutes with injections and extensions,
  and [actions_sem] (the run, then a load of the result) has CompCert's
  [extcall_properties].  It is the model of [lean_obj_once_cold]. *)

Inductive action : Type :=
  | act_check (chunk: memory_chunk) (arg: nat) (ofs: Z) (v: val)
  | act_store (chunk: memory_chunk) (arg: nat) (ofs: Z) (v: val).

Definition action_value (a: action) : val :=
  match a with act_check _ _ _ v => v | act_store _ _ _ v => v end.

Definition action_ptr (args: list val) (i: nat) (ofs: Z) : val :=
  Val.offset_ptr (nth i args Vundef) (Ptrofs.repr ofs).

Fixpoint run_actions (args: list val) (m: mem) (l: list action) : option mem :=
  match l with
  | nil => Some m
  | act_check chunk i ofs v :: l' =>
      match Mem.loadv chunk m (action_ptr args i ofs) with
      | Some v' => if Val.eq v' v then run_actions args m l' else None
      | None => None
      end
  | act_store chunk i ofs v :: l' =>
      match Mem.storev chunk m (action_ptr args i ofs) v with
      | Some m' => run_actions args m' l'
      | None => None
      end
  end.

Lemma nth_inject: forall j args args' i,
  Val.inject_list j args args' -> Val.inject j (nth i args Vundef) (nth i args' Vundef).
Proof.
  intros j args args' i A. revert i. induction A; intros [|i]; simpl; auto.
Qed.

Lemma nth_lessdef: forall args args' i,
  Val.lessdef_list args args' -> Val.lessdef (nth i args Vundef) (nth i args' Vundef).
Proof.
  intros args args' i A. revert i. induction A; intros [|i]; simpl; auto.
Qed.

Lemma action_ptr_inject: forall j args args' i o,
  Val.inject_list j args args' -> Val.inject j (action_ptr args i o) (action_ptr args' i o).
Proof.
  intros. unfold action_ptr. apply Val.offset_ptr_inject. apply nth_inject; auto.
Qed.

Lemma action_ptr_lessdef: forall args args' i o,
  Val.lessdef_list args args' -> Val.lessdef (action_ptr args i o) (action_ptr args' i o).
Proof.
  intros. unfold action_ptr. pose proof (nth_lessdef _ _ i H) as L.
  inv L; simpl; auto.
Qed.

Lemma run_actions_nextblock: forall args l m m',
  run_actions args m l = Some m' -> Mem.nextblock m' = Mem.nextblock m.
Proof.
  induction l as [|[c i o v|c i o v] l IH]; simpl; intros m m' R.
  - inv R; auto.
  - destruct (Mem.loadv c m (action_ptr args i o)) as [v'|]; try discriminate.
    destruct (Val.eq v' v); try discriminate. eauto.
  - destruct (Mem.storev c m (action_ptr args i o) v) as [m1|] eqn:S; try discriminate.
    destruct (action_ptr args i o) as [| | | | |b ofs]; try (simpl in S; discriminate).
    apply Mem.storev_store in S.
    rewrite (IH _ _ R). eapply Mem.nextblock_store; eauto.
Qed.

Lemma run_actions_perm: forall args l m m' b ofs k p,
  run_actions args m l = Some m' -> Mem.perm m' b ofs k p -> Mem.perm m b ofs k p.
Proof.
  induction l as [|[c i o v|c i o v] l IH]; simpl; intros m m' b' z k p R P.
  - inv R; auto.
  - destruct (Mem.loadv c m (action_ptr args i o)) as [v'|]; try discriminate.
    destruct (Val.eq v' v); try discriminate. eauto.
  - destruct (Mem.storev c m (action_ptr args i o) v) as [m1|] eqn:S; try discriminate.
    destruct (action_ptr args i o) as [| | | | |b ofs]; try (simpl in S; discriminate).
    apply Mem.storev_store in S.
    eapply Mem.perm_store_2; eauto.
Qed.

Lemma run_actions_readonly: forall args l m m',
  run_actions args m l = Some m' -> Mem.unchanged_on (loc_not_writable m) m m'.
Proof.
  induction l as [|[c i o v|c i o v] l IH]; simpl; intros m m' R.
  - inv R. apply Mem.unchanged_on_refl.
  - destruct (Mem.loadv c m (action_ptr args i o)) as [v'|]; try discriminate.
    destruct (Val.eq v' v); try discriminate. eauto.
  - destruct (Mem.storev c m (action_ptr args i o) v) as [m1|] eqn:S; try discriminate.
    destruct (action_ptr args i o) as [| | | | |b ofs]; try (simpl in S; discriminate).
    apply Mem.storev_store in S.
    apply Mem.unchanged_on_trans with m1.
    + eapply Mem.store_unchanged_on; eauto. intros z Z NW. apply NW.
      exploit Mem.store_valid_access_3; eauto. intros [RP _].
      apply Mem.perm_cur_max. apply RP. auto.
    + eapply Mem.unchanged_on_implies; eauto. intros b1 z1 NW _ P. apply NW.
      eapply Mem.perm_store_2; eauto.
Qed.

Lemma run_actions_extends: forall args args' l m1 m2 m1',
  Mem.extends m1 m2 -> Val.lessdef_list args args' ->
  Forall (fun a => numeric (action_value a)) l ->
  run_actions args m1 l = Some m1' ->
  exists m2', run_actions args' m2 l = Some m2' /\ Mem.extends m1' m2' /\
    Mem.unchanged_on (loc_out_of_bounds m1) m2 m2'.
Proof.
  induction l as [|a l IH]; simpl; intros m1 m2 m1' E A N R.
  - inv R. exists m2. split; [reflexivity|]. split; [auto|]. apply Mem.unchanged_on_refl.
  - inv N. destruct a as [c i o v|c i o v]; simpl in *.
    + destruct (Mem.loadv c m1 (action_ptr args i o)) as [v1|] eqn:L; try discriminate.
      destruct (Val.eq v1 v); try discriminate. subst v1.
      exploit (Mem.loadv_extends c m1 m2 (action_ptr args i o) (action_ptr args' i o));
        [exact E | exact L | apply action_ptr_lessdef; exact A |].
      intros (v2 & L2 & V). rewrite (numeric_lessdef _ _ H1 V) in L2. rewrite L2.
      destruct (Val.eq v v); [|congruence]. eauto.
    + pose proof (action_ptr_lessdef args args' i o A) as P.
      destruct (Mem.storev c m1 (action_ptr args i o) v) as [n1|] eqn:S; try discriminate.
      exploit Mem.storev_extends; eauto. intros (n2 & S2 & E2). rewrite S2.
      exploit IH; eauto. intros (m2' & R2 & E3 & U).
      exists m2'. split; [exact R2|]. split; [exact E3|].
      destruct (action_ptr args i o) as [| | | | |b ofs]; try (simpl in S; discriminate).
      assert (AP: action_ptr args' i o = Vptr b ofs) by (inv P; auto).
      rewrite AP in S2. apply Mem.storev_store in S.
      apply Mem.unchanged_on_trans with n2.
      * eapply Mem.storev_unchanged_on; eauto. intros z Z OB. apply OB.
        exploit Mem.store_valid_access_3. exact S. intros [RP _].
        apply Mem.perm_cur_max. apply Mem.perm_implies with Writable; auto with mem.
      * eapply Mem.unchanged_on_implies; eauto. intros b1 z1 OB _ PM. apply OB.
        eapply Mem.perm_store_2; eauto.
Qed.

Lemma run_actions_inject: forall j args args' l m1 m2 m1',
  Mem.inject j m1 m2 -> Val.inject_list j args args' ->
  Forall (fun a => numeric (action_value a)) l ->
  run_actions args m1 l = Some m1' ->
  exists m2', run_actions args' m2 l = Some m2' /\ Mem.inject j m1' m2' /\
    Mem.unchanged_on (loc_unmapped j) m1 m1' /\
    Mem.unchanged_on (loc_out_of_reach j m1) m2 m2'.
Proof.
  induction l as [|a l IH]; simpl; intros m1 m2 m1' I A N R.
  - inv R. exists m2. split; [reflexivity|]. split; [auto|].
    split; apply Mem.unchanged_on_refl.
  - inv N. destruct a as [c i o v|c i o v]; simpl in *.
    + destruct (Mem.loadv c m1 (action_ptr args i o)) as [v1|] eqn:L; try discriminate.
      destruct (Val.eq v1 v); try discriminate. subst v1.
      exploit (Mem.loadv_inject j m1 m2 c (action_ptr args i o) (action_ptr args' i o));
        [exact I | exact L | apply action_ptr_inject; exact A |].
      intros (v2 & L2 & V). rewrite (numeric_inject _ _ _ H1 V) in L2. rewrite L2.
      destruct (Val.eq v v); [|congruence]. eauto.
    + pose proof (action_ptr_inject j args args' i o A) as P.
      destruct (Mem.storev c m1 (action_ptr args i o) v) as [n1|] eqn:S; try discriminate.
      exploit Mem.storev_mapped_inject; eauto. apply numeric_inject_self; auto.
      intros (n2 & S2 & I2). rewrite S2.
      exploit IH; eauto. intros (m2' & R2 & I3 & U1 & U2).
      exists m2'. split; [exact R2|]. split; [exact I3|].
      destruct (action_ptr args i o) as [| | | | |b ofs]; try (simpl in S; discriminate).
      destruct (action_ptr args' i o) as [| | | | |b2 ofs2]; inv P.
      apply Mem.storev_store in S.
      exploit Mem.store_valid_access_3. exact S. intros [RP _].
      assert (AI: Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta)) =
                  Ptrofs.unsigned ofs + delta).
      { eapply (Mem.address_inject j m1 m2); [exact I | | exact H4].
        apply RP. generalize (size_chunk_pos c). lia. }
      split.
      * apply Mem.unchanged_on_trans with n1; auto.
        eapply Mem.store_unchanged_on; eauto. intros z _ U. unfold loc_unmapped in U. congruence.
      * apply Mem.unchanged_on_trans with n2.
        -- eapply Mem.storev_unchanged_on; eauto. rewrite AI.
           intros z Z O. unfold loc_out_of_reach in O.
           eapply O; eauto. apply Mem.perm_cur_max.
           apply Mem.perm_implies with Writable; auto with mem. apply RP. lia.
        -- eapply Mem.unchanged_on_implies; eauto. intros b1 z1 O _.
           unfold loc_out_of_reach in *. intros b0 d0 F PM. eapply O; eauto.
           eapply Mem.perm_store_2; eauto.
Qed.

(** A check after the same prefix of actions cannot load two values. *)
Lemma run_actions_check_conflict: forall args pre m c i o v1 v2 l1 l2 m1 m2,
  run_actions args m (pre ++ act_check c i o v1 :: l1) = Some m1 ->
  run_actions args m (pre ++ act_check c i o v2 :: l2) = Some m2 -> v1 = v2.
Proof.
  induction pre as [|a pre IH]; simpl; intros m c i o v1 v2 l1 l2 m1 m2 R1 R2.
  - destruct (Mem.loadv c m (action_ptr args i o)) as [v|]; try discriminate.
    destruct (Val.eq v v1); try discriminate. destruct (Val.eq v v2); try discriminate.
    congruence.
  - destruct a as [c' i' o' v'|c' i' o' v'].
    + destruct (Mem.loadv c' m (action_ptr args i' o')) as [v|]; try discriminate.
      destruct (Val.eq v v'); try discriminate. eauto.
    + destruct (Mem.storev c' m (action_ptr args i' o') v'); try discriminate. eauto.
Qed.

Section ACTIONS.

Variable prog: list action.
Variable res_arg: nat.
Variable res_ofs: Z.
Hypothesis prog_numeric: Forall (fun a => numeric (action_value a)) prog.

(** The run of [prog], then the load of a pointer-sized result at offset
  [res_ofs] of argument [res_arg]. *)
Inductive actions_sem (ge: Senv.t): list val -> mem -> trace -> val -> mem -> Prop :=
  | actions_sem_intro: forall args m m' v,
      run_actions args m prog = Some m' ->
      Mem.loadv Mptr m' (action_ptr args res_arg res_ofs) = Some v ->
      actions_sem ge args m E0 v m'.

Lemma actions_sem_ok: forall sg, sig_res sg = Xptr -> extcall_properties actions_sem sg.
Proof.
  intros sg RES; constructor; intros.
  (* well typed *)
  - inv H. rewrite RES.
    destruct (action_ptr vargs res_arg res_ofs) as [| | | | |b ofs];
      try (simpl in H1; discriminate).
    apply Mem.loadv_load in H1. apply Mem.load_xtype in H1. unfold Mptr in H1.
    destruct vres; simpl in *; auto; revert H1; destruct Archi.ptr64; simpl; tauto.
  (* symbols preserved *)
  - inv H0. econstructor; eauto.
  (* valid block *)
  - inv H. unfold Mem.valid_block in *. erewrite run_actions_nextblock; eauto.
  (* max perm *)
  - inv H. eapply run_actions_perm; eauto.
  (* readonly *)
  - inv H. eapply unchanged_on_readonly; eauto. eapply run_actions_readonly; eauto.
  (* mem extends *)
  - inv H. exploit run_actions_extends; eauto. intros (m3 & R & E & U).
    exploit (Mem.loadv_extends Mptr m2 m3 (action_ptr vargs res_arg res_ofs)
               (action_ptr vargs' res_arg res_ofs)); [exact E | eauto | apply action_ptr_lessdef; eauto |].
    intros (v' & L & V).
    exists v', m3. split; [econstructor; eauto|]. auto.
  (* mem inject *)
  - inv H0. exploit run_actions_inject; eauto. intros (m3 & R & I & U1 & U2).
    exploit (Mem.loadv_inject f m2 m3 Mptr (action_ptr vargs res_arg res_ofs)
               (action_ptr vargs' res_arg res_ofs)); [exact I | eauto | apply action_ptr_inject; eauto |].
    intros (v' & L & V).
    exists f, v', m3. split; [econstructor; eauto|].
    split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|].
    split; [apply inject_incr_refl|]. red; intros; congruence.
  (* trace length *)
  - inv H; simpl; lia.
  (* receptive *)
  - inv H. inv H0. do 2 eexists. econstructor; eauto.
  (* determ *)
  - inv H. inv H0.
    match goal with
    | R1: run_actions ?a ?m prog = _, R2: run_actions ?a ?m prog = _ |- _ =>
        rewrite R1 in R2; inv R2
    end.
    match goal with
    | L1: Mem.loadv _ ?m ?p = _, L2: Mem.loadv _ ?m ?p = _ |- _ => rewrite L1 in L2; inv L2
    end.
    split. constructor. auto.
Qed.

End ACTIONS.

(** The union of two semantics that never both apply to the same call. *)
Section UNION.

Variables s1 s2: extcall_sem.
Variable sg: signature.
Hypothesis s1_ok: extcall_properties s1 sg.
Hypothesis s2_ok: extcall_properties s2 sg.
Hypothesis exclusive: forall ge args m t1 v1 m1 t2 v2 m2,
  s1 ge args m t1 v1 m1 -> s2 ge args m t2 v2 m2 -> False.

Definition union_sem : extcall_sem := fun ge args m t v m' =>
  s1 ge args m t v m' \/ s2 ge args m t v m'.

Lemma union_sem_ok: extcall_properties union_sem sg.
Proof.
  constructor; unfold union_sem; intros.
  - destruct H; [eapply (ec_well_typed s1_ok) | eapply (ec_well_typed s2_ok)]; eauto.
  - destruct H0; [left; eapply (ec_symbols_preserved s1_ok)
                 | right; eapply (ec_symbols_preserved s2_ok)]; eauto.
  - destruct H; [eapply (ec_valid_block s1_ok) | eapply (ec_valid_block s2_ok)]; eauto.
  - destruct H; [eapply (ec_max_perm s1_ok) | eapply (ec_max_perm s2_ok)]; eauto.
  - destruct H; [eapply (ec_readonly s1_ok) | eapply (ec_readonly s2_ok)]; eauto.
  - destruct H.
    + exploit (ec_mem_extends s1_ok); eauto. intros (v' & m' & A & B).
      exists v', m'. split; [left; exact A | exact B].
    + exploit (ec_mem_extends s2_ok); eauto. intros (v' & m' & A & B).
      exists v', m'. split; [right; exact A | exact B].
  - destruct H0.
    + exploit (ec_mem_inject s1_ok); eauto. intros (f' & v' & m' & A & B).
      exists f', v', m'. split; [left; exact A | exact B].
    + exploit (ec_mem_inject s2_ok); eauto. intros (f' & v' & m' & A & B).
      exists f', v', m'. split; [right; exact A | exact B].
  - destruct H; [eapply (ec_trace_length s1_ok) | eapply (ec_trace_length s2_ok)]; eauto.
  - destruct H.
    + exploit (ec_receptive s1_ok); eauto. intros (v2 & m2 & A). exists v2, m2. left; exact A.
    + exploit (ec_receptive s2_ok); eauto. intros (v2 & m2 & A). exists v2, m2. right; exact A.
  - destruct H as [H|H], H0 as [H0|H0].
    + eapply (ec_determ s1_ok); eauto.
    + exfalso; eapply exclusive; eauto.
    + exfalso; eapply exclusive; eauto.
    + eapply (ec_determ s2_ok); eauto.
Qed.

End UNION.

(** *** Signatures of the helpers, as lean.h declares them *)

(** [lean_alloc_object(size_t sz)] (lean.h:587), and [mi_malloc(size_t size)]
  (include/lean/mimalloc.h:109). *)
Definition sig_alloc_object : signature := [Xlong ---> Xptr].
(** [lean_alloc_small_object_core(unsigned sz)] (lean.h:502). *)
Definition sig_alloc_small_object_core : signature := [Xint ---> Xptr].
(** [lean_obj_once_cold(loc, tok, init)] with [lean_object ** loc],
  [lean_once_cell_t * tok] and the function pointer [init] (lean.h:3514). *)
Definition sig_obj_once_cold : signature := [Xptr; Xptr; Xptr ---> Xptr].

(** *** The allocators, at CompCert's malloc layout (B6) *)

(** [MI_SMALL_SIZE_MAX] of the mimalloc of Lean 4.35: 128 words
  (include/lean/mimalloc.h:122-123). *)
Definition mi_small_size_max : Z := (128 * 8)%Z.

(** The requirement of [lean_alloc_small_object_core] on its argument
  (lean.h:499-500): a positive multiple of [LEAN_OBJECT_SIZE_DELTA] (8,
  lean.h:32) of at most [MI_SMALL_SIZE_MAX].  The inline
  [lean_alloc_small_object] (lean.h:509) calls it only then (lean.h:512-514). *)
Definition small_object_size_ok (n: int) : bool :=
  ((0 <? Int.unsigned n) && (Int.unsigned n mod lean_object_size_delta =? 0)
   && (Int.unsigned n <=? mi_small_size_max))%Z.

(** [lean_alloc_object(sz)] and [mi_malloc(sz)] in the model: a fresh block of [sz] bytes
  whose 32-bit header word (offset 4) is 0.  [contract_alloc_object] asks only for some word
  [h << 16] ([m_cs_sz] 0, [m_other] and [m_tag] some defined bytes), and [contract_mi_malloc]
  for some defined word; the model's word is 0.  The other bytes of the object are those of
  the fresh block, [Undef] here.  The model shows the abstract contracts are consistent (some
  semantics meets them); the 0 is the model's choice, not a property of the runtime (see the
  concrete-runtime paragraphs of the two fields). *)
Definition alloc_object_spec (args: list val) : option (ptrofs * list (memory_chunk * Z * val)) :=
  match args with
  | Vlong n :: nil =>
      Some (Ptrofs.of_int64 n, (Mint32, lean_header_word_offset, Vint Int.zero) :: nil)
  | _ => None
  end.

(** [lean_alloc_small_object_core(sz)]: a fresh block of [sz] bytes whose
  first 8 bytes are 0 and whose [m_cs_sz] (offset 4) is [sz]
  (mimalloc.cpp.o: the fast path stores the 8-byte 0 at offset 0 at
  [22538] and the 16-bit [sz] at offset 4 at [2253f]; the slow path
  [_mi_malloc_generic] pops the block with the same 8-byte 0 store at
  [16e6b], or zeroes the whole block at [17099], and stores [sz] at offset 4
  at [2255f]). *)
Definition alloc_small_object_spec (args: list val)
    : option (ptrofs * list (memory_chunk * Z * val)) :=
  match args with
  | Vint n :: nil =>
      if small_object_size_ok n then
        Some (Ptrofs.of_intu n,
              (Mint64, 0, Vlong Int64.zero) :: (Mint16unsigned, lean_header_word_offset, Vint n) :: nil)
      else None
  | _ => None
  end.

Lemma alloc_object_spec_args: forall args r, alloc_object_spec args = Some r -> Forall numeric args.
Proof.
  unfold alloc_object_spec; intros args r S.
  destruct args as [|[] []]; try discriminate. repeat constructor.
Qed.

Lemma alloc_object_spec_stores: forall args sz l,
  alloc_object_spec args = Some (sz, l) -> stores_numeric l.
Proof.
  unfold alloc_object_spec; intros args sz l S.
  destruct args as [|[] []]; inv S. repeat constructor.
Qed.

Lemma alloc_small_object_spec_args: forall args r,
  alloc_small_object_spec args = Some r -> Forall numeric args.
Proof.
  unfold alloc_small_object_spec; intros args r S.
  destruct args as [|[] []]; try discriminate. repeat constructor.
Qed.

Lemma alloc_small_object_spec_stores: forall args sz l,
  alloc_small_object_spec args = Some (sz, l) -> stores_numeric l.
Proof.
  unfold alloc_small_object_spec; intros args sz l S.
  destruct args as [|[] []]; try discriminate.
  destruct (small_object_size_ok _); inv S. repeat constructor.
Qed.

Lemma alloc_object_ok: forall sg, sig_res sg = Xptr ->
  extcall_properties (alloc_init_sem alloc_object_spec) sg.
Proof.
  intros sg R.
  exact (alloc_init_sem_ok alloc_object_spec alloc_object_spec_args alloc_object_spec_stores sg R).
Qed.

Lemma alloc_small_object_ok: forall sg, sig_res sg = Xptr ->
  extcall_properties (alloc_init_sem alloc_small_object_spec) sg.
Proof.
  intros sg R.
  exact (alloc_init_sem_ok alloc_small_object_spec alloc_small_object_spec_args
           alloc_small_object_spec_stores sg R).
Qed.

(** The model's [lean_alloc_object] and [mi_malloc] at a size of at least [lean_object_size]:
  after the allocation and the size word, the 32-bit header word 0 is stored, and the call
  returns that memory.  Both fields of [helper_model_contracts] use it. *)
Lemma alloc_object_header: forall ge n m m1 b m2,
  lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n)) = (m1, b) ->
  Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 n)) = Some m2 ->
  exists m3, Mem.store Mint32 m2 b lean_header_word_offset (Vint Int.zero) = Some m3 /\
    alloc_init_sem alloc_object_spec ge (Vlong n :: nil) m E0 (Vptr b Ptrofs.zero) m3.
Proof.
  intros ge n m m1 b m2 SZ A S1.
  assert (V: Mem.valid_access m2 Mint32 b lean_header_word_offset Writable).
  { split.
    - intros o R. eapply Mem.perm_store_1; [exact S1|]. eapply Mem.perm_implies.
      + eapply Mem.perm_alloc_2; [exact A|].
        unfold lean_header_word_offset, lean_object_size in *. change (size_chunk Mptr) with 8.
        simpl size_chunk in R. lia.
      + constructor.
    - unfold lean_header_word_offset. simpl align_chunk. exists 1. reflexivity. }
  destruct (Mem.valid_access_store _ _ _ _ (Vint Int.zero) V) as [m3 S2].
  exists m3. split; [exact S2|].
  econstructor; [reflexivity | exact A |].
  cbn [store_list object_stores]. rewrite S1. cbn [store_list]. rewrite S2. reflexivity.
Qed.

(** *** The once cell *)

(** The once cell [tok] at offset 0 of the block [cell] is unlocked in [m]:
  its 32-bit lock word [tok->lock] (offset 4 of [lean_once_cell_t],
  lean.h:3507-3510, after the 32-bit [state] at offset 0) loads 0 and is
  writable.  [LEAN_ONCE_CELL_INITIALIZER] (lean.h:3512) sets both words to 0.
  The Lean side states the same premise as [OnceCellUnlocked]
  (LeanCodegen/Simulation/Concrete/Body/OnceCold.lean). *)
Definition once_cell_unlocked (m: mem) (cell: block) : Prop :=
  Mem.load Mint32 m cell 4 = Some (Vint Int.zero) /\ Mem.valid_access m Mint32 cell 4 Writable.

(** The acquisition of the lock: the lock word (argument 1, offset 4) loads 0,
  then 1 is stored into it. *)
Definition once_acquire : list action :=
  act_check Mint32 1 4 (Vint Int.zero) :: act_store Mint32 1 4 (Vint Int.one) :: nil.

(** The warm path: [state] (offset 0) loads 1, then the release. *)
Definition once_warm_actions : list action :=
  once_acquire ++ act_check Mint32 1 0 (Vint Int.one) :: act_store Mint32 1 4 (Vint Int.zero) :: nil.

(** The cold path for an [init] that returns [value] without a memory
  effect, and a [value] that the mark leaves alone: [state] loads 0, [value]
  goes into [*loc] (argument 0, offset 0), [state] becomes 1, then the
  release. *)
Definition once_cold_actions (value: val) : list action :=
  once_acquire ++ act_check Mint32 1 0 (Vint Int.zero) :: act_store Mptr 0 0 value
  :: act_store Mint32 1 0 (Vint Int.one) :: act_store Mint32 1 4 (Vint Int.zero) :: nil.

(** The model of [lean_obj_once_cold]: the cold path with [lean_box(0)]
  (the word 1) as the value of [init], or the warm path; both return the
  word [*loc] holds at the end. *)
Definition once_model_sem : extcall_sem :=
  union_sem (actions_sem (once_cold_actions (Vlong Int64.one)) 0 0) (actions_sem once_warm_actions 0 0).

Lemma once_model_sem_ok: forall sg, sig_res sg = Xptr -> extcall_properties once_model_sem sg.
Proof.
  intros sg R. unfold once_model_sem. apply union_sem_ok.
  - apply actions_sem_ok; auto. unfold once_cold_actions, once_acquire; simpl.
    repeat constructor.
  - apply actions_sem_ok; auto. unfold once_warm_actions, once_acquire; simpl.
    repeat constructor.
  - intros ge args m t1 v1 m1 t2 v2 m2 S1 S2. inv S1. inv S2.
    unfold once_cold_actions, once_warm_actions in *.
    pose proof (run_actions_check_conflict _ _ _ _ _ _ _ _ _ _ _ _ H H1) as E.
    inv E.
Qed.

(** *** [lean_is_scalar]: inline, a D1 obligation, not a field

  [lean_is_scalar(o)] is [static inline] (lean.h:348): it is the test
  [((size_t)o & 1) == 1], compiled with the exported program, so D0 places
  it with D1 (compiled code under ccomp), not among the fields below.  On a
  word [v] that CompCert C represents as [Vlong n] (a boxed scalar,
  [lean_box]), the test computes [lean_is_scalar_value v].  On a [Vptr] the
  expression is stuck in CompCert C: the cast to [size_t] keeps the pointer
  ([cast_case_pointer] of [classify_cast] for [Tlong] from [Tpointer],
  cfrontend/Cop.v) and [sem_and] of a [Vptr] has no case
  ([sem_binarith], [bin_case_l], cfrontend/Cop.v, needs [Vlong] on
  both sides).  So the D1 obligation holds only for boxed scalars as it
  stands; a proof for pointers needs a CompCert semantics of the low bit of
  a pointer (alignment of blocks), which the current CompCert lacks.  That
  is open for D1.  The opt-in header adaptation of this directory
  ([lean_is_scalar_adapted.patch], [-DLEAN_COMPCERT]) instead makes
  [lean_is_scalar] an external, defined by [lean_is_scalar_compcert.c];
  the relation assumed for that external is the Lean side's
  [IsScalarRuntimeLayer.Call] (LeanCodegen/Simulation/Concrete/IsScalar.lean),
  and no field of this file states it. *)
Definition lean_is_scalar_value (v: val) : option bool :=
  match v with
  | Vlong n => Some (Int64.eq (Int64.and n Int64.one) Int64.one)
  | _ => None
  end.

(** *** Loads and stores at a small offset of an argument block *)

(** On x86-64 ([Archi.ptr64 = true]) [Mptr] is [Mint64], the [.int64] of
  the Lean side's once contract. *)
Lemma mptr_x86_64: Mptr = Mint64.
Proof. unfold Mptr. exact eq_refl. Qed.

Lemma small_offset_unsigned: forall o, 0 <= o <= 8 -> Ptrofs.unsigned (Ptrofs.repr o) = o.
Proof.
  intros. apply Ptrofs.unsigned_repr.
  unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize.
  destruct Archi.ptr64; simpl; lia.
Qed.

Lemma small_offset_fits: forall c o, 0 <= o <= 8 -> o + size_chunk c <= Ptrofs.modulus.
Proof.
  intros. assert (size_chunk c <= 8) by (destruct c; simpl; lia).
  assert (16 <= Ptrofs.modulus).
  { unfold Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize.
    destruct Archi.ptr64; vm_compute; congruence. }
  lia.
Qed.

Lemma loadv_action: forall args i b o c m v,
  nth i args Vundef = Vptr b Ptrofs.zero -> 0 <= o <= 8 -> Mem.load c m b o = Some v ->
  Mem.loadv c m (action_ptr args i o) = Some v.
Proof.
  intros. unfold action_ptr. rewrite H. simpl. rewrite Ptrofs.add_zero_l.
  rewrite small_offset_unsigned by auto.
  destruct (zle (o + size_chunk c) Ptrofs.modulus); auto.
  pose proof (small_offset_fits c o H0). lia.
Qed.

Lemma storev_action: forall args i b o c m v m',
  nth i args Vundef = Vptr b Ptrofs.zero -> 0 <= o <= 8 -> Mem.store c m b o v = Some m' ->
  Mem.storev c m (action_ptr args i o) v = Some m'.
Proof.
  intros. unfold action_ptr. rewrite H. simpl. rewrite Ptrofs.add_zero_l.
  rewrite small_offset_unsigned by auto.
  destruct (zle (o + size_chunk c) Ptrofs.modulus); auto.
  pose proof (small_offset_fits c o H0). lia.
Qed.

Lemma run_check: forall args i b o c m v l,
  nth i args Vundef = Vptr b Ptrofs.zero -> 0 <= o <= 8 -> Mem.load c m b o = Some v ->
  run_actions args m (act_check c i o v :: l) = run_actions args m l.
Proof.
  intros. simpl. rewrite (loadv_action args i b o c m v) by auto.
  destruct (Val.eq v v); congruence.
Qed.

Lemma run_store: forall args i b o c m v m' l,
  nth i args Vundef = Vptr b Ptrofs.zero -> 0 <= o <= 8 -> Mem.store c m b o v = Some m' ->
  run_actions args m (act_store c i o v :: l) = run_actions args m' l.
Proof.
  intros. simpl. rewrite (storev_action args i b o c m v m') by auto. auto.
Qed.

Ltac run_step :=
  first [ erewrite run_check; [ | reflexivity | lia | eassumption ]
        | erewrite run_store; [ | reflexivity | lia | eassumption ] ].

(** *** The contracts of the helpers *)

(** What each LEAN_EXPORT helper that the inline functions of lean.h call
  is assumed to do, for every argument and input memory satisfying its
  premises, and of the two error-path functions of the emitted C: as in
  [LeanRuntimeContracts], each field is a fact about one function in [sem]
  (CompCert's [external_functions_sem] in [LeanRuntimeHelperContracts
  init_run mark_run io_error external_functions_sem]), a positive
  membership fact except the two [noreturn] fields
  [contract_internal_panic_unreachable] and
  [contract_internal_panic_out_of_memory] (no behaviour: the call does not
  return), and no field mentions a program.  A CompCert
  external call is one atomic step that cannot call back into the program,
  so the two calls that [lean_obj_once_cold] makes are parameters:
  [init_run init m m' v] is the meaning of calling the function pointer
  [init] with no argument from [m]: a run to [m'] that returns [v] (on the
  Lean side, [InitRun] in OnceCold.lean), and
  [mark_run m v m'] is the walk of [lean_mark_persistent] on [v] from [m]
  to [m'] ([MarkPersistentMemoryRun] in OnceCold.lean).  For the same
  reason [io_error m e], the premise of [contract_io_result_show_error], is
  a parameter: [lean_io_result_show_error] runs the compiled Lean function
  [IO.Error.toString] ([lean_io_error_to_string], Init/System/IOError.lean:271)
  on [e], and [io_error m e] states that [e] is, in [m], the runtime
  representation of a Lean value of type [IO.Error] at which that run
  returns a string without changing the program's memory (every field an
  object of its type, as Lean's own code builds them).  Allocation is a
  contract on the externals of the pinned build ([LEAN_MIMALLOC],
  include/lean/config.h:10): [lean_alloc_object],
  [lean_alloc_small_object_core] and [mi_malloc].  Their fields are stated at
  CompCert's malloc layout (B6), that of [object_stores]: a block from -8
  with the size word at -8, the layout of [extcall_malloc_sem], freed by
  [extcall_free_sem].  Each states the outcome of an allocation that
  succeeds and leaves out the failure, at which the real call returns
  [NULL] or panics ([lean_internal_panic_out_of_memory]).  HelperBodies.v's
  [core_field_allows] takes the record as a premise (for
  [alloc_small_meets]); the composition is to use it in place of the
  inline functions' own fields. *)
(** [sem] has no behaviour of the function [name], at every signature,
  argument list and memory: a CompCert run that calls it stops there.  The
  contract of a [LEAN_NORETURN] helper. *)
Definition noreturn (sem: string -> signature -> extcall_sem) (name: string) : Prop :=
  forall sg ge args m t v m', ~ sem name sg ge args m t v m'.

(** *** The layout premises of lean.h's mimalloc path

  The pinned build takes lean.h's mimalloc path ([LEAN_MIMALLOC], include/lean/config.h:10).  On
  it, [lean_alloc_small_object] (lean.h:507) calls the external [lean_alloc_small_object_core]
  up to [MI_SMALL_SIZE_MAX] (:513) and the external [mi_malloc] above it (:517), and
  [lean_alloc_object] (lean.h:587, object.cpp) is an external that allocates through mimalloc
  as well.  mimalloc keeps no size word in front of a block (the size is [m_cs_sz], :521, or
  mimalloc's page metadata) and each of these calls can fail ([mi_malloc] returns [NULL],
  :518).  Each premise below states that [sem] has the outcome of a call of one of these
  externals that succeeds at CompCert's malloc layout: a fresh block from [-8] whose size
  word is at [-8] (the layout of [extcall_malloc_sem] and of [object_stores], freed by
  [extcall_free_sem]).  Stock mimalloc gives neither that layout nor the success.
  They are the types of the fields [contract_alloc_object], [contract_alloc_small_object_core]
  and [contract_mi_malloc] of [LeanRuntimeHelperContracts], so every theorem that takes the
  record takes them by name.  They are premises only: no axiom, and no theorem derives them.
  They are used by HelperAlloc.v's [alloc_object_granted] and [mi_malloc_granted] and by
  HelperBodies.v's [core_field_allows] and [alloc_big_out_exists], and through those by every
  theorem about [lean_alloc_ctor]'s body.

  The fallback path (lean.h:525-529, [#else], which the pinned config.h does not compile) needs
  neither premise for its allocation.  There ccomp compiles [malloc(sizeof(size_t) + sz)] as
  CompCert's builtin [EF_malloc], whose semantics [extcall_malloc_sem] always succeeds and
  allocates a block from [-8].  lean.h then writes the prefix word [sz] at its offset 0
  itself, and returns offset 8.  So the object sits at offset 8 of a CompCert block, not at
  offset 0 as in these premises, and no theorem here covers that path. *)
Definition alloc_object_layout (sem: string -> signature -> extcall_sem) : Prop :=
  forall ge n m m1 b m2,
    lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
    Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n)) = (m1, b) ->
    Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 n)) = Some m2 ->
    exists h m3,
      Mem.store Mint32 m2 b lean_header_word_offset (Vint (Int.shl h (Int.repr 16))) = Some m3 /\
      sem "lean_alloc_object" sig_alloc_object ge (Vlong n :: nil) m E0 (Vptr b Ptrofs.zero) m3.
Definition small_core_layout (sem: string -> signature -> extcall_sem) : Prop :=
  forall ge n m m1 b m2 m3 m4,
    small_object_size_ok n = true ->
    Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_intu n)) = (m1, b) ->
    Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu n)) = Some m2 ->
    Mem.store Mint64 m2 b 0 (Vlong Int64.zero) = Some m3 ->
    Mem.store Mint16unsigned m3 b lean_header_word_offset (Vint n) = Some m4 ->
    sem "lean_alloc_small_object_core" sig_alloc_small_object_core ge (Vint n :: nil) m E0
      (Vptr b Ptrofs.zero) m4.
Definition mi_malloc_layout (sem: string -> signature -> extcall_sem) : Prop :=
  forall ge n m m1 b m2,
    lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
    Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n)) = (m1, b) ->
    Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 n)) = Some m2 ->
    exists w m3,
      Mem.store Mint32 m2 b lean_header_word_offset (Vint w) = Some m3 /\
      sem "mi_malloc" sig_alloc_object ge (Vlong n :: nil) m E0 (Vptr b Ptrofs.zero) m3.

Record LeanRuntimeHelperContracts
    (init_run: val -> mem -> mem -> val -> Prop) (mark_run: mem -> val -> mem -> Prop)
    (io_error: mem -> val -> Prop) (sem: string -> signature -> extcall_sem) : Prop := {
  (** [lean_dec_ref_cold(o)] at reference count 1 on an unshared
      constructor whose fields are scalars frees [o] (its deletion loop
      skips scalar fields), with the premises of [contract_dec_ref].  Not
      covered: objects with object fields, the multi-threaded branch (a
      negative count, a [lock incl]), and tags 244-255.  D0: external
      (LEAN_EXPORT, lean.h:718; object.cpp): a CompCert external call under
      ccomp, a premise. *)
  contract_dec_ref_cold: forall ge b sz m m',
    unshared_scalar_ctor Mem.loadv m (Vptr b Ptrofs.zero) = true ->
    Mem.load Mptr m b (- size_chunk Mptr) = Some (Vptrofs sz) ->
    Mem.free m b (- size_chunk Mptr) (Ptrofs.unsigned sz) = Some m' ->
    sem "lean_dec_ref_cold" sig_ptr_void ge (Vptr b Ptrofs.zero :: nil) m E0 Vundef m';
  (** [lean_alloc_object(sz)], for [sz] at least the 8 bytes of a
      [lean_object].

      Abstract contract (what every theorem that uses the record assumes):
      a fresh block of [sz] bytes at the malloc layout (the block starts at
      offset [-8] with the size word there, the layout of CompCert's
      [extcall_malloc_sem]), whose 32-bit header word (offset 4) is
      [h << 16] for some [h] ([m_cs_sz] is 0, [m_other] and [m_tag] are
      defined bytes of no stated value) and whose other bytes are [Undef];
      only the outcome of an allocation that succeeds.  The header
      invariant of HelperBodies.v ([hdr_init_alloc_object],
      [header_alloc_new]) starts from this word.

      Concrete-runtime justification (not proved, not checked): the real
      call stores [m_cs_sz] as a 32-bit word that keeps the two bytes at
      offset 6 of the mimalloc block (object.cpp.o: [mi_malloc], then
      [movzwl 0x6(%rax)], [shl $0x10], [mov] to offset 4), bytes the C
      program never wrote.  On the hardware they read as some bit pattern,
      so a run observes a defined word.  Such a native observation shows
      what one run of the machine returned; it does not show that CompCert's
      memory model (where those bytes are [Undef]) or the C standard (where
      they are indeterminate) gives a defined value, and no theorem derives
      the field from either.  mimalloc keeps no size word at [-8] either:
      the layout is an abstraction the conformance tests do not check.  D0:
      external (LEAN_EXPORT, lean.h:587; object.cpp): a CompCert external
      call under ccomp, a premise. *)
  contract_alloc_object: alloc_object_layout sem;
  (** [lean_alloc_small_object_core(sz)], for [sz] as lean.h:499-500
      requires ([small_object_size_ok]), returns a fresh block of [sz]
      bytes, at the malloc layout, whose first 8 bytes are 0 and whose
      [m_cs_sz] (offset 4) is [sz] ([alloc_small_object_spec]).  D0:
      external (LEAN_EXPORT, lean.h:502; mimalloc.cpp): a CompCert external
      call under ccomp, a premise. *)
  contract_alloc_small_object_core: small_core_layout sem;
  (** [lean_obj_once_cold(loc, tok, init)], cold: on [loc] and [tok] at
      offset 0 of the blocks [slot] and [cell], from a memory where the
      cell is unlocked, the call stores 1 into the lock word (offset 4, the
      [lock cmpxchg] at [9a59] of object.cpp.o), reads [state] (offset 0,
      [9a65]) as 0, runs [init] ([9a72]), stores its value into [*loc]
      ([9a76]), marks it persistent ([9a7c]), stores 1 into [state]
      ([9a86]), stores 0 into the lock word ([9a8b]) and returns the word
      [*loc] then holds ([9a96]).  This is the rule [cold] of
      [OnceColdRuntimeLayer.Call] (OnceCold.lean), with [Mptr] (= [Mint64] on x86-64) for its [.int64].  Not
      covered: a locked cell (the real call waits; with one thread nothing
      releases it), a state other than 0 or 1, and an [init] whose run
      emits an event (the call's trace is [E0]).  D0: external
      (LEAN_EXPORT, lean.h:3514; object.cpp): a CompCert external call
      under ccomp, a premise. *)
  contract_obj_once_cold_cold:
    forall ge slot cell init value result m locked initialized stored marked published final,
    once_cell_unlocked m cell ->
    Mem.store Mint32 m cell 4 (Vint Int.one) = Some locked ->
    Mem.load Mint32 locked cell 0 = Some (Vint Int.zero) ->
    init_run init locked initialized value ->
    Mem.store Mptr initialized slot 0 value = Some stored ->
    mark_run stored value marked ->
    Mem.store Mint32 marked cell 0 (Vint Int.one) = Some published ->
    Mem.store Mint32 published cell 4 (Vint Int.zero) = Some final ->
    Mem.load Mptr final slot 0 = Some result ->
    sem "lean_obj_once_cold" sig_obj_once_cold ge
      (Vptr slot Ptrofs.zero :: Vptr cell Ptrofs.zero :: init :: nil) m E0 result final;
  (** [lean_obj_once_cold(loc, tok, init)], warm: the same acquisition,
      [state] reads 1, then the release and the load of [*loc]; [init] is
      not called.  The rule [warm] of [OnceColdRuntimeLayer.Call]
      (OnceCold.lean).  D0: as the cold field. *)
  contract_obj_once_cold_warm: forall ge slot cell init result m locked final,
    once_cell_unlocked m cell ->
    Mem.store Mint32 m cell 4 (Vint Int.one) = Some locked ->
    Mem.load Mint32 locked cell 0 = Some (Vint Int.one) ->
    Mem.store Mint32 locked cell 4 (Vint Int.zero) = Some final ->
    Mem.load Mptr final slot 0 = Some result ->
    sem "lean_obj_once_cold" sig_obj_once_cold ge
      (Vptr slot Ptrofs.zero :: Vptr cell Ptrofs.zero :: init :: nil) m E0 result final;
  (** [lean_io_result_show_error(r)] reads [e = lean_ctor_get(r, 0)] (the
      word at offset 8 of [r]), increments the reference count of [e] (with
      no scalar check), calls [lean_io_error_to_string(e)], which consumes
      [e], writes ["uncaught exception: "], the string and a newline to
      [std::cerr], and releases the string (io.cpp.o of libleanrt.a,
      disassembled at the pinned toolchain).  When [e] is a pointer at
      which [io_error] holds, the call returns, with no value and the
      program's memory unchanged (the reference count of [e] is back to its
      value; the string is freed).  The trace is left open: the write to
      the standard error is not a CompCert event of the other contracts,
      and a theorem from this field carries the trace as an existential.
      [r] need not be an error result (the call reads only its field 0).
      Not covered: a scalar [e], that is the nullary constructor
      [IO.Error.unexpectedEof] ([lean_box(17)]), at which the real call
      dereferences [e] and crashes (a bug of the pinned runtime).  D0:
      external (LEAN_EXPORT, lean.h:3188; io.cpp): a CompCert external call
      under ccomp, a premise. *)
  contract_io_result_show_error: forall ge r eb eo m,
    Mem.loadv Mptr m (Val.offset_ptr r (Ptrofs.repr lean_ctor_object_m_objs_offset)) =
      Some (Vptr eb eo) ->
    io_error m (Vptr eb eo) ->
    exists t, sem "lean_io_result_show_error" sig_ptr_void ge (r :: nil) m t Vundef m;
  (** [lean_internal_panic_unreachable()] does not return: it is
      [lean_internal_panic("unreachable code has been reached")], which
      writes ["INTERNAL PANIC: unreachable code has been reached"] and a
      newline to the standard error and calls [exit(1)] (object.cpp.o of
      libleanrt.a; [LEAN_NORETURN], lean.h:428).  So [sem] has no
      behaviour of it, at every signature, argument list and memory: a
      CompCert run that calls it stops there.  It is the CompCert form of
      [runtime_noreturn] (audit/bridge/compose/EmptyByteCompose.v), the
      Lean-side premise at the same function.  D0: external (LEAN_EXPORT,
      lean.h:428; object.cpp): a CompCert external call under ccomp, a
      premise. *)
  contract_internal_panic_unreachable: noreturn sem "lean_internal_panic_unreachable";
  (** [lean_inc_heartbeat()] adds 1 to the heartbeat count of the calling
      thread, a thread-local word of the runtime that is not in the
      program's memory ([incq %fs:0x0], then [ret]: alloc.cpp.o of
      libleanrt.a), and returns: no event, no value, the program's memory
      unchanged.  The inline [lean_alloc_small_object] calls it for a size
      above [MI_SMALL_SIZE_MAX] (lean.h:515).  D0: external (LEAN_EXPORT,
      lean.h:490; alloc.cpp): a CompCert external call under ccomp, a
      premise. *)
  contract_inc_heartbeat: forall ge m,
    sem "lean_inc_heartbeat" sig_void ge nil m E0 Vundef m;
  (** [mi_malloc(sz)], for [sz] of at least [lean_object_size].

      Abstract contract (what every theorem that uses the record assumes):
      a fresh block of [sz] bytes at the malloc layout (offset [-8], the
      size word, as in CompCert's [extcall_malloc_sem]) whose 32-bit word at
      offset 4 (the header word of a [lean_object]) is some defined word [w]
      of no stated value; the other bytes are [Undef].  Only the outcome of
      an allocation that succeeds: the real call can also return [NULL], at
      which [lean_alloc_small_object] calls
      [lean_internal_panic_out_of_memory] (lean.h:518), an outcome the field
      leaves out (that call does not return:
      [contract_internal_panic_out_of_memory]).  The inline
      [lean_alloc_small_object] calls it for a size above
      [MI_SMALL_SIZE_MAX] (lean.h:517) and then assigns only [m_cs_sz]
      (lean.h:521), a bitfield store, which reads the containing 32-bit word
      and needs it to load as [Vint] ([Cop.store_bitfield]); HelperBodies.v
      ([alloc_big_out], [alloc_big_new]) starts the header invariant from
      that word.

      Concrete-runtime justification (not proved, not checked): C leaves the
      bytes of a fresh [malloc] block indeterminate and mimalloc states no
      value of them; on the hardware they read as some bit pattern.
      That native observation shows
      what a run returned; it does not show that CompCert's memory model,
      where the bytes are [Undef], gives a defined word, and no theorem
      derives the field from the C semantics.  mimalloc keeps no size word at
      [-8]: the layout is an abstraction the conformance tests do not check.
      D0: external (include/lean/mimalloc.h:109; mimalloc.cpp.o of
      libleanrt.a): a CompCert external call under ccomp, a premise. *)
  contract_mi_malloc: mi_malloc_layout sem;
  (** [lean_internal_panic_out_of_memory()] does not return: it is
      [lean_internal_panic("out of memory")], which writes ["INTERNAL
      PANIC: out of memory"] and a newline to the standard error and calls
      [exit(1)] (object.cpp.o of libleanrt.a; [LEAN_NORETURN], lean.h:427).
      The inline [lean_alloc_small_object] calls it when [mi_malloc]
      returns [NULL] (lean.h:518), the outcome [contract_mi_malloc] leaves
      out.  D0: external (LEAN_EXPORT, lean.h:427; object.cpp): a CompCert
      external call under ccomp, a premise. *)
  contract_internal_panic_out_of_memory: noreturn sem "lean_internal_panic_out_of_memory"
}.

(** *** The model: the helper contracts are satisfiable *)

(** The helpers with a contract, in the order of the model. *)
Definition helper_names : list string :=
  "lean_dec_ref_cold" :: "lean_alloc_object" :: "lean_alloc_small_object_core"
  :: "lean_obj_once_cold" :: "lean_io_result_show_error"
  :: "lean_internal_panic_unreachable" :: "lean_inc_heartbeat" :: "mi_malloc"
  :: "lean_internal_panic_out_of_memory" :: nil.

(** No module initializer has the name of a helper. *)
Definition helpers_disjoint (inits: list string) : bool :=
  forallb (fun n => negb (existsb (String.eqb n) helper_names)) inits.

(** The model of [init]: [lean_box(0)] (the word 1), no memory effect. *)
Definition init_box0 (init: val) (m m': mem) (v: val) : Prop := m' = m /\ v = Vlong Int64.one.

(** The model of the mark: a boxed scalar, which the walk leaves alone
  ([lean_mark_persistent] does nothing on a scalar). *)
Definition mark_scalar (m: mem) (v: val) (m': mem) : Prop :=
  m' = m /\ lean_is_scalar_value v = Some true.

(** The model of a function that returns no value, with no event and no memory effect, at
  every list of [arity] arguments: [lean_io_result_show_error] ([arity = 1]) and
  [lean_inc_heartbeat] ([arity = 0]). *)
Definition void_result (arity: nat) (args: list val) (m: mem) : option val :=
  if Nat.eqb (length args) arity then Some Vundef else None.

Lemma void_result_ok: forall arity sg, sig_res sg = Xvoid ->
  extcall_properties (readonly_sem (void_result arity)) sg.
Proof.
  intros arity sg R; apply (readonly_sem_ok _ Xvoid); auto; unfold void_result.
  - intros args m v F. destruct (Nat.eqb _ _); inv F; simpl; auto.
  - intros args m v m' args' F E L.
    assert (N: length args' = length args) by (clear F; induction L; simpl; congruence).
    rewrite N. destruct (Nat.eqb _ _); inv F. eexists; split; [reflexivity | constructor].
  - intros j args m v m' args' F I L.
    assert (N: length args' = length args) by (clear F; induction L; simpl; congruence).
    rewrite N. destruct (Nat.eqb _ _); inv F. eexists; split; [reflexivity | constructor].
Qed.

(** An entry whose semantics is empty is empty at its name, at every
  signature. *)
Lemma runtime_entry_empty: forall n sg s rest, runtime_entry n n sg s empty_sem rest = empty_sem.
Proof. unfold runtime_entry; intros. rewrite String.eqb_refl. destruct (signature_eq sg s); auto. Qed.

(** [lean_runtime_model] with an entry for each helper of [helper_names]. *)
Definition helper_model (inits: list string) (name: string) (sg: signature) : extcall_sem :=
  runtime_entry name "lean_dec_ref_cold" sg sig_ptr_void dec_ref_sem (
  runtime_entry name "lean_alloc_object" sg sig_alloc_object (alloc_init_sem alloc_object_spec) (
  runtime_entry name "lean_alloc_small_object_core" sg sig_alloc_small_object_core
    (alloc_init_sem alloc_small_object_spec) (
  runtime_entry name "lean_obj_once_cold" sg sig_obj_once_cold once_model_sem (
  runtime_entry name "lean_io_result_show_error" sg sig_ptr_void (readonly_sem (void_result 1)) (
  runtime_entry name "lean_internal_panic_unreachable" sg sig_void empty_sem (
  runtime_entry name "lean_inc_heartbeat" sg sig_void (readonly_sem (void_result 0)) (
  runtime_entry name "mi_malloc" sg sig_alloc_object (alloc_init_sem alloc_object_spec) (
  runtime_entry name "lean_internal_panic_out_of_memory" sg sig_void empty_sem (
  lean_runtime_model inits name sg))))))))).

Theorem helper_model_properties: forall inits name sg,
  extcall_properties (helper_model inits name sg) sg.
Proof.
  intros. unfold helper_model.
  apply runtime_entry_ok. apply dec_ref_sem_ok; reflexivity.
  apply runtime_entry_ok. apply alloc_object_ok; reflexivity.
  apply runtime_entry_ok. apply alloc_small_object_ok; reflexivity.
  apply runtime_entry_ok. apply once_model_sem_ok; reflexivity.
  apply runtime_entry_ok. apply void_result_ok; reflexivity.
  apply runtime_entry_ok. apply empty_sem_ok.
  apply runtime_entry_ok. apply void_result_ok; reflexivity.
  apply runtime_entry_ok. apply alloc_object_ok; reflexivity.
  apply runtime_entry_ok. apply empty_sem_ok.
  apply lean_runtime_model_properties.
Qed.

Lemma helper_model_miss: forall inits name sg,
  existsb (String.eqb name) helper_names = false ->
  helper_model inits name sg = lean_runtime_model inits name sg.
Proof.
  intros inits name sg D. unfold helper_names in D. simpl in D.
  repeat (apply orb_false_iff in D; destruct D as [?E D]).
  unfold helper_model. repeat (rewrite runtime_entry_miss by assumption). reflexivity.
Qed.

Lemma uint_not_helper: forall name f,
  uint_function_of name = Some f -> existsb (String.eqb name) helper_names = false.
Proof.
  intros name f U. destruct (existsb (String.eqb name) helper_names) eqn:E; auto.
  exfalso. apply existsb_exists in E as [n [IN EQ]]. apply String.eqb_eq in EQ. subst n.
  simpl in IN. repeat (destruct IN as [<-|IN]; [vm_compute in U; discriminate|]). destruct IN.
Qed.

Theorem helper_model_runtime_contracts: forall inits,
  LeanRuntimeContracts (helper_model inits).
Proof.
  intros inits. destruct (lean_runtime_model_contracts inits).
  constructor; intros;
    (rewrite helper_model_miss; [| first [reflexivity | eapply uint_not_helper; eassumption]]);
    eauto.
Qed.

Theorem helper_model_initializers: forall inits,
  initializers_disjoint inits = true -> helpers_disjoint inits = true ->
  ModuleInitializerContracts inits (helper_model inits).
Proof.
  intros inits D H. destruct (lean_runtime_model_initializers inits D) as [C].
  constructor; intros name ge builtin m b m' IN F.
  rewrite helper_model_miss; [eauto|].
  unfold helpers_disjoint in H. rewrite forallb_forall in H.
  specialize (H name IN). apply negb_true_iff in H. exact H.
Qed.

Theorem helper_model_contracts: forall inits io_error,
  LeanRuntimeHelperContracts init_box0 mark_scalar io_error (helper_model inits).
Proof.
  intros inits io_error. constructor.
  - intros ge b sz m m' U L F. unfold helper_model. rewrite runtime_entry_hit.
    split; [exact U|]. econstructor; eauto.
  - intros ge n m m1 b m2 SZ A S1.
    destruct (alloc_object_header ge n m m1 b m2 SZ A S1) as [m3 [S2 X]].
    exists Int.zero, m3. split; [exact S2|]. unfold helper_model.
    rewrite runtime_entry_miss by reflexivity. rewrite runtime_entry_hit. exact X.
  - intros ge n m m1 b m2 m3 m4 OK A S1 S2 S3. unfold helper_model.
    rewrite !runtime_entry_miss by reflexivity. rewrite runtime_entry_hit.
    econstructor; [unfold alloc_small_object_spec; rewrite OK; reflexivity | exact A |].
    cbn [store_list object_stores]. rewrite S1. cbn [store_list]. rewrite S2.
    cbn [store_list]. rewrite S3. reflexivity.
  - intros ge slot cell init value result m locked initialized stored marked published final
      [U W] ACQ ST0 RUN SLOT MARK ST1 REL RET.
    unfold init_box0 in RUN. destruct RUN as [-> ->].
    unfold mark_scalar in MARK. destruct MARK as [-> _].
    unfold helper_model. rewrite !runtime_entry_miss by reflexivity. rewrite runtime_entry_hit.
    left. econstructor.
    + unfold once_cold_actions, once_acquire. simpl app.
      do 6 run_step. reflexivity.
    + eapply loadv_action; [reflexivity | lia | exact RET].
  - intros ge slot cell init result m locked final [U W] ACQ ST1 REL RET.
    unfold helper_model. rewrite !runtime_entry_miss by reflexivity. rewrite runtime_entry_hit.
    right. econstructor.
    + unfold once_warm_actions, once_acquire. simpl app.
      do 4 run_step. reflexivity.
    + eapply loadv_action; [reflexivity | lia | exact RET].
  - intros ge r eb eo m _ _. exists E0. unfold helper_model.
    rewrite !runtime_entry_miss by reflexivity. rewrite runtime_entry_hit.
    constructor. reflexivity.
  - intros sg ge args m t v m'. unfold helper_model.
    rewrite !runtime_entry_miss by reflexivity. rewrite runtime_entry_empty. auto.
  - intros ge m. unfold helper_model.
    rewrite !runtime_entry_miss by reflexivity. rewrite runtime_entry_hit.
    constructor. reflexivity.
  - intros ge n m m1 b m2 SZ A S1.
    destruct (alloc_object_header ge n m m1 b m2 SZ A S1) as [m3 [S2 X]].
    exists Int.zero, m3. split; [exact S2|]. unfold helper_model.
    rewrite !runtime_entry_miss by reflexivity. rewrite runtime_entry_hit. exact X.
  - intros sg ge args m t v m'. unfold helper_model.
    rewrite !runtime_entry_miss by reflexivity. rewrite runtime_entry_empty. auto.
Qed.

(** The helper contracts are consistent with CompCert's axiom
  [external_functions_properties] and with the contracts of the runtime
  functions and of the module initializers: at the model of [init] and of
  the mark, one interpretation of the external functions satisfies all of
  them, at every [io_error]. *)
Theorem helper_contracts_satisfiable: forall inits,
  initializers_disjoint inits = true -> helpers_disjoint inits = true ->
  exists sem: string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (sem name sg) sg) /\ LeanRuntimeContracts sem /\
    ModuleInitializerContracts inits sem /\
    forall io_error, LeanRuntimeHelperContracts init_box0 mark_scalar io_error sem.
Proof.
  intros inits D H. exists (helper_model inits). split; [|split; [|split]].
  - apply helper_model_properties.
  - apply helper_model_runtime_contracts.
  - apply helper_model_initializers; auto.
  - intros io_error. apply helper_model_contracts.
Qed.

(** *** The disjointness premises hold at every list of Lean module initializers *)

(** Lean names the initializer of module [M] [initialize_M]; no helper name
  starts with [initialize_]. *)
Theorem helpers_disjoint_initializers: forall inits,
  Forall (fun n => String.prefix "initialize_" n = true) inits ->
  helpers_disjoint inits = true.
Proof. intros inits I. apply disjoint_of_prefix with "initialize_"; [vm_compute; reflexivity | exact I]. Qed.

(** [helper_contracts_satisfiable] at every list of names of Lean module
  initializers: no runtime function name starts with [initialize_]
  either. *)
Corollary helper_contracts_satisfiable_initializers: forall inits,
  Forall (fun n => String.prefix "initialize_" n = true) inits ->
  exists sem: string -> signature -> extcall_sem,
    (forall name sg, extcall_properties (sem name sg) sg) /\ LeanRuntimeContracts sem /\
    ModuleInitializerContracts inits sem /\
    forall io_error, LeanRuntimeHelperContracts init_box0 mark_scalar io_error sem.
Proof.
  intros inits I. apply helper_contracts_satisfiable;
    [apply initializers_disjoint_initializers | apply helpers_disjoint_initializers]; exact I.
Qed.

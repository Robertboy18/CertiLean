(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * K38 at a model of the runtime

  [audit/runtime/alloc-model/alloc_model.c] is a single-threaded C model of the three runtime
  functions that [lean_alloc_ctor]'s body calls, over CompCert's own [malloc] external
  ([EF_malloc]); [AllocModelC.v] is its Clight, produced by [clightgen] at compose time.
  alloc_model.c includes the pinned lean.h (Lean v4.35.0), so its
  composite is lean.h's [lean_object] (lean.h:161-166) and its three definitions have the types
  of lean.h's prototypes: [lean_inc_heartbeat] (lean.h:490), [lean_alloc_small_object_core]
  (lean.h:502, returning [lean_object *]: its [return] casts the [malloc] pointer, the same
  value, which [core_run] evaluates) and [mi_malloc] (lean/mimalloc.h:109).

  What is related.  Every relation of this file is between CompCert memories ([mem], the blocks
  a CompCert program can address), the arguments, the trace and the result of one call, at a
  name and a signature.  The runtime's other state is not CompCert memory, and nothing here
  relates it: the thread-local heartbeat counter, and mimalloc's thread-local heaps, segments,
  pages and free lists.  The section "The runtime's other state" states this as a definition: a
  runtime whose calls also act on a private state [R] gives a CompCert program the semantics
  [visible rt], which has no [R].
  - [lean_inc_heartbeat]: the real body (alloc.cpp.o) adds 1 to the thread-local heartbeat
    counter (incq %fs:...), which is runtime state outside CompCert memory; the model does
    nothing.  The CompCert memory is unchanged in both; the counter is in no relation here.
  - [mi_malloc]: the real fast path (mimalloc.cpp.o) pops a block from the thread-local heap's
    page for its size class and refills pages on the slow path; the model is one [malloc]
    and a 4-byte 0 at offset 4.  It does not model thread-local heaps, page refills, free
    lists, the 8-byte 0 the real fast path stores at offset 0, or allocation failure.
  - [lean_alloc_small_object_core]: the real body adds 1 to the heartbeat, pops a block from the
    thread-local heap page, stores an 8-byte 0 at offset 0 and the 16-bit [sz] at offset 4;
    the model is one [malloc] and the same two stores.  It does not model the heartbeat
    counter, thread-local heaps, page refills or allocation failure.

  Proved here:
  - [alloc_ctor_externals_model]: K38 ([HelperCtor.alloc_ctor_externals]) holds at
    [model_sem], the external semantics whose three entries are the runs of the model's
    Clight functions under [function_entry2] in the model program's global environment.
  - [alloc_ctor_externals_of_model_on]: K38 at every semantics that contains the model's runs
    at the calls K38 asks about ([model_linked_on] over the domain [alloc_ctor_call]: the core
    at a positive multiple of 8 of at most [MI_SMALL_SIZE_MAX], as lean.h:499 requires, the
    heartbeat with no argument, and [mi_malloc] at every size from [lean_object_size] on, the
    domain of K38's own [mi_malloc_layout]).
  - [alloc_ctor_externals_of_model]: its one-line corollary at [model_linked] (every run of the
    model, at every argument), which implies [model_linked_on] ([model_linked_on_of]).
  - [model_linked_on_satisfiable] and [model_linked_satisfiable]: each premise holds at a
    semantics that meets [extcall_properties] at every name and signature ([spec_sem]),
    because every run of the model is a run of [spec_sem] ([model_in_spec], by inverting the
    Clight runs); [model_linked_on_refused_empty]: [model_linked_on] fails at the family with
    no outcome.
  - [model_linked_on_counter]: [model_linked_on] and [extcall_properties] at [visible
    counter_runtime], a runtime whose private state is the heartbeat counter (the core and
    [lean_inc_heartbeat] add 1 to it), and K38 there ([alloc_ctor_externals_counter]).
  - The last section: the linkage premise at the calls of K48
    ([HelperCtor.alloc_ctor_externals_on], K38 with its [mi_malloc] field at the sizes lean.h:517
    passes only, [HelperCtor.mi_malloc_size_ok], in HelperCtor.v) ([model_linked_ctor]),
    K48 from it ([alloc_ctor_externals_on_of_model_ctor]), and each at [visible counter_runtime]
    with [extcall_properties] ([alloc_ctor_externals_on_satisfiable]).
  - The section "The model's runs at every global environment that links them":
    [alloc_ctor_externals_at], K38 at the model's runs in every Clight global
    environment whose [malloc] is CompCert's [EF_malloc] and back to every caller continuation,
    from the bodies' runs [core_run], [mi_run] and [hb_run]; [alloc_ctor_externals_model] is its
    instance at the model's own program ([malloc_found]) and [Kstop].
  The model is not related to the linked object code of libleanrt.a: K38 and K48 at
  [external_functions_sem] stay open premises (PREMISES.md K38, K48). *)
From Stdlib Require Import String ZArith Lia.
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import Bridge.Internalize Bridge.LeanHeaderConstants.
Require Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers Bridge.HelperBodies Bridge.HelperAlloc
  Bridge.HelperCtor.
Require Bridge.AllocModelC.

Local Open Scope Z_scope.

(** ** Arithmetic and memory facts *)
Lemma P64: Archi.ptr64 = true.
Proof. reflexivity. Qed.

Lemma intu_range: forall n, 0 <= Int.unsigned n <= Ptrofs.max_unsigned.
Proof.
  intro n. generalize (Int.unsigned_range_2 n).
  assert (A: Int.max_unsigned = 4294967295) by reflexivity.
  assert (B: Ptrofs.max_unsigned = 18446744073709551615) by reflexivity.
  lia.
Qed.

Lemma vptrofs_intu: forall n, Vptrofs (Ptrofs.of_intu n) = Vlong (Int64.repr (Int.unsigned n)).
Proof.
  intro n. unfold Vptrofs, Ptrofs.to_int64, Ptrofs.of_intu, Ptrofs.of_int.
  rewrite Ptrofs.unsigned_repr by apply intu_range. reflexivity.
Qed.

Lemma vptrofs_of_int64: forall n, Vptrofs (Ptrofs.of_int64 n) = Vlong n.
Proof.
  intro n. unfold Vptrofs. rewrite (Ptrofs.to_int64_of_int64 P64). reflexivity.
Qed.

Lemma of_int64_intu: forall n, Ptrofs.of_int64 (Int64.repr (Int.unsigned n)) = Ptrofs.of_intu n.
Proof.
  intro n. unfold Ptrofs.of_int64, Ptrofs.of_intu, Ptrofs.of_int.
  rewrite Int64.unsigned_repr; [reflexivity|].
  generalize (Int.unsigned_range_2 n).
  assert (A: Int.max_unsigned = 4294967295) by reflexivity.
  assert (B: Int64.max_unsigned = 18446744073709551615) by reflexivity.
  lia.
Qed.

Lemma storev_at: forall chunk m b o v, 0 <= o <= 8 ->
  Mem.storev chunk m (Vptr b (Ptrofs.repr o)) v = Mem.store chunk m b o v.
Proof.
  intros chunk m b o v R. assert (M: Ptrofs.modulus = 18446744073709551616) by reflexivity.
  unfold Mem.storev. rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia).
  destruct (zle (o + size_chunk chunk) Ptrofs.modulus) as [_|N]; [reflexivity|].
  exfalso. destruct chunk; cbn [size_chunk] in N; lia.
Qed.

Lemma storev0: forall chunk m b v,
  Mem.storev chunk m (Vptr b Ptrofs.zero) v = Mem.store chunk m b 0 v.
Proof. intros. apply (storev_at chunk m b 0 v). lia. Qed.

Lemma storev0_intro: forall chunk m b v m',
  Mem.store chunk m b 0 v = Some m' -> Mem.storev chunk m (Vptr b Ptrofs.zero) v = Some m'.
Proof. intros. rewrite storev0. exact H. Qed.

Lemma storev4_intro: forall chunk m b v m',
  Mem.store chunk m b 4 v = Some m' -> Mem.storev chunk m (Vptr b (Ptrofs.repr 4)) v = Some m'.
Proof. intros. rewrite storev_at by lia. exact H. Qed.

Lemma store16_zz: forall m b o n m',
  Mem.store Mint16unsigned m b o (Vint n) = Some m' ->
  Mem.store Mint16unsigned m b o (Vint (Int.zero_ext 16 (Int.zero_ext 16 n))) = Some m'.
Proof. intros. rewrite !Mem.store_int16_zero_ext. exact H. Qed.

Lemma store_list2: forall m b c1 o1 v1 m1 c2 o2 v2 m2,
  Mem.store c1 m b o1 v1 = Some m1 -> Mem.store c2 m1 b o2 v2 = Some m2 ->
  LeanRuntimeContracts.store_list m b ((c1, o1, v1) :: (c2, o2, v2) :: nil) = Some m2.
Proof. intros. cbn [LeanRuntimeContracts.store_list]. rewrite H, H0. reflexivity. Qed.

Lemma store_list3: forall m b c1 o1 v1 m1 c2 o2 v2 m2 c3 o3 v3 m3,
  Mem.store c1 m b o1 v1 = Some m1 -> Mem.store c2 m1 b o2 v2 = Some m2 ->
  Mem.store c3 m2 b o3 v3 = Some m3 ->
  LeanRuntimeContracts.store_list m b ((c1, o1, v1) :: (c2, o2, v2) :: (c3, o3, v3) :: nil) = Some m3.
Proof. intros. cbn [LeanRuntimeContracts.store_list]. rewrite H, H0, H1. reflexivity. Qed.

Lemma free_list_empty: forall (ge: genv) m m', Mem.free_list m (blocks_of_env ge empty_env) = Some m' -> m' = m.
Proof.
  intros ge m m' H. assert (E: blocks_of_env ge empty_env = nil) by reflexivity.
  rewrite E in H. cbn [Mem.free_list] in H. congruence.
Qed.

(** ** Casts and the pointer addition of the model *)
Lemma add4: forall (ce: composite_env) b m,
  sem_binary_operation ce Oadd (Vptr b Ptrofs.zero) (tptr tschar) (Vint (Int.repr 4)) tint m =
  Some (Vptr b (Ptrofs.repr 4)).
Proof. intros. first [reflexivity | vm_compute; reflexivity]. Qed.

Lemma cast_pp_inv: forall t1 t2 b o m v,
  sem_cast (Vptr b o) (tptr t1) (tptr t2) m = Some v -> v = Vptr b o.
Proof. intros t1 t2 b o m v H. cbn in H. inv H. reflexivity. Qed.

Lemma cast_ui2l_inv: forall v m x, sem_cast v tuint tulong m = Some (Vlong x) ->
  exists n, v = Vint n /\ x = Int64.repr (Int.unsigned n).
Proof.
  intros v m x H. destruct v; cbn in H; try discriminate H.
  inv H. exists i. split; reflexivity.
Qed.

Lemma cast_ll_inv: forall v m x, sem_cast v tulong tulong m = Some (Vlong x) -> v = Vlong x.
Proof.
  intros v m x H. destruct v; cbn in H; try discriminate H.
  inv H. reflexivity.
Qed.

Lemma cast_ll_inv': forall y m v, sem_cast (Vlong y) tulong tulong m = Some v -> v = Vlong y.
Proof. intros y m v H. cbn in H. inv H. reflexivity. Qed.

Lemma cast_uu_inv: forall i m v, sem_cast (Vint i) tuint tuint m = Some v -> v = Vint i.
Proof. intros i m v H. cbn in H. inv H. reflexivity. Qed.

Lemma cast_u16_inv: forall i m v, sem_cast (Vint i) tuint tushort m = Some v ->
  v = Vint (Int.zero_ext 16 i).
Proof. intros i m v H. cbn in H. inv H. reflexivity. Qed.

Lemma cast_us16_inv: forall i m v, sem_cast (Vint i) tushort tushort m = Some v ->
  v = Vint (Int.zero_ext 16 i).
Proof. intros i m v H. cbn in H. inv H. reflexivity. Qed.

Lemma assign_inv: forall ce ty chunk m b ofs v m',
  assign_loc ce ty m b ofs Full v m' -> access_mode ty = By_value chunk ->
  Mem.storev chunk m (Vptr b ofs) v = Some m'.
Proof. intros ce ty chunk m b ofs v m' H AM. inv H; congruence. Qed.

Lemma malloc_inv: forall (ge: Senv.t) args m t v m', extcall_malloc_sem ge args m t v m' ->
  exists x b m1, args = Vlong x :: nil /\ t = E0 /\ v = Vptr b Ptrofs.zero /\
    Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 x)) = (m1, b) /\
    Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 x)) = Some m'.
Proof.
  intros ge args m t v m' H. destruct H as [sz m0 m1 b m2 A S].
  exists (Ptrofs.to_int64 sz), b, m1. rewrite (Ptrofs.of_int64_to_int64 P64).
  split; [unfold Vptrofs; rewrite P64; reflexivity|]. auto.
Qed.

(** ** The model program and its semantics *)
Definition model_ge : genv := Clight.globalenv AllocModelC.prog.

(** The runs of one function of the model, from a call to its return. *)
Definition model_run (f: function) : extcall_sem :=
  fun _ vargs m t v m' =>
    star (stepf function_entry2) model_ge (Callstate (Internal f) vargs Kstop m) t (Returnstate v Kstop m').

Lemma malloc_found: exists b, Genv.find_symbol model_ge AllocModelC._malloc = Some b /\
  Genv.find_funct_ptr model_ge b = Some (External EF_malloc (tulong :: nil) (tptr tvoid) cc_default).
Proof.
  let b := eval vm_compute in (Genv.find_symbol model_ge AllocModelC._malloc) in
  match b with Some ?b' => exists b'; split; vm_compute; reflexivity end.
Qed.

Ltac lk := first [reflexivity |
  (cbn [set_opttemp]; repeat (first [rewrite PTree.gss |
     rewrite PTree.gso by (let E := fresh in intro E; vm_compute in E; discriminate E)]); reflexivity)].

Ltac entry_side := first [
  (cbn; constructor; [simpl; tauto | constructor]) |
  constructor |
  (red; cbn; intros ? ? H1 H2; destruct H1 as [<-|[]]; destruct H2 as [<-|[<-|[]]];
     let E := fresh in intro E; vm_compute in E; discriminate E) |
  (red; cbn; intros; tauto) |
  reflexivity ].

(** ** The model's runs at every global environment that links them

  [malloc_at ge]: in [ge], the model's symbol [malloc] ([AllocModelC._malloc]) is CompCert's own
  [EF_malloc] external at the type clightgen gives it.  [run_at ge k f]: the runs of the Clight
  function [f] under [function_entry2] in [ge], from its call to its return to the caller
  continuation [k].  [model_sem_at ge k]: the external semantics whose three entries are the runs
  of the model's three functions in [ge] back to [k]; [model_sem] is [model_sem_at model_ge Kstop].
  [ge] is any Clight global environment with [malloc_at ge] (nothing else is
  asked of it): the model's own program ([malloc_found]), or a link of alloc_model.c's Clight
  with ccomp's export of a Lean program that keeps [malloc] as [EF_malloc] (AllocLink.v builds
  that link for ccomp's export of WrapOfWrap.c: [alloc_link_wrapof]).
  - [core_run], [mi_run], [hb_run]: each body's run in every such [ge], at every caller
    continuation [k] with [is_call_cont k], from [EF_malloc]'s outcome ([extcall_malloc_sem]: a
    fresh block [-8, sz) and the size word at -8) and the body's own stores; no premise on
    [external_functions_sem].
  - [alloc_ctor_externals_at]: K38 ([HelperCtor.alloc_ctor_externals]) at [model_sem_at ge k],
    at every such [ge] and [k]; K48 there is its corollary [HelperCtor.alloc_ctor_externals_on_of].
  - [alloc_ctor_externals_model]: the instance at [model_ge] and [Kstop]. *)
Definition malloc_at (ge: genv) : Prop :=
  exists b, Genv.find_symbol ge AllocModelC._malloc = Some b /\
    Genv.find_funct_ptr ge b = Some (External EF_malloc (tulong :: nil) (tptr tvoid) cc_default).

Definition run_at (ge: genv) (k: cont) (f: function) : extcall_sem :=
  fun _ vargs m t v m' =>
    star (stepf function_entry2) ge (Callstate (Internal f) vargs k m) t (Returnstate v k m').

Definition model_sem_at (ge: genv) (k: cont) (name: string) (sg: signature) : extcall_sem :=
  LeanRuntimeContracts.runtime_entry name "lean_alloc_small_object_core"%string sg
    LeanRuntimeHelpers.sig_alloc_small_object_core (run_at ge k AllocModelC.f_lean_alloc_small_object_core)
  (LeanRuntimeContracts.runtime_entry name "lean_inc_heartbeat"%string sg LeanRuntimeContracts.sig_void
    (run_at ge k AllocModelC.f_lean_inc_heartbeat)
  (LeanRuntimeContracts.runtime_entry name "mi_malloc"%string sg LeanRuntimeHelpers.sig_alloc_object
    (run_at ge k AllocModelC.f_mi_malloc)
  LeanRuntimeContracts.empty_sem)).

(** [model_sem]: the model's runs in its own program's global environment [model_ge], back to
    [Kstop]: [model_sem_at] there.  [TopRun.model_sem] spells out the same three entries over
    [model_run], which is [run_at model_ge Kstop] by conversion; [model_sem_top_run] proves the
    two equal. *)
Definition model_sem : string -> signature -> extcall_sem := model_sem_at model_ge Kstop.

Lemma core_run: forall ge k n m m1 b m2 m3 m4, malloc_at ge -> is_call_cont k ->
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_intu n)) = (m1, b) ->
  Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu n)) = Some m2 ->
  Mem.store Mint64 m2 b 0 (Vlong Int64.zero) = Some m3 ->
  Mem.store Mint16unsigned m3 b 4 (Vint n) = Some m4 ->
  star (stepf function_entry2) ge
    (Callstate (Internal AllocModelC.f_lean_alloc_small_object_core) (Vint n :: nil) k m) E0
    (Returnstate (Vptr b Ptrofs.zero) k m4).
Proof.
  intros ge k n m m1 b m2 m3 m4 [bm [FS FF]] K A S1 S2 S3.
  eapply star_left.
  { apply (HelperBodies.entry2 ge AllocModelC.f_lean_alloc_small_object_core (Vint n :: nil) m
      (PTree.set AllocModelC._sz (Vint n)
        (create_undef_temps (fn_temps AllocModelC.f_lean_alloc_small_object_core))));
    entry_side. }
  eapply star_left. { eapply step_seq. }
  eapply star_left. { eapply step_seq. }
  eapply star_trans.
  { eapply HelperBodies.ext_call_star with (vargs := Vptrofs (Ptrofs.of_intu n) :: nil) (t := E0)
      (v := Vptr b Ptrofs.zero) (m' := m2); [exact FS | exact FF | reflexivity | | ].
    - econstructor; [apply eval_Etempvar; lk | rewrite vptrofs_intu; reflexivity | constructor].
    - cbn [external_call]. eapply extcall_malloc_sem_intro; [exact A | exact S1]. }
  eapply star_left. { eapply step_skip_seq. }
  eapply star_left. { eapply step_set. eapply eval_Etempvar. lk. }
  eapply star_left. { eapply step_skip_seq. }
  eapply star_left. { eapply step_seq. }
  eapply star_left.
  { eapply step_assign.
    - apply eval_Ederef. eapply eval_Ecast; [apply eval_Etempvar; lk | reflexivity].
    - apply eval_Econst_long.
    - reflexivity.
    - eapply assign_loc_value; [reflexivity | ]. apply storev0_intro. exact S2. }
  eapply star_left. { eapply step_skip_seq. }
  eapply star_left. { eapply step_seq. }
  eapply star_left.
  { eapply step_assign.
    - apply eval_Ederef. eapply eval_Ecast.
      + eapply eval_Ebinop; [eapply eval_Ecast; [apply eval_Etempvar; lk | reflexivity] |
          apply eval_Econst_int | apply add4].
      + reflexivity.
    - eapply eval_Ecast; [apply eval_Etempvar; lk | reflexivity].
    - reflexivity.
    - eapply assign_loc_value; [reflexivity | ]. apply storev4_intro.
      apply store16_zz. exact S3. }
  eapply star_left. { eapply step_skip_seq. }
  eapply HelperBodies.return_star;
    [first [eapply eval_Ecast; [apply eval_Etempvar; lk | reflexivity] | apply eval_Etempvar; lk] |
     reflexivity | exact K].
  all: first [reflexivity | traceEq].
Qed.

Lemma mi_run: forall ge k n m m1 b m2 m3, malloc_at ge -> is_call_cont k ->
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n)) = (m1, b) ->
  Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 n)) = Some m2 ->
  Mem.store Mint32 m2 b 4 (Vint Int.zero) = Some m3 ->
  star (stepf function_entry2) ge
    (Callstate (Internal AllocModelC.f_mi_malloc) (Vlong n :: nil) k m) E0
    (Returnstate (Vptr b Ptrofs.zero) k m3).
Proof.
  intros ge k n m m1 b m2 m3 [bm [FS FF]] K A S1 S2.
  eapply star_left.
  { apply (HelperBodies.entry2 ge AllocModelC.f_mi_malloc (Vlong n :: nil) m
      (PTree.set AllocModelC._sz (Vlong n) (create_undef_temps (fn_temps AllocModelC.f_mi_malloc))));
    entry_side. }
  eapply star_left. { eapply step_seq. }
  eapply star_left. { eapply step_seq. }
  eapply star_trans.
  { eapply HelperBodies.ext_call_star with (vargs := Vptrofs (Ptrofs.of_int64 n) :: nil) (t := E0)
      (v := Vptr b Ptrofs.zero) (m' := m2); [exact FS | exact FF | reflexivity | | ].
    - econstructor; [apply eval_Etempvar; lk | rewrite vptrofs_of_int64; reflexivity | constructor].
    - cbn [external_call]. eapply extcall_malloc_sem_intro; [exact A | exact S1]. }
  eapply star_left. { eapply step_skip_seq. }
  eapply star_left. { eapply step_set. eapply eval_Etempvar. lk. }
  eapply star_left. { eapply step_skip_seq. }
  eapply star_left. { eapply step_seq. }
  eapply star_left.
  { eapply step_assign.
    - apply eval_Ederef. eapply eval_Ecast.
      + eapply eval_Ebinop; [eapply eval_Ecast; [apply eval_Etempvar; lk | reflexivity] |
          apply eval_Econst_int | apply add4].
      + reflexivity.
    - apply eval_Econst_int.
    - reflexivity.
    - eapply assign_loc_value; [reflexivity | ]. apply storev4_intro. exact S2. }
  eapply star_left. { eapply step_skip_seq. }
  eapply HelperBodies.return_star; [apply eval_Etempvar; lk | reflexivity | exact K].
  all: first [reflexivity | traceEq].
Qed.

Lemma hb_run: forall ge k m, is_call_cont k ->
  star (stepf function_entry2) ge
    (Callstate (Internal AllocModelC.f_lean_inc_heartbeat) nil k m) E0 (Returnstate Vundef k m).
Proof.
  intros ge k m K. eapply star_left.
  { apply (HelperBodies.entry2 ge AllocModelC.f_lean_inc_heartbeat nil m
      (create_undef_temps (fn_temps AllocModelC.f_lean_inc_heartbeat))); entry_side. }
  apply star_one. apply step_skip_call; [exact K | first [reflexivity | vm_compute; reflexivity]].
  first [reflexivity | traceEq].
Qed.

(** ** K38 at the model's runs in every global environment that links them *)
Theorem alloc_ctor_externals_at: forall ge k, malloc_at ge -> is_call_cont k ->
  Bridge.HelperCtor.alloc_ctor_externals (model_sem_at ge k).
Proof.
  intros g k MA K. split; [|split].
  - intros ge n m m1 b m2 m3 m4 _ A S1 S2 S3. unfold model_sem_at.
    rewrite LeanRuntimeContracts.runtime_entry_hit. unfold run_at.
    exact (core_run g k n m m1 b m2 m3 m4 MA K A S1 S2 S3).
  - intros ge m. unfold model_sem_at.
    rewrite LeanRuntimeContracts.runtime_entry_miss by reflexivity.
    rewrite LeanRuntimeContracts.runtime_entry_hit. unfold run_at. exact (hb_run g k m K).
  - intros ge n m m1 b m2 SZ A S1.
    destruct (LeanRuntimeHelpers.alloc_object_header ge n m m1 b m2 SZ A S1) as [m3 [S2 _]].
    exists Int.zero, m3. split; [exact S2|]. unfold model_sem_at.
    rewrite !LeanRuntimeContracts.runtime_entry_miss by reflexivity.
    rewrite LeanRuntimeContracts.runtime_entry_hit. unfold run_at.
    exact (mi_run g k n m m1 b m2 m3 MA K A S1 S2).
Qed.

(** ** TopRun: a second statement of [model_sem] and the forward runs in the model program

  [core_fwd], [mi_fwd] and [hb_fwd] are the instances of [core_run], [mi_run] and [hb_run] at
  [model_ge] and [Kstop]; no proof uses them.  They are kept for the statement gate.
  [TopRun.model_sem] is over the top-level [model_run], which the backward lemmas use. *)
Module TopRun.

Definition model_sem (name: string) (sg: signature) : extcall_sem :=
  LeanRuntimeContracts.runtime_entry name "lean_alloc_small_object_core"%string sg
    LeanRuntimeHelpers.sig_alloc_small_object_core (model_run AllocModelC.f_lean_alloc_small_object_core)
  (LeanRuntimeContracts.runtime_entry name "lean_inc_heartbeat"%string sg LeanRuntimeContracts.sig_void
    (model_run AllocModelC.f_lean_inc_heartbeat)
  (LeanRuntimeContracts.runtime_entry name "mi_malloc"%string sg LeanRuntimeHelpers.sig_alloc_object
    (model_run AllocModelC.f_mi_malloc)
  LeanRuntimeContracts.empty_sem)).

Lemma core_fwd: forall n m m1 b m2 m3 m4,
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_intu n)) = (m1, b) ->
  Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu n)) = Some m2 ->
  Mem.store Mint64 m2 b 0 (Vlong Int64.zero) = Some m3 ->
  Mem.store Mint16unsigned m3 b 4 (Vint n) = Some m4 ->
  star (stepf function_entry2) model_ge
    (Callstate (Internal AllocModelC.f_lean_alloc_small_object_core) (Vint n :: nil) Kstop m) E0
    (Returnstate (Vptr b Ptrofs.zero) Kstop m4).
Proof. intros n m m1 b m2 m3 m4. exact (core_run model_ge Kstop n m m1 b m2 m3 m4 malloc_found I). Qed.

Lemma mi_fwd: forall n m m1 b m2 m3,
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n)) = (m1, b) ->
  Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 n)) = Some m2 ->
  Mem.store Mint32 m2 b 4 (Vint Int.zero) = Some m3 ->
  star (stepf function_entry2) model_ge
    (Callstate (Internal AllocModelC.f_mi_malloc) (Vlong n :: nil) Kstop m) E0
    (Returnstate (Vptr b Ptrofs.zero) Kstop m3).
Proof. intros n m m1 b m2 m3. exact (mi_run model_ge Kstop n m m1 b m2 m3 malloc_found I). Qed.

Lemma hb_fwd: forall m,
  star (stepf function_entry2) model_ge
    (Callstate (Internal AllocModelC.f_lean_inc_heartbeat) nil Kstop m) E0 (Returnstate Vundef Kstop m).
Proof. intro m. exact (hb_run model_ge Kstop m I). Qed.

End TopRun.

Lemma model_sem_top_run: forall name sg, TopRun.model_sem name sg = model_sem name sg.
Proof. reflexivity. Qed.

(** ** K38 at the model *)
Theorem alloc_ctor_externals_model: Bridge.HelperCtor.alloc_ctor_externals model_sem.
Proof. exact (alloc_ctor_externals_at model_ge Kstop malloc_found I). Qed.

(** ** The linkage premises

  [alloc_ctor_call name sg vargs]: the calls K38 asks about, by name, signature and arguments.
  - [lean_alloc_small_object_core] at [sig_alloc_small_object_core] with one [Vint n] where
    [small_object_size_ok n]: [n] a positive multiple of [LEAN_OBJECT_SIZE_DELTA] (8) of at most
    [MI_SMALL_SIZE_MAX] (128 * 8), as lean.h:499-500 requires and as [lean_alloc_small_object]
    calls it (lean.h:512-514).  A size such as 9 is outside.
  - [lean_inc_heartbeat] at [sig_void] with no argument.
  - [mi_malloc] at [sig_alloc_object] with one [Vlong n] where [lean_object_size <= n] (as an
    unsigned pointer-sized value).  This is the domain of K38's [mi_malloc_layout]
    (LeanRuntimeHelpers.v), which is wider than the calls [lean_alloc_small_object] makes
    (lean.h:517: 8-aligned sizes above [MI_SMALL_SIZE_MAX] and below 2^32); [alloc_ctor_call_on]
    (last section) is the domain with [mi_malloc] at those sizes only, for K38 with that
    field narrowed ([alloc_ctor_externals_on]).
  The global environment and the input memory are not restricted: K38 quantifies over both. *)
Definition alloc_ctor_call (name: string) (sg: signature) (vargs: list val) : Prop :=
  (name = "lean_alloc_small_object_core"%string /\ sg = LeanRuntimeHelpers.sig_alloc_small_object_core /\
     exists n, vargs = Vint n :: nil /\ LeanRuntimeHelpers.small_object_size_ok n = true) \/
  (name = "lean_inc_heartbeat"%string /\ sg = LeanRuntimeContracts.sig_void /\ vargs = nil) \/
  (name = "mi_malloc"%string /\ sg = LeanRuntimeHelpers.sig_alloc_object /\
     exists n, vargs = Vlong n :: nil /\ lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n)).

(** [model_linked_on sem]: at every call of [alloc_ctor_call], every run of the model is a run
    of [sem], with the same global environment, arguments, trace, result, input memory and
    output memory.  It is exact-outcome containment on CompCert memory on that domain only: it
    asks nothing at other names, signatures or arguments.  On the domain the model's run from
    [m] ends in exactly the memory that K38 names: [m] with a fresh block from [Mem.alloc] at
    [-8, sz), the size word at -8 and the header stores ([core_run], [mi_run] at [model_ge] and
    [Kstop]), or [m] itself for the heartbeat ([hb_run]).  The runtime's other state is outside
    the relation ([visible], [model_linked_on_visible]). *)
Definition model_linked_on (sem: string -> signature -> extcall_sem) : Prop :=
  forall name sg ge vargs m t v m', alloc_ctor_call name sg vargs ->
    model_sem name sg ge vargs m t v m' -> sem name sg ge vargs m t v m'.

(** K38 at every semantics that contains the model's runs at the calls K38 asks about. *)
Theorem alloc_ctor_externals_of_model_on: forall sem,
  model_linked_on sem -> Bridge.HelperCtor.alloc_ctor_externals sem.
Proof.
  intros sem L. destruct alloc_ctor_externals_model as [C [H M]]. split; [|split].
  - intros ge n m m1 b m2 m3 m4 SZ A S1 S2 S3. apply L.
    + unfold alloc_ctor_call. left.
      split; [reflexivity | split; [reflexivity | exists n; split; [reflexivity | exact SZ]]].
    + exact (C ge n m m1 b m2 m3 m4 SZ A S1 S2 S3).
  - intros ge m. apply L.
    + unfold alloc_ctor_call. right. left. split; [reflexivity | split; reflexivity].
    + apply H.
  - intros ge n m m1 b m2 SZ A S1. destruct (M ge n m m1 b m2 SZ A S1) as [w [m3 [S2 X]]].
    exists w, m3. split; [exact S2 | apply L; [| exact X]].
    unfold alloc_ctor_call. right. right.
    split; [reflexivity | split; [reflexivity | exists n; split; [reflexivity | exact SZ]]].
Qed.

(** [model_linked sem] (K46): every run of the model's three functions is a run of [sem], at
    every argument, with the same global environment, arguments, trace, result, input memory
    and output memory: exact-outcome containment on CompCert memory with no restriction to the
    calls K38 asks about (a core size such as 9 included).  It implies [model_linked_on]. *)
Definition model_linked (sem: string -> signature -> extcall_sem) : Prop :=
  forall name sg ge vargs m t v m',
    model_sem name sg ge vargs m t v m' -> sem name sg ge vargs m t v m'.

Lemma model_linked_on_of: forall sem, model_linked sem -> model_linked_on sem.
Proof. intros sem L name sg ge vargs m t v m' _. exact (L name sg ge vargs m t v m'). Qed.

Corollary alloc_ctor_externals_of_model: forall sem,
  model_linked sem -> Bridge.HelperCtor.alloc_ctor_externals sem.
Proof. intros sem L. exact (alloc_ctor_externals_of_model_on sem (model_linked_on_of sem L)). Qed.

(** ** The model's runs: backward (every run is a run of the specification) *)
Definition core_model_spec (args: list val) : option (ptrofs * list (memory_chunk * Z * val)) :=
  match args with
  | Vint n :: nil =>
      Some (Ptrofs.of_intu n, (Mint64, 0, Vlong (Int64.repr 0)) :: (Mint16unsigned, 4, Vint n) :: nil)
  | _ => None
  end.

Lemma core_model_spec_args: forall args r, core_model_spec args = Some r -> Forall LeanRuntimeContracts.numeric args.
Proof.
  unfold core_model_spec; intros args r S.
  destruct args as [|[] []]; try discriminate. repeat constructor.
Qed.

Lemma core_model_spec_stores: forall args sz l,
  core_model_spec args = Some (sz, l) -> LeanRuntimeContracts.stores_numeric l.
Proof.
  unfold core_model_spec; intros args sz l S.
  destruct args as [|[] []]; inv S. repeat constructor.
Qed.

Definition spec_sem (name: string) (sg: signature) : extcall_sem :=
  LeanRuntimeContracts.runtime_entry name "lean_alloc_small_object_core"%string sg
    LeanRuntimeHelpers.sig_alloc_small_object_core (LeanRuntimeContracts.alloc_init_sem core_model_spec)
  (LeanRuntimeContracts.runtime_entry name "lean_inc_heartbeat"%string sg LeanRuntimeContracts.sig_void
    (LeanRuntimeContracts.readonly_sem (LeanRuntimeHelpers.void_result 0))
  (LeanRuntimeContracts.runtime_entry name "mi_malloc"%string sg LeanRuntimeHelpers.sig_alloc_object
    (LeanRuntimeContracts.alloc_init_sem LeanRuntimeHelpers.alloc_object_spec)
  LeanRuntimeContracts.empty_sem)).

Lemma spec_sem_properties: forall name sg, extcall_properties (spec_sem name sg) sg.
Proof.
  intros name sg. unfold spec_sem.
  apply LeanRuntimeContracts.runtime_entry_ok.
  { apply (LeanRuntimeContracts.alloc_init_sem_ok core_model_spec core_model_spec_args
      core_model_spec_stores). reflexivity. }
  apply LeanRuntimeContracts.runtime_entry_ok.
  { apply (LeanRuntimeHelpers.void_result_ok 0). reflexivity. }
  apply LeanRuntimeContracts.runtime_entry_ok.
  { apply LeanRuntimeHelpers.alloc_object_ok. reflexivity. }
  apply LeanRuntimeContracts.empty_sem_ok.
Qed.

Ltac eqs H := match type of H with
  | ?x = _ => is_var x; subst x
  | _ = ?x => is_var x; subst x
  | _ => inversion H; clear H; subst
  end.

Ltac go1 :=
  match goal with
  | H: Some _ = Some _ |- _ => inversion H; clear H; subst
  | H: _ :: _ = _ :: _ |- _ => inversion H; clear H; subst
  | H: Vint _ = Vint _ |- _ => inversion H; clear H; subst
  | H: Vlong _ = Vlong _ |- _ => inversion H; clear H; subst
  | H: Vptr _ _ = Vptr _ _ |- _ => inversion H; clear H; subst
  | H: is_call_cont (Kseq _ _) |- _ => destruct H
  | H: is_call_cont (Kcall _ _ _ _ _) |- _ => destruct H
  | H: context [typeof ?a] |- _ => progress cbn [typeof] in H
  | H: context [fn_return ?f] |- _ => progress cbn [fn_return AllocModelC.f_lean_alloc_small_object_core
       AllocModelC.f_mi_malloc AllocModelC.f_lean_inc_heartbeat] in H
  | H: alloc_variables _ _ _ _ _ _ |- _ => cbn [fn_vars AllocModelC.f_lean_alloc_small_object_core
       AllocModelC.f_mi_malloc AllocModelC.f_lean_inc_heartbeat] in H; inversion H; clear H; subst
  | H: bind_parameter_temps _ ?vs _ = Some _ |- _ =>
      is_var vs; cbn [fn_params fn_temps AllocModelC.f_lean_alloc_small_object_core
       AllocModelC.f_mi_malloc AllocModelC.f_lean_inc_heartbeat] in H;
      destruct vs as [|? [|? ?]]; cbn [bind_parameter_temps] in H; try discriminate H
  | H: function_entry2 _ _ _ _ _ _ _ |- _ => inversion H; clear H; subst
  | H: PTree.get _ empty_env = Some _ |- _ => unfold empty_env in H; rewrite PTree.gempty in H; discriminate H
  | H: PTree.get _ (set_opttemp _ _ _) = _ |- _ => progress cbn [set_opttemp] in H
  | H: PTree.get ?i (PTree.set ?i _ _) = _ |- _ => rewrite PTree.gss in H
  | H: PTree.get ?j (PTree.set ?i _ _) = _ |- _ =>
      rewrite PTree.gso in H by (let E := fresh in intro E; vm_compute in E; discriminate E)
  | H: eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inversion H
  | H: eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inversion H
  | H: eval_lvalue _ _ _ _ (Econst_long _ _) _ _ _ |- _ => inversion H
  | H: eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inversion H
  | H: eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inversion H
  | H: eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inversion H; clear H; subst
  | H: eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ => inversion H; clear H; subst
  | H: eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inversion H; clear H; subst
  | H: eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inversion H; clear H; subst
  | H: eval_expr _ _ _ _ (Econst_long _ _) _ |- _ => inversion H; clear H; subst
  | H: eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inversion H; clear H; subst
  | H: eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inversion H; clear H; subst
  | H: eval_expr _ _ _ _ (Evar _ _) _ |- _ => inversion H; clear H; subst
  | H: eval_exprlist _ _ _ _ (_ :: _) _ _ |- _ => inversion H; clear H; subst
  | H: eval_exprlist _ _ _ _ nil _ _ |- _ => inversion H; clear H; subst
  | H: deref_loc (Tfunction _ _ _) _ _ _ _ _ |- _ => inversion H; clear H; subst
  | H: access_mode (Tfunction _ _ _) = _ |- _ => solve [simpl in H; discriminate H]
  | H: type_is_volatile (Tfunction _ _ _) = true |- _ => solve [simpl in H; discriminate H]
  | H: classify_fun _ = fun_case_f _ _ _ |- _ => cbn [classify_fun] in H; inversion H; clear H; subst
  | H: type_of_fundef _ = _ |- _ => clear H
  | H: Genv.find_symbol _ _ = Some _ |- _ => vm_compute in H; inversion H; clear H; subst
  | H: Genv.find_funct _ (Vptr _ _) = Some _ |- _ => vm_compute in H; inversion H; clear H; subst
  | H: external_call EF_malloc _ _ _ _ _ _ |- _ => progress cbn [external_call] in H
  | H: extcall_malloc_sem _ _ _ _ _ _ |- _ =>
      apply malloc_inv in H; destruct H as (? & ? & ? & ? & ? & ? & ? & ?); subst
  | H: sem_cast (Vptr _ _) (tptr _) (tptr _) _ = Some _ |- _ => apply cast_pp_inv in H; eqs H
  | H: sem_cast _ tuint tulong _ = Some (Vlong _) |- _ =>
      apply cast_ui2l_inv in H; destruct H as (? & ? & ?); subst
  | H: sem_cast (Vlong _) tulong tulong _ = Some _ |- _ => apply cast_ll_inv' in H; eqs H
  | H: sem_cast _ tulong tulong _ = Some (Vlong _) |- _ => apply cast_ll_inv in H; eqs H
  | H: sem_cast (Vint _) tuint tuint _ = Some _ |- _ => apply cast_uu_inv in H; eqs H
  | H: sem_cast (Vint _) tuint tushort _ = Some _ |- _ => apply cast_u16_inv in H; eqs H
  | H: sem_cast (Vint _) tushort tushort _ = Some _ |- _ => apply cast_us16_inv in H; eqs H
  | H: sem_cast _ _ _ _ = Some (Vlong _) |- _ =>
      first [apply cast_ui2l_inv in H; destruct H as (? & ? & ?); subst | apply cast_ll_inv in H; eqs H]
  | H: sem_binary_operation _ Oadd (Vptr _ Ptrofs.zero) (tptr tschar) (Vint (Int.repr 4)) tint _ = Some _ |- _ =>
      rewrite add4 in H
  | H: assign_loc _ tulong _ _ _ _ _ _ |- _ =>
      pose proof (assign_inv _ _ Mint64 _ _ _ _ _ H eq_refl); clear H
  | H: assign_loc _ tuint _ _ _ _ _ _ |- _ =>
      pose proof (assign_inv _ _ Mint32 _ _ _ _ _ H eq_refl); clear H
  | H: assign_loc _ tushort _ _ _ _ _ _ |- _ =>
      pose proof (assign_inv _ _ Mint16unsigned _ _ _ _ _ H eq_refl); clear H
  | H: Mem.storev _ _ (Vptr _ Ptrofs.zero) _ = Some _ |- _ => rewrite storev0 in H
  | H: Mem.storev _ _ (Vptr _ (Ptrofs.repr _)) _ = Some _ |- _ => rewrite storev_at in H by lia
  | H: Mem.free_list _ (blocks_of_env _ empty_env) = Some _ |- _ => apply free_list_empty in H; subst
  | H: star _ _ (State _ (fn_body _) _ _ _ _) _ _ |- _ => progress cbn [fn_body AllocModelC.f_lean_alloc_small_object_core
       AllocModelC.f_mi_malloc AllocModelC.f_lean_inc_heartbeat] in H
  | H: star _ _ (Returnstate _ (call_cont _) _) _ _ |- _ => progress cbn [call_cont] in H
  | H: stepf _ _ _ _ _ |- _ => unfold stepf in H; inversion H; clear H; subst
  | H: star _ _ (Callstate (Internal _) _ _ _) _ _ |- _ => inversion H; clear H; subst
  | H: star _ _ (Callstate (External _ _ _ _) _ _ _) _ _ |- _ => inversion H; clear H; subst
  | H: star _ _ (State _ _ _ _ _ _) _ _ |- _ => inversion H; clear H; subst
  | H: star _ _ (Returnstate _ _ _) _ _ |- _ => inversion H; clear H; subst
  end.

(** [go1] at a [ge] given by [malloc_at]: [FS] and [FF] are the
    symbol and the function of [malloc] in [ge], so that the call to [malloc] is found without
    computing in [ge]. *)
Ltac go1_at FS FF := match goal with
  | H: Genv.find_symbol _ _ = Some _ |- _ => rewrite <- FS in H; inversion H; clear H; subst
  | H: Genv.find_funct _ (Vptr _ Ptrofs.zero) = Some _ |- _ =>
      rewrite Genv.find_funct_find_funct_ptr, FF in H; inversion H; clear H; subst
  | _ => go1
  end.

(** [core_back_at]: every run of the core's body in a [ge] with [malloc_at ge], from its call
    with the caller continuation [Kstop] to its return, meets [core_model_spec] (every such [ge]);
    [core_back] is its instance at [model_ge]. *)
Lemma core_back_at: forall ge ge0 vargs m t v m', malloc_at ge ->
  run_at ge Kstop AllocModelC.f_lean_alloc_small_object_core ge0 vargs m t v m' ->
  LeanRuntimeContracts.alloc_init_sem core_model_spec ge0 vargs m t v m'.
Proof.
  intros ge ge0 vargs m t v m' [bm [FS FF]] H. symmetry in FS. unfold run_at in H.
  repeat (go1_at FS FF).
  rewrite ?of_int64_intu in *.
  repeat match goal with H: Mem.store Mint16unsigned _ _ _ (Vint (Int.zero_ext 16 _)) = _ |- _ =>
    rewrite Mem.store_int16_zero_ext in H end.
  match goal with
  | A: Mem.alloc _ _ _ = _, S1: Mem.store Mptr _ _ _ _ = Some _, S2: Mem.store Mint64 _ _ _ _ = Some _,
    S3: Mem.store Mint16unsigned _ _ _ _ = Some _ |- _ =>
    eapply LeanRuntimeContracts.alloc_init_sem_intro; [reflexivity | exact A |
      eapply store_list3; [exact S1 | exact S2 | exact S3]]
  end.
Qed.

Lemma core_back: forall ge0 vargs m t v m',
  model_run AllocModelC.f_lean_alloc_small_object_core ge0 vargs m t v m' ->
  LeanRuntimeContracts.alloc_init_sem core_model_spec ge0 vargs m t v m'.
Proof. intros ge0 vargs m t v m' H. exact (core_back_at model_ge ge0 vargs m t v m' malloc_found H). Qed.

(** [mi_back_at] and [hb_back_at]: the same for the bodies of
    [mi_malloc] and of the heartbeat, every run in a [ge] with [malloc_at ge] (the heartbeat's
    body calls nothing: every [ge]) back to [Kstop]; [mi_back] and [hb_back] are their
    instances at [model_ge]. *)
Lemma mi_back_at: forall ge ge0 vargs m t v m', malloc_at ge ->
  run_at ge Kstop AllocModelC.f_mi_malloc ge0 vargs m t v m' ->
  LeanRuntimeContracts.alloc_init_sem LeanRuntimeHelpers.alloc_object_spec ge0 vargs m t v m'.
Proof.
  intros ge ge0 vargs m t v m' [bm [FS FF]] H. symmetry in FS. unfold run_at in H.
  repeat (go1_at FS FF).
  match goal with
  | A: Mem.alloc _ _ _ = _, S1: Mem.store Mptr _ _ _ _ = Some _, S2: Mem.store Mint32 _ _ _ _ = Some _ |- _ =>
    eapply LeanRuntimeContracts.alloc_init_sem_intro; [reflexivity | exact A |
      eapply store_list2; [exact S1 | exact S2]]
  end.
Qed.

Lemma hb_back_at: forall ge ge0 vargs m t v m',
  run_at ge Kstop AllocModelC.f_lean_inc_heartbeat ge0 vargs m t v m' ->
  LeanRuntimeContracts.readonly_sem (LeanRuntimeHelpers.void_result 0) ge0 vargs m t v m'.
Proof.
  intros ge ge0 vargs m t v m' H. unfold run_at in H.
  repeat go1.
  apply LeanRuntimeContracts.readonly_sem_intro. reflexivity.
Qed.

Lemma mi_back: forall ge0 vargs m t v m',
  model_run AllocModelC.f_mi_malloc ge0 vargs m t v m' ->
  LeanRuntimeContracts.alloc_init_sem LeanRuntimeHelpers.alloc_object_spec ge0 vargs m t v m'.
Proof. intros ge0 vargs m t v m' H. exact (mi_back_at model_ge ge0 vargs m t v m' malloc_found H). Qed.

Lemma hb_back: forall ge0 vargs m t v m',
  model_run AllocModelC.f_lean_inc_heartbeat ge0 vargs m t v m' ->
  LeanRuntimeContracts.readonly_sem (LeanRuntimeHelpers.void_result 0) ge0 vargs m t v m'.
Proof. intros ge0 vargs m t v m' H. exact (hb_back_at model_ge ge0 vargs m t v m' H). Qed.

Lemma model_in_spec: model_linked spec_sem.
Proof.
  intros name sg ge vargs m t v m'.
  unfold model_sem, model_sem_at, spec_sem, LeanRuntimeContracts.runtime_entry.
  destruct (String.eqb name "lean_alloc_small_object_core"%string);
    [destruct (signature_eq sg LeanRuntimeHelpers.sig_alloc_small_object_core); [apply core_back | auto] |].
  destruct (String.eqb name "lean_inc_heartbeat"%string);
    [destruct (signature_eq sg LeanRuntimeContracts.sig_void); [apply hb_back | auto] |].
  destruct (String.eqb name "mi_malloc"%string);
    [destruct (signature_eq sg LeanRuntimeHelpers.sig_alloc_object); [apply mi_back | auto] |].
  auto.
Qed.

(** ** Non-vacuity of [model_linked] (meeting [extcall_properties] at every name) *)
Theorem model_linked_satisfiable: exists ES: string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\ model_linked ES.
Proof. exists spec_sem. split; [exact spec_sem_properties | exact model_in_spec]. Qed.

(** K38 at one semantics that meets [extcall_properties] and contains the model's runs. *)
Corollary alloc_ctor_externals_model_satisfiable: exists ES: string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\ model_linked ES /\
  Bridge.HelperCtor.alloc_ctor_externals ES.
Proof.
  exists spec_sem. split; [exact spec_sem_properties|].
  split; [exact model_in_spec | exact (alloc_ctor_externals_of_model spec_sem model_in_spec)].
Qed.

(** Non-vacuity of [model_linked_on]: the same [spec_sem]. *)
Theorem model_linked_on_satisfiable: exists ES: string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\ model_linked_on ES.
Proof.
  exists spec_sem. split; [exact spec_sem_properties | exact (model_linked_on_of spec_sem model_in_spec)].
Qed.

(** [model_linked_on] is not true of every family: the family with no outcome at all fails it
    at the heartbeat. *)
Lemma model_linked_on_refused_empty: ~ model_linked_on (fun _ _ => LeanRuntimeContracts.empty_sem).
Proof.
  intro L. destruct alloc_ctor_externals_model as [_ [H _]].
  exact (L "lean_inc_heartbeat"%string LeanRuntimeContracts.sig_void
    (Genv.to_senv (Genv.empty_genv unit unit nil)) nil Mem.empty E0 Vundef Mem.empty
    (or_intror (or_introl (conj eq_refl (conj eq_refl eq_refl))))
    (H (Genv.to_senv (Genv.empty_genv unit unit nil)) Mem.empty)).
Qed.

(** ** The runtime's other state

  The linked runtime's three functions also act on state that is not CompCert memory: the
  thread-local heartbeat counter ([lean_inc_heartbeat] and the core add 1 to it) and mimalloc's
  thread-local heaps, segments, pages and free lists.  [runtime_sem R] is a runtime whose calls
  relate CompCert memory and a private state [R]; [visible rt] is the external semantics a
  CompCert program sees, which has no [R]: a run from [m] to [m'] at the given arguments, trace
  and result when [rt] makes it from every private state [r] (to some [r']).  The private state
  is outside every relation of this file: [model_linked_on (visible rt)] asks that, at each call
  of [alloc_ctor_call] and from every private state, the runtime can end in the model's CompCert
  memory, trace and result, and it says nothing of [R] ([model_linked_on_visible]).  How the
  object code's address space is read as CompCert memory (mimalloc's free pages are no block of
  [mem]; a returned block is a fresh one) is the abstraction under the TRUST row, not a theorem
  here. *)
Definition runtime_sem (R: Type) : Type :=
  string -> signature -> Senv.t -> list val -> mem -> R -> trace -> val -> mem -> R -> Prop.

Definition visible {R: Type} (rt: runtime_sem R) : string -> signature -> extcall_sem :=
  fun name sg ge vargs m t v m' => forall r, exists r', rt name sg ge vargs m r t v m' r'.

Lemma model_linked_on_visible: forall (R: Type) (rt: runtime_sem R),
  (forall name sg ge vargs m t v m', alloc_ctor_call name sg vargs ->
     model_sem name sg ge vargs m t v m' -> forall r, exists r', rt name sg ge vargs m r t v m' r') ->
  model_linked_on (visible rt).
Proof. intros R rt H. exact H. Qed.

Lemma extcall_properties_iff: forall (s1 s2: extcall_sem) sg,
  (forall ge vargs m t v m', s1 ge vargs m t v m' -> s2 ge vargs m t v m') ->
  (forall ge vargs m t v m', s2 ge vargs m t v m' -> s1 ge vargs m t v m') ->
  extcall_properties s1 sg -> extcall_properties s2 sg.
Proof.
  intros s1 s2 sg F B [WT SP VB MP RO ME MI TL RC DT]. constructor.
  - intros ge vargs m1 t vres m2 H. exact (WT _ _ _ _ _ _ (B _ _ _ _ _ _ H)).
  - intros ge1 ge2 vargs m1 t vres m2 Q H. exact (F _ _ _ _ _ _ (SP _ _ _ _ _ _ _ Q (B _ _ _ _ _ _ H))).
  - intros ge vargs m1 t vres m2 b H. exact (VB _ _ _ _ _ _ b (B _ _ _ _ _ _ H)).
  - intros ge vargs m1 t vres m2 b ofs p H. exact (MP _ _ _ _ _ _ b ofs p (B _ _ _ _ _ _ H)).
  - intros ge vargs m1 t vres m2 b ofs n bytes H. exact (RO _ _ _ _ _ _ b ofs n bytes (B _ _ _ _ _ _ H)).
  - intros ge vargs m1 t vres m2 m1' vargs' H X Y.
    destruct (ME _ _ _ _ _ _ _ _ (B _ _ _ _ _ _ H) X Y) as (v' & m2' & A & Rest).
    exists v', m2'. split; [exact (F _ _ _ _ _ _ A) | exact Rest].
  - intros ge1 ge2 vargs m1 t vres m2 f m1' vargs' Sy H X Y.
    destruct (MI _ _ _ _ _ _ _ _ _ _ Sy (B _ _ _ _ _ _ H) X Y) as (f' & v' & m2' & A & Rest).
    exists f', v', m2'. split; [exact (F _ _ _ _ _ _ A) | exact Rest].
  - intros ge vargs m t vres m' H. exact (TL _ _ _ _ _ _ (B _ _ _ _ _ _ H)).
  - intros ge vargs m t1 vres1 m1 t2 H Q.
    destruct (RC _ _ _ _ _ _ _ (B _ _ _ _ _ _ H) Q) as (v2 & m2 & A).
    exists v2, m2. exact (F _ _ _ _ _ _ A).
  - intros ge vargs m t1 vres1 m1 t2 vres2 m2 H1 H2.
    exact (DT _ _ _ _ _ _ _ _ _ (B _ _ _ _ _ _ H1) (B _ _ _ _ _ _ H2)).
Qed.

(** The heartbeat counter as the private state: the core and [lean_inc_heartbeat] add 1 to it,
    [mi_malloc] and every other name keep it.  The CompCert-memory part is [spec_sem]. *)
Definition heartbeat_step (name: string) (r: Z) : Z :=
  if String.eqb name "lean_inc_heartbeat"%string then r + 1
  else if String.eqb name "lean_alloc_small_object_core"%string then r + 1 else r.

Definition counter_runtime : runtime_sem Z :=
  fun name sg ge vargs m r t v m' r' => spec_sem name sg ge vargs m t v m' /\ r' = heartbeat_step name r.

Lemma visible_counter: forall name sg ge vargs m t v m',
  visible counter_runtime name sg ge vargs m t v m' <-> spec_sem name sg ge vargs m t v m'.
Proof.
  intros name sg ge vargs m t v m'. split.
  - intro X. destruct (X 0) as [r' [Q _]]. exact Q.
  - intros Q r. exists (heartbeat_step name r). split; [exact Q | reflexivity].
Qed.

(** [model_linked_on] at a runtime with a private state: [visible counter_runtime] meets
    [extcall_properties] at every name and signature and contains the model's runs at the calls
    of [alloc_ctor_call] from every counter value, while its heartbeat adds 1 to the counter. *)
Theorem model_linked_on_counter:
  (forall name sg, extcall_properties (visible counter_runtime name sg) sg) /\
  model_linked_on (visible counter_runtime).
Proof.
  split.
  - intros name sg. apply (extcall_properties_iff (spec_sem name sg)).
    + intros ge vargs m t v m' Q. exact (proj2 (visible_counter name sg ge vargs m t v m') Q).
    + intros ge vargs m t v m' Q. exact (proj1 (visible_counter name sg ge vargs m t v m') Q).
    + apply spec_sem_properties.
  - apply model_linked_on_visible. intros name sg ge vargs m t v m' _ X r.
    exists (heartbeat_step name r). split; [exact (model_in_spec name sg ge vargs m t v m' X) | reflexivity].
Qed.

(** K38 at that runtime. *)
Corollary alloc_ctor_externals_counter: Bridge.HelperCtor.alloc_ctor_externals (visible counter_runtime).
Proof. exact (alloc_ctor_externals_of_model_on _ (proj2 model_linked_on_counter)). Qed.

(** ** K48 at the runtime model

  K48 ([HelperCtor.alloc_ctor_externals_on]: K38 with its [mi_malloc] field only at the sizes
  lean.h:517 passes, [HelperCtor.mi_malloc_size_ok]) and the chain of [lean_alloc_ctor]'s body
  under it ([HelperCtor.alloc_ctor_chain_on]) are in HelperCtor.v, where
  [alloc_ctor_chain_ext] is its corollary.  Here:
  - [model_linked_ctor]: K47's [model_linked_on] at [alloc_ctor_call_on], the calls of
    [alloc_ctor_call] with [mi_malloc] at [mi_malloc_size_ok] only.
    [alloc_ctor_externals_on_of_model_ctor] gives [alloc_ctor_externals_on] from it and
    [model_linked_ctor_of_on] gives it from K47.
  - Non-vacuity: [model_linked_ctor_counter] and [alloc_ctor_externals_on_satisfiable] at
    [visible counter_runtime], which meets [extcall_properties] at every name and signature;
    [alloc_ctor_externals_on_refused_empty]: the family with no outcome fails
    [alloc_ctor_externals_on]. *)
Import Bridge.HelperBodies Bridge.HelperAlloc Bridge.HelperCtor.

(** The calls of [alloc_ctor_call] with [mi_malloc] at lean.h:517's sizes only. *)
Definition alloc_ctor_call_on (name: string) (sg: signature) (vargs: list val) : Prop :=
  (name = "lean_alloc_small_object_core"%string /\ sg = LeanRuntimeHelpers.sig_alloc_small_object_core /\
     exists n, vargs = Vint n :: nil /\ LeanRuntimeHelpers.small_object_size_ok n = true) \/
  (name = "lean_inc_heartbeat"%string /\ sg = LeanRuntimeContracts.sig_void /\ vargs = nil) \/
  (name = "mi_malloc"%string /\ sg = LeanRuntimeHelpers.sig_alloc_object /\
     exists n, vargs = Vlong n :: nil /\ mi_malloc_size_ok n = true).

Lemma alloc_ctor_call_on_call: forall name sg vargs,
  alloc_ctor_call_on name sg vargs -> alloc_ctor_call name sg vargs.
Proof.
  intros name sg vargs C0. unfold alloc_ctor_call_on in C0. unfold alloc_ctor_call.
  destruct C0 as [C|[H|(NM & SG & n & V & OK)]].
  - left. exact C.
  - right. left. exact H.
  - right. right. split; [exact NM|]. split; [exact SG|].
    exists n. split; [exact V | exact (mi_malloc_size_ok_size n OK)].
Qed.

(** [model_linked_on] (K47) at [alloc_ctor_call_on]. *)
Definition model_linked_ctor (sem: string -> signature -> extcall_sem) : Prop :=
  forall name sg ge vargs m t v m', alloc_ctor_call_on name sg vargs ->
    model_sem name sg ge vargs m t v m' -> sem name sg ge vargs m t v m'.

Lemma model_linked_ctor_of_on: forall sem, model_linked_on sem -> model_linked_ctor sem.
Proof.
  intros sem L name sg ge vargs m t v m' C.
  exact (L name sg ge vargs m t v m' (alloc_ctor_call_on_call name sg vargs C)).
Qed.

Theorem alloc_ctor_externals_on_of_model_ctor: forall sem,
  model_linked_ctor sem -> alloc_ctor_externals_on sem.
Proof.
  intros sem L. destruct alloc_ctor_externals_model as [C [H M]]. split; [|split].
  - intros ge n m m1 b m2 m3 m4 SZ A S1 S2 S3. apply L.
    + unfold alloc_ctor_call_on. left.
      split; [reflexivity | split; [reflexivity | exists n; split; [reflexivity | exact SZ]]].
    + exact (C ge n m m1 b m2 m3 m4 SZ A S1 S2 S3).
  - intros ge m. apply L.
    + unfold alloc_ctor_call_on. right. left. split; [reflexivity | split; reflexivity].
    + apply H.
  - intros ge n m m1 b m2 OK A S1.
    destruct (M ge n m m1 b m2 (mi_malloc_size_ok_size n OK) A S1) as [w [m3 [S2 X]]].
    exists w, m3. split; [exact S2 | apply L; [| exact X]].
    unfold alloc_ctor_call_on. right. right.
    split; [reflexivity | split; [reflexivity | exists n; split; [reflexivity | exact OK]]].
Qed.

(** NON-VACUITY of [model_linked_ctor] and [alloc_ctor_externals_on]: [visible
    counter_runtime] meets [extcall_properties] at every name and signature and both. *)
Theorem model_linked_ctor_counter:
  (forall name sg, extcall_properties (visible counter_runtime name sg) sg) /\
  model_linked_ctor (visible counter_runtime).
Proof.
  exact (conj (proj1 model_linked_on_counter) (model_linked_ctor_of_on _ (proj2 model_linked_on_counter))).
Qed.

Theorem alloc_ctor_externals_on_satisfiable: exists ES: string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\ alloc_ctor_externals_on ES.
Proof.
  exists (visible counter_runtime).
  exact (conj (proj1 model_linked_on_counter)
    (alloc_ctor_externals_on_of_model_ctor _ (proj2 model_linked_ctor_counter))).
Qed.

(** [alloc_ctor_externals_on] is not true of every family: the family with no outcome fails it
    at the heartbeat. *)
Lemma alloc_ctor_externals_on_refused_empty:
  ~ alloc_ctor_externals_on (fun _ _ => LeanRuntimeContracts.empty_sem).
Proof.
  unfold not, alloc_ctor_externals_on. intros (_ & H & _).
  exact (H (Genv.to_senv (Genv.empty_genv unit unit nil)) Mem.empty).
Qed.

(** ** K49: the runtime model with [mi_malloc] allowed to fail

  K47 ([model_linked_on]) asks every run of the model at the calls of [alloc_ctor_call] to be a
  run of [sem], so [sem]'s [mi_malloc] has the model's outcome (a fresh block) at every size from
  [lean_object_size] and every memory.  The real [mi_malloc] returns [NULL] when mimalloc
  cannot get memory, and lean.h:518 then calls [lean_internal_panic_out_of_memory]
  ([LEAN_NORETURN]).  [model_linked_oom sem] (K49) admits that outcome:
  - at the core and the heartbeat, K47 unchanged: every run of the model is a run of [sem];
  - at [mi_malloc] on K38's domain ([lean_object_size <= sz]): [sem] has a run (progress), and
    every run of [sem] is a run of the model or returns [NULL] ([Vnullptr]) with no event and
    the memory unchanged ([alloc_null]).
  [model_linked_oom_of_on]: K47 implies K49 at every family that meets [extcall_properties] (by
  [ec_determ], [sem]'s only [mi_malloc] outcome is then the model's).  [model_linked_oom_fields]:
  what K49 gives, K38's core and heartbeat fields and at [mi_malloc] a run, each run being the
  contract's layout ([alloc_init_sem alloc_object_spec], K38's [mi_malloc_layout]) or [NULL].
  Non-vacuity ([model_linked_oom_satisfiable]): [spec_sem] meets K47 and K49; [oom_sem], whose
  [mi_malloc] always returns [NULL], meets K49 and not K47 ([oom_not_linked_on]); both meet
  [extcall_properties] at every name and signature.  lean.h:518's [NULL] branch: the last section;
  the chain of [lean_alloc_ctor]'s whole body under K49 is OPEN. *)
Definition alloc_null (m: mem) (t: trace) (v: val) (m': mem) : Prop :=
  t = E0 /\ v = Vnullptr /\ m' = m.

Definition model_linked_oom (sem: string -> signature -> extcall_sem) : Prop :=
  (forall name sg ge vargs m t v m', alloc_ctor_call name sg vargs -> name <> "mi_malloc"%string ->
     model_sem name sg ge vargs m t v m' -> sem name sg ge vargs m t v m') /\
  (forall ge n m, lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
     (exists t v m', sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object ge (Vlong n :: nil) m t v m') /\
     (forall t v m', sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object ge (Vlong n :: nil) m t v m' ->
        model_sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object ge (Vlong n :: nil) m t v m' \/
        alloc_null m t v m')).

Lemma mi_malloc_call: forall n, lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
  alloc_ctor_call "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object (Vlong n :: nil).
Proof.
  intros n SZ. unfold alloc_ctor_call. right. right.
  split; [reflexivity | split; [reflexivity | exists n; split; [reflexivity | exact SZ]]].
Qed.

(** The model's [mi_malloc] run on K38's domain, at every global environment and memory. *)
Lemma model_mi_run: forall ge n m, lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
  exists b m', model_sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object ge (Vlong n :: nil) m
    E0 (Vptr b Ptrofs.zero) m'.
Proof.
  intros ge n m SZ. destruct alloc_ctor_externals_model as [_ [_ M]].
  destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n))) as [m1 b] eqn:A.
  destruct (header_alloc_store n m m1 b SZ A) as [m2 S1].
  destruct (M ge n m m1 b m2 SZ A S1) as (w & m3 & S2 & X).
  exists b, m3. exact X.
Qed.

Theorem model_linked_oom_of_on: forall sem,
  (forall name sg, extcall_properties (sem name sg) sg) -> model_linked_on sem -> model_linked_oom sem.
Proof.
  intros sem P L. split.
  - intros name sg ge vargs m t v m' C _ X. exact (L name sg ge vargs m t v m' C X).
  - intros ge n m SZ. destruct (model_mi_run ge n m SZ) as (b & m3 & X).
    pose proof (L _ _ _ _ _ _ _ _ (mi_malloc_call n SZ) X) as Y.
    split.
    + exists E0, (Vptr b Ptrofs.zero), m3. exact Y.
    + intros t v m' R. left.
      destruct (@ec_determ _ _ (P "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object)
        _ _ _ _ _ _ _ _ _ Y R) as [T D].
      assert (TE: t = E0) by (inversion T; first [reflexivity | auto | (subst; reflexivity)]).
      subst t. destruct (D eq_refl) as [V W]. subst v m'. exact X.
Qed.

Lemma spec_sem_mi: spec_sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object =
  LeanRuntimeContracts.alloc_init_sem LeanRuntimeHelpers.alloc_object_spec.
Proof.
  unfold spec_sem.
  rewrite LeanRuntimeContracts.runtime_entry_miss by reflexivity.
  rewrite LeanRuntimeContracts.runtime_entry_miss by reflexivity.
  apply LeanRuntimeContracts.runtime_entry_hit.
Qed.

(** What K49 gives: K38's core and heartbeat fields, and at [mi_malloc] on K38's domain a run,
    each run being the contract's layout or [NULL]. *)
Theorem model_linked_oom_fields: forall sem, model_linked_oom sem ->
  LeanRuntimeHelpers.small_core_layout sem /\
  (forall ge m, sem "lean_inc_heartbeat"%string LeanRuntimeContracts.sig_void ge nil m E0 Vundef m) /\
  (forall ge n m, lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
     (exists t v m', sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object ge (Vlong n :: nil) m t v m') /\
     (forall t v m', sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object ge (Vlong n :: nil) m t v m' ->
        LeanRuntimeContracts.alloc_init_sem LeanRuntimeHelpers.alloc_object_spec ge (Vlong n :: nil) m t v m' \/
        alloc_null m t v m')).
Proof.
  intros sem [L1 L2]. destruct alloc_ctor_externals_model as [C [H _]]. split; [|split].
  - intros ge n m m1 b m2 m3 m4 SZ A S1 S2 S3. apply L1.
    + unfold alloc_ctor_call. left.
      split; [reflexivity | split; [reflexivity | exists n; split; [reflexivity | exact SZ]]].
    + discriminate.
    + exact (C ge n m m1 b m2 m3 m4 SZ A S1 S2 S3).
  - intros ge m. apply L1.
    + unfold alloc_ctor_call. right. left. split; [reflexivity | split; reflexivity].
    + discriminate.
    + apply H.
  - intros ge n m SZ. destruct (L2 ge n m SZ) as [P Q]. split; [exact P|].
    intros t v m' R. destruct (Q t v m' R) as [X|X]; [left | right; exact X].
    first [ (rewrite <- spec_sem_mi; exact (model_in_spec _ _ _ _ _ _ _ _ X))
          | exact (eq_ind _ (fun S: extcall_sem => S ge (Vlong n :: nil) m t v m')
                     (model_in_spec _ _ _ _ _ _ _ _ X) _ spec_sem_mi) ].
Qed.

(** [oom_sem]: [spec_sem] with [mi_malloc] at [sig_alloc_object] returning [NULL] at every
    [long] argument, with no event and the memory unchanged. *)
Definition oom_result (args: list val) (m: mem) : option val :=
  match args with Vlong _ :: nil => Some Vnullptr | _ => None end.

Definition oom_sem (name: string) (sg: signature) : extcall_sem :=
  LeanRuntimeContracts.runtime_entry name "mi_malloc"%string sg LeanRuntimeHelpers.sig_alloc_object
    (LeanRuntimeContracts.readonly_sem oom_result) (spec_sem name sg).

Lemma oom_typed: forall args m v, oom_result args m = Some v -> Val.has_rettype v Xptr.
Proof.
  intros args m v F. destruct args as [|[] []]; try discriminate F.
  cbn in F. injection F as E. subst v. first [exact P64 | (vm_compute; reflexivity)].
Qed.

Lemma oom_extends: forall args m v m' args',
  oom_result args m = Some v -> Mem.extends m m' -> Val.lessdef_list args args' ->
  exists v', oom_result args' m' = Some v' /\ Val.lessdef v v'.
Proof.
  intros args m v m' args' F _ L. destruct args as [|[] []]; try discriminate F.
  inversion L; subst.
  match goal with D: Val.lessdef (Vlong _) _ |- _ => inversion D; subst end.
  match goal with L0: Val.lessdef_list nil _ |- _ => inversion L0; subst end.
  exists v. split; [exact F | constructor].
Qed.

Lemma oom_inject: forall j args m v m' args',
  oom_result args m = Some v -> Mem.inject j m m' -> Val.inject_list j args args' ->
  exists v', oom_result args' m' = Some v' /\ Val.inject j v v'.
Proof.
  intros j args m v m' args' F _ L. destruct args as [|[] []]; try discriminate F.
  inversion L; subst.
  match goal with D: Val.inject _ (Vlong _) _ |- _ => inversion D; subst end.
  match goal with L0: Val.inject_list _ nil _ |- _ => inversion L0; subst end.
  exists v. split; [exact F |].
  cbn in F. injection F as E. subst v.
  first [constructor | (unfold Vnullptr; destruct Archi.ptr64; constructor)].
Qed.

Lemma oom_sem_properties: forall name sg, extcall_properties (oom_sem name sg) sg.
Proof.
  intros name sg. unfold oom_sem. apply LeanRuntimeContracts.runtime_entry_ok.
  - apply (LeanRuntimeContracts.readonly_sem_ok oom_result Xptr oom_typed oom_extends oom_inject).
    reflexivity.
  - apply spec_sem_properties.
Qed.

Lemma oom_linked: model_linked_oom oom_sem.
Proof.
  split.
  - intros name sg ge vargs m t v m' _ NM X. unfold oom_sem.
    rewrite LeanRuntimeContracts.runtime_entry_miss by (apply String.eqb_neq; exact NM).
    exact (model_in_spec name sg ge vargs m t v m' X).
  - intros ge n m _. unfold oom_sem. rewrite LeanRuntimeContracts.runtime_entry_hit. split.
    + exists E0, Vnullptr, m. apply LeanRuntimeContracts.readonly_sem_intro. reflexivity.
    + intros t v m' R. right. inversion R; subst.
      match goal with F: oom_result _ _ = Some _ |- _ => cbn in F; injection F as E; subst v end.
      unfold alloc_null. split; [reflexivity | split; reflexivity].
Qed.

(** [oom_sem] fails K47: the model's [mi_malloc] returns a pointer, [oom_sem]'s only [NULL]. *)
Lemma oom_not_linked_on: ~ model_linked_on oom_sem.
Proof.
  intro L.
  assert (SZ: lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 (Int64.repr 16)))
    by (apply Z.leb_le; vm_compute; reflexivity).
  destruct (model_mi_run (Genv.to_senv (Genv.empty_genv unit unit nil)) (Int64.repr 16) Mem.empty SZ)
    as (b & m' & X).
  pose proof (L _ _ _ _ _ _ _ _ (mi_malloc_call (Int64.repr 16) SZ) X) as O.
  unfold oom_sem in O. rewrite LeanRuntimeContracts.runtime_entry_hit in O.
  inversion O; subst.
  match goal with F: oom_result _ _ = Some _ |- _ =>
    first [discriminate F | (vm_compute in F; discriminate F)] end.
Qed.

(** NON-VACUITY of K49: [spec_sem] meets K47 and K49, [oom_sem] meets K49 and not K47; both
    meet [extcall_properties] at every name and signature. *)
Theorem model_linked_oom_satisfiable:
  (exists ES: string -> signature -> extcall_sem,
     (forall name sg, extcall_properties (ES name sg) sg) /\ model_linked_on ES /\ model_linked_oom ES) /\
  (exists ES: string -> signature -> extcall_sem,
     (forall name sg, extcall_properties (ES name sg) sg) /\ ~ model_linked_on ES /\ model_linked_oom ES).
Proof.
  split.
  - exists spec_sem. split; [exact spec_sem_properties|].
    split; [exact (model_linked_on_of spec_sem model_in_spec)|].
    exact (model_linked_oom_of_on spec_sem spec_sem_properties (model_linked_on_of spec_sem model_in_spec)).
  - exists oom_sem. split; [exact oom_sem_properties|].
    split; [exact oom_not_linked_on | exact oom_linked].
Qed.

(** ** K49 at lean.h:518: the [NULL] branch, at the model's runs

  lean.h:518, [if (mem == 0) lean_internal_panic_out_of_memory();], is [null_test mem oom] in
  [HelperBodies.alloc_big], the branch of [lean_alloc_small_object] for larger sizes, right
  after [mem = mi_malloc(sz)] ([alloc_big_null_test]).  At every Clight global environment,
  function entry, function, continuation, local and temporary environment and memory:
  - [null_test_ptr]: when [mem] holds a valid pointer the test steps to [Sskip] (the body goes
    on, no panic);
  - [null_test_null], [null_test_panic]: when [mem] holds [NULL] ([Vnullptr], the outcome K49
    admits, [alloc_null]) the test steps to the call of [lean_internal_panic_out_of_memory] and
    then to its [Callstate]; [panic_stops]: under [LeanRuntimeHelpers.noreturn] at
    [external_functions_sem] (the helper record's [contract_internal_panic_out_of_memory]) that
    state has no step and is no final state, so in CompCert's terms the run stops there
    ([null_branch_stops]).
  At the model ([model_sem_at g k], every [g] with [malloc_at g], every caller continuation
  [k]):
  - [model_at_mi_ptr], [model_at_null_branch]: on K38's domain the model's [mi_malloc] has a
    run, returning a fresh block [b] at offset 0 that is valid in the memory after it, at
    which [null_test] steps to [Sskip];
  - [model_mi_never_null]: at [model_sem] (the model's own program, back to [Kstop]) every run
    of [mi_malloc] on K38's domain returns such a pointer: the [NULL] outcome of K49 is not one
    of the model's.
  Non-vacuity ([null_branch_satisfiable]): [oom_sem] meets [extcall_properties] at every name
  and signature, K49 ([model_linked_oom]) and [noreturn] at the panic, and has the [NULL]
  outcome at every [long] argument (the branch of [null_test_panic] is taken there);
  [spec_sem] meets the same with K47.  Both are silent ([silent]: every outcome has the empty
  trace and is one at every symbol environment; [spec_sem_silent], [oom_sem_silent]), which
  AllocLink.v uses for [Globals.ext_rename]. *)
Definition null_test (mem oom: ident) : statement :=
  Sifthenelse (Ebinop Oeq (Etempvar mem (tptr tvoid))
      (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
    (Scall None (Evar oom (Tfunction nil tvoid cc_default)) nil)
    Sskip.

(** [null_test] is the third statement of [HelperBodies.alloc_big], after the heartbeat call
    and [mem = mi_malloc(sz)]. *)
Lemma alloc_big_null_test: forall sz t3 mem o obj cs hb mim oom st_mem st_o,
  exists s1 s2 s3, Bridge.HelperBodies.alloc_big sz t3 mem o obj cs hb mim oom st_mem st_o =
    Ssequence s1 (Ssequence s2 (Ssequence (null_test mem oom) s3)).
Proof. intros. do 3 eexists. reflexivity. Qed.

(** A valid pointer in [mem]: the test is false, the step goes to [Sskip]. *)
Lemma null_test_ptr: forall (fe: entry) (ge: genv) f mem oom k e le m b ofs,
  le ! mem = Some (Vptr b ofs) -> Mem.valid_pointer m b (Ptrofs.unsigned ofs) = true ->
  stepf fe ge (State f (null_test mem oom) k e le m) E0 (State f Sskip k e le m).
Proof.
  intros fe ge f mem oom k e le m b ofs L VP. unfold null_test, stepf.
  eapply step_ifthenelse with (v1 := Vint Int.zero) (b := false); [|reflexivity].
  eapply eval_Ebinop;
    [apply eval_Etempvar; exact L | eapply eval_Ecast; [apply eval_Econst_int | reflexivity] |].
  first [ (simpl; unfold Cop.sem_cmp, cmp_ptr; simpl; unfold Val.cmplu_bool; simpl;
           change Archi.ptr64 with true; rewrite VP; reflexivity)
        | (cbn; unfold Cop.sem_cmp, cmp_ptr, Val.cmplu_bool; change Archi.ptr64 with true; cbn;
           rewrite VP; reflexivity)
        | (unfold sem_binary_operation, Cop.sem_cmp, cmp_ptr, Val.cmplu_bool;
           change Archi.ptr64 with true; cbv beta iota zeta; rewrite VP; reflexivity) ].
Qed.

(** [NULL] in [mem]: the test is true, the step goes to the panic's call. *)
Lemma null_test_null: forall (fe: entry) (ge: genv) f mem oom k e le m,
  le ! mem = Some Vnullptr ->
  stepf fe ge (State f (null_test mem oom) k e le m) E0
    (State f (Scall None (Evar oom (Tfunction nil tvoid cc_default)) nil) k e le m).
Proof.
  intros fe ge f mem oom k e le m L. unfold null_test, stepf.
  eapply step_ifthenelse with (v1 := Vint Int.one) (b := true); [|reflexivity].
  eapply eval_Ebinop;
    [apply eval_Etempvar; exact L | eapply eval_Ecast; [apply eval_Econst_int | reflexivity] |].
  first [ reflexivity
        | (unfold Vnullptr; simpl; unfold Cop.sem_cmp, cmp_ptr; simpl; unfold Val.cmplu_bool; simpl;
           change Archi.ptr64 with true; reflexivity)
        | (vm_compute; reflexivity) ].
Qed.

(** [NULL] in [mem], at a global environment whose [oom] is the external
    [lean_internal_panic_out_of_memory]: the run reaches the panic's [Callstate]. *)
Lemma null_test_panic: forall (fe: entry) (ge: genv) f mem oom k e le m bo sg,
  le ! mem = Some Vnullptr -> e ! oom = None -> Genv.find_symbol ge oom = Some bo ->
  Genv.find_funct_ptr ge bo =
    Some (External (EF_external "lean_internal_panic_out_of_memory"%string sg) nil tvoid cc_default) ->
  star (stepf fe) ge (State f (null_test mem oom) k e le m) E0
    (Callstate (External (EF_external "lean_internal_panic_out_of_memory"%string sg) nil tvoid cc_default)
       nil (Kcall None f e le k) m).
Proof.
  intros fe ge f mem oom k e le m bo sg L E FS FF.
  eapply star_left.
  { exact (null_test_null fe ge f mem oom k e le m L). }
  { apply star_one. unfold stepf. eapply step_call;
      [reflexivity | | constructor
      | first [ (rewrite Genv.find_funct_find_funct_ptr; exact FF) | (simpl; rewrite FF; reflexivity) ]
      | reflexivity].
    eapply eval_Elvalue; [apply eval_Evar_global; [exact E | exact FS] |].
    apply deref_loc_reference. reflexivity. }
  traceEq.
Qed.

(** The panic's [Callstate] has no step under [noreturn] at [external_functions_sem], and is no
    final state. *)
Lemma panic_stops: forall (fe: entry) (ge: genv) sg targs tres cc vargs k m,
  LeanRuntimeHelpers.noreturn external_functions_sem "lean_internal_panic_out_of_memory"%string ->
  (forall t S, ~ stepf fe ge
     (Callstate (External (EF_external "lean_internal_panic_out_of_memory"%string sg) targs tres cc)
        vargs k m) t S) /\
  (forall r, ~ Clight.final_state
     (Callstate (External (EF_external "lean_internal_panic_out_of_memory"%string sg) targs tres cc)
        vargs k m) r).
Proof.
  intros fe ge sg targs tres cc vargs k m N. split.
  - intros t S H. unfold stepf in H. inversion H; subst.
    match goal with X: external_call _ _ _ _ _ _ _ |- _ =>
      cbn [external_call] in X; exact (N _ _ _ _ _ _ _ X) end.
  - intros r H. inversion H.
Qed.

(** THE [NULL] BRANCH STOPS THE RUN: from lean.h:518 with [NULL] in [mem], at every global
    environment whose [oom] is the external panic, the run reaches a state with no step that is
    no final state. *)
Theorem null_branch_stops: forall (fe: entry) (ge: genv) f mem oom k e le m bo sg,
  LeanRuntimeHelpers.noreturn external_functions_sem "lean_internal_panic_out_of_memory"%string ->
  le ! mem = Some Vnullptr -> e ! oom = None -> Genv.find_symbol ge oom = Some bo ->
  Genv.find_funct_ptr ge bo =
    Some (External (EF_external "lean_internal_panic_out_of_memory"%string sg) nil tvoid cc_default) ->
  exists S, star (stepf fe) ge (State f (null_test mem oom) k e le m) E0 S /\
    (forall t S', ~ stepf fe ge S t S') /\ (forall r, ~ Clight.final_state S r).
Proof.
  intros fe ge f mem oom k e le m bo sg N L E FS FF.
  eexists. split; [exact (null_test_panic fe ge f mem oom k e le m bo sg L E FS FF) |].
  exact (panic_stops fe ge sg nil tvoid cc_default nil (Kcall None f e le k) m N).
Qed.

Lemma store_list_perm_fwd: forall l m b m' b' ofs k p,
  LeanRuntimeContracts.store_list m b l = Some m' -> Mem.perm m b' ofs k p -> Mem.perm m' b' ofs k p.
Proof.
  induction l as [|[[c o] v] l IH]; intros m b m' b' ofs k p S P.
  - simpl in S. injection S as E. subst m'. exact P.
  - simpl in S. revert S. destruct (Mem.store c m b o v) as [m1|] eqn:S1; intro S;
      [|discriminate S].
    exact (IH m1 b m' b' ofs k p S (Mem.perm_store_1 _ _ _ _ _ _ S1 _ _ _ _ P)).
Qed.

(** At the model's runs ([model_sem_at g k]): on K38's domain [mi_malloc] has a run returning a
    fresh block at offset 0, valid in the memory after it. *)
Theorem model_at_mi_ptr: forall g k se n m, malloc_at g -> is_call_cont k ->
  lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
  exists b m', model_sem_at g k "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object se
      (Vlong n :: nil) m E0 (Vptr b Ptrofs.zero) m' /\ Mem.valid_pointer m' b 0 = true.
Proof.
  intros g k se n m MA K SZ.
  destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n))) as [m1 b] eqn:A.
  destruct (header_alloc_store n m m1 b SZ A) as [m2 S1].
  destruct (LeanRuntimeHelpers.alloc_object_header se n m m1 b m2 SZ A S1) as [m3 [S2 _]].
  exists b, m3. split.
  - unfold model_sem_at. rewrite !LeanRuntimeContracts.runtime_entry_miss by reflexivity.
    rewrite LeanRuntimeContracts.runtime_entry_hit. unfold run_at.
    exact (mi_run g k n m m1 b m2 m3 MA K A S1 S2).
  - apply Mem.valid_pointer_nonempty_perm.
    eapply Mem.perm_store_1; [exact S2|]. eapply Mem.perm_store_1; [exact S1|].
    eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact A|] | constructor].
    change (size_chunk Mptr) with 8. unfold lean_object_size in SZ. lia.
Qed.

(** THE MODEL AT lean.h:518 ([model_sem_at g k]): the pointer [mi_malloc]'s run returns makes
    [null_test] step to [Sskip], at every global environment, function entry, function,
    continuation and environments: the panic is not reached. *)
Theorem model_at_null_branch: forall g k se n m, malloc_at g -> is_call_cont k ->
  lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
  exists b m', model_sem_at g k "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object se
      (Vlong n :: nil) m E0 (Vptr b Ptrofs.zero) m' /\
    forall (fe: entry) (ge: genv) f mem oom k' e le, le ! mem = Some (Vptr b Ptrofs.zero) ->
      stepf fe ge (State f (null_test mem oom) k' e le m') E0 (State f Sskip k' e le m').
Proof.
  intros g k se n m MA K SZ. destruct (model_at_mi_ptr g k se n m MA K SZ) as (b & m' & R & V).
  exists b, m'. split; [exact R|]. intros fe ge f mem oom k' e le L.
  apply (null_test_ptr fe ge f mem oom k' e le m' b Ptrofs.zero L).
  first [exact V | (rewrite Ptrofs.unsigned_zero; exact V)].
Qed.

(** At [model_sem] every run of [mi_malloc] on K38's domain returns a valid pointer: K49's [NULL]
    outcome is not one of the model's. *)
Theorem model_mi_never_null: forall se n m t v m',
  lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
  model_sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object se (Vlong n :: nil) m t v m' ->
  exists b, t = E0 /\ v = Vptr b Ptrofs.zero /\ Mem.valid_pointer m' b 0 = true.
Proof.
  intros se n m t v m' SZ H.
  assert (X: LeanRuntimeContracts.alloc_init_sem LeanRuntimeHelpers.alloc_object_spec se
    (Vlong n :: nil) m t v m').
  { first [ (rewrite <- spec_sem_mi; exact (model_in_spec _ _ _ _ _ _ _ _ H))
          | exact (eq_ind _ (fun S: extcall_sem => S se (Vlong n :: nil) m t v m')
                     (model_in_spec _ _ _ _ _ _ _ _ H) _ spec_sem_mi) ]. }
  inversion X; subst.
  match goal with
  | SP: LeanRuntimeHelpers.alloc_object_spec _ = Some _, A: Mem.alloc _ _ _ = (?m1, ?b),
    ST: LeanRuntimeContracts.store_list ?m1 ?b _ = Some _ |- _ =>
      cbv beta iota delta [LeanRuntimeHelpers.alloc_object_spec] in SP;
      injection SP as E1 E2; subst; exists b;
      split; [reflexivity | split; [reflexivity |]];
      apply Mem.valid_pointer_nonempty_perm; eapply store_list_perm_fwd; [exact ST|];
      eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact A|] | constructor];
      change (size_chunk Mptr) with 8; unfold lean_object_size in SZ; lia
  end.
Qed.

(** Silent semantics: every outcome has the empty trace and is an outcome at every symbol
    environment. *)
Definition silent_sem (S: extcall_sem) : Prop :=
  forall se se' vargs m t v m', S se vargs m t v m' -> t = E0 /\ S se' vargs m t v m'.

Definition silent (ES: string -> signature -> extcall_sem) : Prop :=
  forall name sg, silent_sem (ES name sg).

Lemma silent_empty: silent_sem LeanRuntimeContracts.empty_sem.
Proof. intros se se' vargs m t v m' H. exact (False_ind _ H). Qed.

Lemma silent_readonly: forall f, silent_sem (LeanRuntimeContracts.readonly_sem f).
Proof.
  intros f se se' vargs m t v m' H. inversion H; subst.
  split; [reflexivity | apply LeanRuntimeContracts.readonly_sem_intro; assumption].
Qed.

Lemma silent_alloc_init: forall spec, silent_sem (LeanRuntimeContracts.alloc_init_sem spec).
Proof.
  intros spec se se' vargs m t v m' H. inversion H; subst.
  split; [reflexivity | econstructor; eassumption].
Qed.

Lemma silent_entry: forall name n sg s sem rest, silent_sem sem -> silent_sem rest ->
  silent_sem (LeanRuntimeContracts.runtime_entry name n sg s sem rest).
Proof.
  intros name n sg s sem rest A B. unfold LeanRuntimeContracts.runtime_entry.
  destruct (String.eqb name n); [destruct (signature_eq sg s); [exact A | exact silent_empty] | exact B].
Qed.

Lemma spec_sem_silent: silent spec_sem.
Proof.
  intros name sg. unfold spec_sem.
  repeat apply silent_entry; first [apply silent_alloc_init | apply silent_readonly | apply silent_empty].
Qed.

Lemma oom_sem_silent: silent oom_sem.
Proof.
  intros name sg. unfold oom_sem.
  apply silent_entry; [apply silent_readonly | exact (spec_sem_silent name sg)].
Qed.

Lemma noreturn_spec: LeanRuntimeHelpers.noreturn spec_sem "lean_internal_panic_out_of_memory"%string.
Proof.
  intros sg ge args m t v m' H. unfold spec_sem in H.
  rewrite !LeanRuntimeContracts.runtime_entry_miss in H by reflexivity. exact H.
Qed.

Lemma noreturn_oom: LeanRuntimeHelpers.noreturn oom_sem "lean_internal_panic_out_of_memory"%string.
Proof.
  intros sg ge args m t v m' H. unfold oom_sem in H.
  rewrite LeanRuntimeContracts.runtime_entry_miss in H by reflexivity.
  exact (noreturn_spec sg ge args m t v m' H).
Qed.

(** NON-VACUITY of the [NULL] branch: [oom_sem] meets [extcall_properties] at every name and
    signature, K49, [noreturn] at the panic and [silent], and returns [NULL] at every [long]
    argument; [spec_sem] meets [extcall_properties], K47, K49, [noreturn] and [silent]. *)
Theorem null_branch_satisfiable:
  (exists ES: string -> signature -> extcall_sem,
     (forall name sg, extcall_properties (ES name sg) sg) /\ model_linked_oom ES /\
     LeanRuntimeHelpers.noreturn ES "lean_internal_panic_out_of_memory"%string /\ silent ES /\
     (forall se n m, ES "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object se (Vlong n :: nil) m
        E0 Vnullptr m)) /\
  (exists ES: string -> signature -> extcall_sem,
     (forall name sg, extcall_properties (ES name sg) sg) /\ model_linked_on ES /\
     model_linked_oom ES /\ LeanRuntimeHelpers.noreturn ES "lean_internal_panic_out_of_memory"%string /\
     silent ES).
Proof.
  split.
  - exists oom_sem. split; [exact oom_sem_properties|]. split; [exact oom_linked|].
    split; [exact noreturn_oom|]. split; [exact oom_sem_silent|].
    intros se n m. unfold oom_sem. rewrite LeanRuntimeContracts.runtime_entry_hit.
    apply LeanRuntimeContracts.readonly_sem_intro. reflexivity.
  - exists spec_sem. split; [exact spec_sem_properties|].
    split; [exact (model_linked_on_of spec_sem model_in_spec)|].
    split; [exact (model_linked_oom_of_on spec_sem spec_sem_properties
                     (model_linked_on_of spec_sem model_in_spec))|].
    split; [exact noreturn_spec | exact spec_sem_silent].
Qed.

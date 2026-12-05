(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * D1: the allows form of the contract records, [lean_alloc_ctor] and [lean_io_result_mk_ok]

  Continues audit/compcert/HelperBodies.v (same section variables: the global environment
  [ge], the debug wrapper [dbg] and [DBG: debug_ok ge dbg]).
  - The [allows] form of every field of [LeanRuntimeContracts] and
    [LeanRuntimeHelperContracts] that HelperBodies.v does not state ([contract_answer_allows],
    [dec_ref_cold_allows], [once_cold_allows], [inc_heartbeat_allows], [alloc_object_granted],
    [mi_malloc_granted], [show_error_granted], [panics_no_outcome]), and the tables
    [helper_record_table] and [record_table] with [helper_record_table_allows] and
    [record_table_allows].
  - [alloc_ctor_meets] and [mk_ok_meets]: the bodies of [lean_alloc_ctor] and
    [lean_io_result_mk_ok] meet [alloc_ctor_out] and [mk_ok_out] at the outcomes of their
    callees' bodies.  [mem_exact]: two memories that the same stores reach from one memory
    are equal when their contents of the stored block agree cell by cell and in the cells
    written.
  - [alloc_ctor_out_exact]: every outcome of [alloc_ctor_out] over [ctor_memory_out] over both
    branches of [lean_alloc_small_object] ([alloc_ctor_small_exact], [alloc_ctor_big_exact]),
    at arguments [ctor_spec] accepts, is an outcome of the field [contract_alloc_ctor]
    ([alloc_init_sem ctor_spec]) with the same final memory.  audit/compcert/HelperCtor.v
    shows that the body has such an outcome at every such argument and memory, so the body's
    outcomes are exactly the field's ([alloc_ctor_field_iff]).
  Premises: the contract records (section hypotheses of each theorem) and [DBG].  Scope:
  every argument and memory the statements quantify over; the bodies are ccomp's export
  after SimplLocals ([semantics2]). *)

From Stdlib Require Import String ZArith.
From Stdlib Require Classical_Prop.
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import Bridge.Internalize Bridge.LeanHeaderConstants.
Require Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Import Bridge.HelperBodies.

Section BODIES.

Variable ge: genv.
Variable dbg: list (ident * type) -> statement -> statement.
Hypothesis DBG: debug_ok ge dbg.

(** The names of HelperBodies.v at this section's [ge], [dbg] and [DBG]. *)
Local Abbreviation return_star := (HelperBodies.return_star ge).
Local Abbreviation call_star := (HelperBodies.call_star ge).
Local Abbreviation ctor_set_meets := (HelperBodies.ctor_set_meets ge dbg DBG).
Local Abbreviation add_checked_meets := (HelperBodies.add_checked_meets ge dbg DBG).
Local Abbreviation mul_checked_meets := (HelperBodies.mul_checked_meets ge dbg DBG).
Local Abbreviation st_header_meets := (HelperBodies.st_header_meets ge dbg DBG).
Local Abbreviation sets_ptr := (HelperBodies.sets_ptr ge).
Local Abbreviation ctor_memory_meets := (HelperBodies.ctor_memory_meets ge dbg DBG).

Ltac entry_tac := entry_with constr:(HelperBodies.entry2 ge).

(** ** The [allows] form of every field of the two records

  [allows sem name sg K] (above) is the lower bound: every outcome of [K] is an outcome of
  [sem] at [name] and [sg]; it says nothing of the outcomes [K] leaves out (that is
  [Internalize.ext_meets], the upper bound, which no record gives).  Each field of the two
  records is here an [allows] statement, or, for a field that grants an outcome without
  stating which ([exists] in its conclusion), the outcomes of its relation that [sem] has
  ([granted]) with the field's existence lemma:
  - [contract_answer_allows]: all 23 fields of [LeanRuntimeContracts] and
    [ModuleInitializerContracts] at once, as [answer_out] of the oracle [contract_answer]
    (LeanRuntimeContracts.v), whose soundness [contract_answer_sound] is the [allows] form
    ([answer_allows]).  Externals: [lean_initialize], [lean_initialize_runtime_module],
    [lean_io_mark_end_initialization], [lean_init_task_manager],
    [lean_finalize_task_manager], [lean_setup_args], [lean_box_uint32], the [uint_functions]
    (32-bit, 64-bit and small-width arithmetic, comparisons, narrowing and widening),
    [lean_mark_persistent], [lean_io_result_is_error], [lean_alloc_ctor], [lean_ctor_set],
    [lean_dec_ref] and each module initializer of [inits].
  - [LeanRuntimeHelperContracts]: [dec_ref_cold_allows] ([free_out], [free_out_allows]),
    [core_field_allows] ([core_out]), [once_cold_allows] ([once_out], both fields of
    [lean_obj_once_cold]), [inc_heartbeat_allows] ([no_effect_out]), [alloc_object_granted]
    and [mi_malloc_granted] ([header_alloc_out]), [show_error_granted] ([show_error_out], at
    some trace), and [panics_no_outcome] ([noreturn_allows]: at a [LEAN_NORETURN] helper only
    the empty relation is allowed).
  - [helper_record_table_allows] and [record_table_allows]: the same as one table
    ([helper_record_table], [record_table]) of the form [name -> signature -> Senv.t ->
    contract], allowed at every name and signature. *)

Local Open Scope string_scope.

(** The outcomes an oracle answer [a] computes. *)
Definition answer_out (a: LeanRuntimeContracts.answer) : contract := fun vargs m t v m' =>
  a vargs m = Some (t, v, m').

(** An answer is sound in every symbol environment exactly when [sem] allows its outcomes. *)
Lemma answer_allows: forall sem name sg (a: Senv.t -> LeanRuntimeContracts.answer),
  (forall se, LeanRuntimeContracts.AnswerSound (a se) (sem name sg) se) <->
  allows sem name sg (fun se => answer_out (a se)).
Proof. intros. split; intros H; exact H. Qed.

(** Every field of [LeanRuntimeContracts] and the initializers' contract, at once: at each
    name and signature, [sem] allows every outcome the oracle [contract_answer] computes. *)
Theorem contract_answer_allows: forall inits sem,
  LeanRuntimeContracts.LeanRuntimeContracts sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits sem ->
  forall name sg, allows sem name sg
    (fun se => answer_out (LeanRuntimeContracts.contract_answer se inits name sg)).
Proof.
  intros inits sem C MI name sg. apply answer_allows. intros se.
  exact (LeanRuntimeContracts.contract_answer_sound inits sem C MI se name sg).
Qed.

(** No module initializer: the contract holds at every semantics. *)
Lemma no_initializers: forall sem, LeanRuntimeContracts.ModuleInitializerContracts nil sem.
Proof. intros sem. constructor. intros until m'. intros []. Qed.

(** The outcomes of a [void] function of no argument with no effect: [contract_initialize],
    [contract_inc_heartbeat] and the other [no_args_result] entries of the oracle. *)
Definition no_effect_out : contract :=
  answer_out (LeanRuntimeContracts.answer_readonly LeanRuntimeContracts.no_args_result).

Lemma no_effect_out_allows: forall sem name sg,
  (forall se m, sem name sg se nil m E0 Vundef m) <-> allows sem name sg (fun _ => no_effect_out).
Proof.
  intros sem name sg. split.
  - intros F se vargs m t v m' A.
    apply LeanRuntimeContracts.answer_readonly_inv in A as (R & -> & ->).
    destruct vargs; inv R. apply F.
  - intros A se m. apply A. reflexivity.
Qed.

(** The outcomes of [contract_obj_once_cold_cold] and [contract_obj_once_cold_warm]. *)
Definition once_out (init_run: val -> mem -> mem -> val -> Prop)
    (mark_run: mem -> val -> mem -> Prop) : contract := fun vargs m t v m' =>
  exists slot cell init locked, vargs = Vptr slot Ptrofs.zero :: Vptr cell Ptrofs.zero :: init :: nil /\
  t = E0 /\ LeanRuntimeHelpers.once_cell_unlocked m cell /\
  Mem.store Mint32 m cell 4 (Vint Int.one) = Some locked /\
  ((exists value initialized stored marked published,
      Mem.load Mint32 locked cell 0 = Some (Vint Int.zero) /\
      init_run init locked initialized value /\
      Mem.store Mptr initialized slot 0 value = Some stored /\
      mark_run stored value marked /\
      Mem.store Mint32 marked cell 0 (Vint Int.one) = Some published /\
      Mem.store Mint32 published cell 4 (Vint Int.zero) = Some m') \/
   (Mem.load Mint32 locked cell 0 = Some (Vint Int.one) /\
    Mem.store Mint32 locked cell 4 (Vint Int.zero) = Some m')) /\
  Mem.load Mptr m' slot 0 = Some v.

(** The outcomes of [contract_alloc_object] ([hw h = h << 16]) and [contract_mi_malloc]
    ([hw w = w]): a fresh block of [n] bytes at the malloc layout whose 32-bit word at offset
    4 is [hw h] for some [h]. *)
Definition header_alloc_out (hw: int -> int) : contract := fun vargs m t v m' =>
  exists n m1 b m2 h, vargs = Vlong n :: nil /\ t = E0 /\ v = Vptr b Ptrofs.zero /\
  lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) /\
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n)) = (m1, b) /\
  Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 n)) = Some m2 /\
  Mem.store Mint32 m2 b lean_header_word_offset (Vint (hw h)) = Some m'.

(** The outcomes of [contract_io_result_show_error] at [io_error], with every trace. *)
Definition show_error_out (io_error: mem -> val -> Prop) : contract := fun vargs m t v m' =>
  exists r eb eo, vargs = r :: nil /\ v = Vundef /\ m' = m /\
  Mem.loadv Mptr m (Val.offset_ptr r (Ptrofs.repr lean_ctor_object_m_objs_offset)) =
    Some (Vptr eb eo) /\ io_error m (Vptr eb eo).

(** The outcomes of [K] that [sem] has at [name] and [sg]: the [allows] form of a field that
    grants one outcome of [K] (an existential: [contract_alloc_object], [contract_mi_malloc],
    [contract_io_result_show_error]) without stating which; the field gives one at every
    argument and memory it covers ([alloc_object_granted], [mi_malloc_granted],
    [show_error_granted]). *)
Definition granted (sem: string -> signature -> extcall_sem) (name: string) (sg: signature)
    (K: contract) : Senv.t -> contract := fun se vargs m t v m' =>
  K vargs m t v m' /\ sem name sg se vargs m t v m'.

Lemma granted_allows: forall sem name sg K, allows sem name sg (granted sem name sg K).
Proof. intros sem name sg K se vargs m t v m' [_ S]. exact S. Qed.

(** A semantics without outcomes at [name] allows only the empty contract there: the [allows]
    form of [contract_internal_panic_unreachable] and [contract_internal_panic_out_of_memory]. *)
Lemma noreturn_allows: forall sem name sg K,
  LeanRuntimeHelpers.noreturn sem name ->
  (allows sem name sg K <-> forall se vargs m t v m', ~ K se vargs m t v m').
Proof.
  intros sem name sg K N. split.
  - intros A se vargs m t v m' O. exact (N sg se vargs m t v m' (A _ _ _ _ _ _ O)).
  - intros E se vargs m t v m' O. destruct (E se vargs m t v m' O).
Qed.

(** The fresh block of [contract_alloc_object] and [contract_mi_malloc]: at a size of at least
    [lean_object_size], the size word at [-8] can be stored. *)
Lemma header_alloc_store: forall n m m1 b,
  lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n)) = (m1, b) ->
  exists m2, Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 n)) = Some m2.
Proof.
  intros n m m1 b S A. unfold lean_object_size in S.
  destruct (Mem.valid_access_store m1 Mptr b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 n)))
    as [m2 S1]; [|exists m2; exact S1].
  apply Mem.valid_access_implies with Freeable; [|constructor].
  eapply Mem.valid_access_alloc_same; [exact A | lia | change (size_chunk Mptr) with 8; lia |].
  change (align_chunk Mptr) with 8. exists (-1). reflexivity.
Qed.

Section HELPER_FIELDS.

Variables (init_run: val -> mem -> mem -> val -> Prop) (mark_run: mem -> val -> mem -> Prop)
  (io_error: mem -> val -> Prop) (sem: string -> signature -> extcall_sem).
Hypothesis R: LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem.

(** [contract_dec_ref_cold]. *)
Lemma dec_ref_cold_allows:
  allows sem "lean_dec_ref_cold" LeanRuntimeContracts.sig_ptr_void (fun _ => free_out).
Proof. apply free_out_allows. apply (LeanRuntimeHelpers.contract_dec_ref_cold _ _ _ _ R). Qed.

(** [contract_obj_once_cold_cold] and [contract_obj_once_cold_warm]. *)
Lemma once_cold_allows:
  allows sem "lean_obj_once_cold" LeanRuntimeHelpers.sig_obj_once_cold
    (fun _ => once_out init_run mark_run).
Proof.
  intros se vargs m t v m' (slot & cell & init & locked & -> & -> & U & L & B & V).
  destruct B as [(value & initialized & stored & marked & published & S0 & I & S1 & M & S2 & S3)
    | (S0 & S1)].
  - eapply LeanRuntimeHelpers.contract_obj_once_cold_cold; eauto.
  - eapply LeanRuntimeHelpers.contract_obj_once_cold_warm; eauto.
Qed.

(** [contract_inc_heartbeat]. *)
Lemma inc_heartbeat_allows:
  allows sem "lean_inc_heartbeat" LeanRuntimeContracts.sig_void (fun _ => no_effect_out).
Proof.
  apply no_effect_out_allows. intros se m. apply (LeanRuntimeHelpers.contract_inc_heartbeat _ _ _ _ R).
Qed.

(** [contract_alloc_object]: an outcome of [header_alloc_out] with [h << 16] at every size of
    at least [lean_object_size] and every memory. *)
Lemma alloc_object_granted: forall se n m,
  lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
  exists v m', granted sem "lean_alloc_object" LeanRuntimeHelpers.sig_alloc_object
    (header_alloc_out (fun h => Int.shl h (Int.repr 16))) se (Vlong n :: nil) m E0 v m'.
Proof.
  intros se n m S.
  destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n))) as [m1 b] eqn:A.
  destruct (header_alloc_store n m m1 b S A) as [m2 S1].
  destruct (LeanRuntimeHelpers.contract_alloc_object _ _ _ _ R se n m m1 b m2 S A S1)
    as (h & m3 & S2 & O).
  exists (Vptr b Ptrofs.zero), m3. split; [|exact O]. exists n, m1, b, m2, h. repeat split; auto.
Qed.

(** [contract_mi_malloc]: an outcome of [header_alloc_out] with a word [w] at every size of at
    least [lean_object_size] and every memory. *)
Lemma mi_malloc_granted: forall se n m,
  lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
  exists v m', granted sem "mi_malloc" LeanRuntimeHelpers.sig_alloc_object
    (header_alloc_out (fun w => w)) se (Vlong n :: nil) m E0 v m'.
Proof.
  intros se n m S.
  destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 n))) as [m1 b] eqn:A.
  destruct (header_alloc_store n m m1 b S A) as [m2 S1].
  destruct (LeanRuntimeHelpers.contract_mi_malloc _ _ _ _ R se n m m1 b m2 S A S1)
    as (w & m3 & S2 & O).
  exists (Vptr b Ptrofs.zero), m3. split; [|exact O]. exists n, m1, b, m2, w. repeat split; auto.
Qed.

(** [contract_io_result_show_error]: an outcome of [show_error_out], at some trace, at every
    argument whose field 0 is a pointer at which [io_error] holds. *)
Lemma show_error_granted: forall se r eb eo m,
  Mem.loadv Mptr m (Val.offset_ptr r (Ptrofs.repr lean_ctor_object_m_objs_offset)) =
    Some (Vptr eb eo) ->
  io_error m (Vptr eb eo) ->
  exists t, granted sem "lean_io_result_show_error" LeanRuntimeContracts.sig_ptr_void
    (show_error_out io_error) se (r :: nil) m t Vundef m.
Proof.
  intros se r eb eo m L E.
  destruct (LeanRuntimeHelpers.contract_io_result_show_error _ _ _ _ R se r eb eo m L E) as [t O].
  exists t. split; [|exact O]. exists r, eb, eo. repeat split; auto.
Qed.

(** The two [LEAN_NORETURN] helpers allow no outcome. *)
Lemma panics_no_outcome: forall sg K,
  (allows sem "lean_internal_panic_unreachable" sg K \/
   allows sem "lean_internal_panic_out_of_memory" sg K) ->
  forall se vargs m t v m', ~ K se vargs m t v m'.
Proof.
  intros sg K [A|A].
  - exact (proj1 (noreturn_allows _ _ _ _
      (LeanRuntimeHelpers.contract_internal_panic_unreachable _ _ _ _ R)) A).
  - exact (proj1 (noreturn_allows _ _ _ _
      (LeanRuntimeHelpers.contract_internal_panic_out_of_memory _ _ _ _ R)) A).
Qed.

End HELPER_FIELDS.

(** *** One table of all fields *)

(** No outcome. *)
Definition no_out : Senv.t -> contract := fun _ _ _ _ _ _ => False.

(** [K] at [n] and [s], [rest] at the other names. *)
Definition table_entry (name n: string) (sg s: signature) (K rest: Senv.t -> contract)
    : Senv.t -> contract :=
  if String.eqb name n then (if signature_eq sg s then K else no_out) else rest.

Lemma table_entry_allows: forall sem name n sg s K rest,
  allows sem n s K -> allows sem name sg rest -> allows sem name sg (table_entry name n sg s K rest).
Proof.
  unfold table_entry. intros sem name n sg s K rest A B.
  destruct (String.eqb name n) eqn:E; [|exact B]. apply String.eqb_eq in E. subst n.
  destruct (signature_eq sg s); [subst s; exact A | intros ? ? ? ? ? ? []].
Qed.

(** The fields of [LeanRuntimeHelperContracts] as one table: each helper with its outcome
    relation, the existential fields as [granted], the [LEAN_NORETURN] helpers with none. *)
Definition helper_record_table (init_run: val -> mem -> mem -> val -> Prop)
    (mark_run: mem -> val -> mem -> Prop) (io_error: mem -> val -> Prop)
    (sem: string -> signature -> extcall_sem) (name: string) (sg: signature)
    : Senv.t -> contract :=
  table_entry name "lean_dec_ref_cold" sg LeanRuntimeContracts.sig_ptr_void (fun _ => free_out) (
  table_entry name "lean_alloc_object" sg LeanRuntimeHelpers.sig_alloc_object
    (granted sem "lean_alloc_object" LeanRuntimeHelpers.sig_alloc_object
      (header_alloc_out (fun h => Int.shl h (Int.repr 16)))) (
  table_entry name "lean_alloc_small_object_core" sg LeanRuntimeHelpers.sig_alloc_small_object_core
    (fun _ => core_out) (
  table_entry name "lean_obj_once_cold" sg LeanRuntimeHelpers.sig_obj_once_cold
    (fun _ => once_out init_run mark_run) (
  table_entry name "lean_io_result_show_error" sg LeanRuntimeContracts.sig_ptr_void
    (granted sem "lean_io_result_show_error" LeanRuntimeContracts.sig_ptr_void
      (show_error_out io_error)) (
  table_entry name "lean_inc_heartbeat" sg LeanRuntimeContracts.sig_void (fun _ => no_effect_out) (
  table_entry name "mi_malloc" sg LeanRuntimeHelpers.sig_alloc_object
    (granted sem "mi_malloc" LeanRuntimeHelpers.sig_alloc_object (header_alloc_out (fun w => w)))
  no_out)))))).

Theorem helper_record_table_allows: forall init_run mark_run io_error sem,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  forall name sg, allows sem name sg (helper_record_table init_run mark_run io_error sem name sg).
Proof.
  intros init_run mark_run io_error sem R name sg. unfold helper_record_table.
  repeat apply table_entry_allows.
  - apply (dec_ref_cold_allows _ _ _ _ R).
  - apply granted_allows.
  - apply (core_field_allows _ _ _ _ R).
  - apply (once_cold_allows _ _ _ _ R).
  - apply granted_allows.
  - apply (inc_heartbeat_allows _ _ _ _ R).
  - apply granted_allows.
  - intros ? ? ? ? ? ? [].
Qed.

(** Both records as one table: the oracle's outcomes or the helper table's. *)
Definition record_table (inits: list string) (init_run: val -> mem -> mem -> val -> Prop)
    (mark_run: mem -> val -> mem -> Prop) (io_error: mem -> val -> Prop)
    (sem: string -> signature -> extcall_sem) (name: string) (sg: signature)
    : Senv.t -> contract := fun se vargs m t v m' =>
  answer_out (LeanRuntimeContracts.contract_answer se inits name sg) vargs m t v m' \/
  helper_record_table init_run mark_run io_error sem name sg se vargs m t v m'.

Theorem record_table_allows: forall inits init_run mark_run io_error sem,
  LeanRuntimeContracts.LeanRuntimeContracts sem ->
  LeanRuntimeContracts.ModuleInitializerContracts inits sem ->
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  forall name sg, allows sem name sg (record_table inits init_run mark_run io_error sem name sg).
Proof.
  intros inits init_run mark_run io_error sem C MI R name sg se vargs m t v m' [A|A].
  - exact (contract_answer_allows inits sem C MI name sg se vargs m t v m' A).
  - exact (helper_record_table_allows _ _ _ _ R name sg se vargs m t v m' A).
Qed.

(** ** [lean_alloc_ctor] and [lean_io_result_mk_ok]

  The last two helpers of the export, whose bodies only call other helpers:
  [alloc_ctor_meets] and [mk_ok_meets] are their body theorems in the form of the others (at
  the outcomes of the callees' bodies: [alloc_ctor_out], [mk_ok_out]), and
  audit/compcert/helper_exports.py checks [alloc_ctor_fn] and [mk_ok_fn] against ccomp's
  export, so the export equality covers all 26 helpers.

  [lean_alloc_ctor]'s body writes the bytes of the field's [store_list] by other stores (the
  header word by its bit fields, the padding word by [lean_alloc_small_object]'s branch).
  [mem_exact] shows that its final [Mem.mem] is still the field's: both are stores into the
  one block that [Mem.alloc] returns, so they differ from the allocated memory only in that
  block's [ZMap], whose cells and written keys agree; [PTree.extensionality] gives the
  equal maps and proof irrelevance ([Classical_Prop.proof_irrelevance], from
  [Classical_Prop.classic]) the equal records.  [alloc_ctor_out_exact] (the section "The
  allocation paths of [lean_alloc_ctor] and the field [contract_alloc_ctor]" at the end)
  shows that every outcome of [alloc_ctor_out] at [ctor_memory_out] and [st_header_out] is
  one of [alloc_init_sem ctor_spec] at the arguments [ctor_spec] accepts. *)

(** Projections of [list_norepet] into the inequalities the proofs below look up. *)
Ltac norepet_neq := repeat match goal with
  | H: list_norepet (_ :: _) |- _ => inversion H; clear H
  | H: list_norepet nil |- _ => clear H
  | H: ~ In _ (_ :: _) |- _ => simpl in H
  | H: ~ (_ \/ _) |- _ => apply Decidable.not_or in H; destruct H
  | H: ~ False |- _ => clear H
  end.

(** [lean_alloc_ctor] after [SimplLocals]: [o = lean_alloc_ctor_memory(
    lean_usize_add_checked(lean_usize_add_checked(sizeof(lean_ctor_object),
    lean_usize_mul_checked(sizeof(void * ), num_objs)), scalar_sz)); lean_set_st_header(o,
    tag, num_objs); return o;] (lean.h:836-841; the [assert] is not compiled).  The variable
    [o] is a temporary; [st_o] is its assignment ([sets_ptr]). *)
Definition alloc_ctor_fn (tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth: ident)
    (st_o: statement) : function := {|
  fn_return := tobj obj; fn_callconv := cc_default;
  fn_params := (tg, tuint) :: (no, tuint) :: (ss, tuint) :: nil; fn_vars := nil;
  fn_temps := (o, tobj obj) :: (t4, tobj obj) :: (t3, tulong) :: (t2, tulong) :: (t1, tulong) :: nil;
  fn_body := dbg ((tg, tuint) :: (no, tuint) :: (ss, tuint) :: nil)
    (Ssequence
      (Ssequence
        (Ssequence
          (Ssequence
            (Ssequence
              (Scall (Some t1) (Evar mul (Tfunction (tulong :: tulong :: nil) tulong cc_default))
                (Esizeof (tptr tvoid) tulong :: Etempvar no tuint :: nil))
              (Scall (Some t2) (Evar add (Tfunction (tulong :: tulong :: nil) tulong cc_default))
                (Esizeof (Tstruct cobj noattr) tulong :: Etempvar t1 tulong :: nil)))
            (Scall (Some t3) (Evar add (Tfunction (tulong :: tulong :: nil) tulong cc_default))
              (Etempvar t2 tulong :: Etempvar ss tuint :: nil)))
          (Scall (Some t4) (Evar mem (Tfunction (tuint :: nil) (tobj obj) cc_default))
            (Etempvar t3 tulong :: nil)))
        st_o)
      (Ssequence
        (Scall None (Evar sth (Tfunction (tobj obj :: tuint :: tuint :: nil) tvoid cc_default))
          (Etempvar o (tobj obj) :: Etempvar tg tuint :: Etempvar no tuint :: nil))
        (Sreturn (Some (Etempvar o (tobj obj)))))) |}.

(** The size [lean_alloc_ctor] passes to [lean_alloc_ctor_memory]: [sizeof(lean_ctor_object)
    + 8 num_objs + scalar_sz], computed in [size_t] (no overflow: each operand is below
    [2^35]) and converted to [unsigned]. *)
Definition ctor_size (no ss: int) : int :=
  Int.repr (lean_ctor_object_size + 8 * Int.unsigned no + Int.unsigned ss).

(** Arithmetic side conditions of [alloc_ctor_meets], in the context of the two argument bounds
    only ([lia] does not finish in the full proof context). *)
Local Ltac zl U V := try change Int64.max_unsigned with 18446744073709551615;
  clear - U V; unfold lean_ctor_object_size in *; lia.

(** The outcomes of [lean_alloc_ctor(tag, num_objs, scalar_sz)] given the outcomes [KM] of
    [lean_alloc_ctor_memory]: an outcome of [KM] at [ctor_size num_objs scalar_sz] that
    returns a pointer, then the outcome of [lean_set_st_header] ([st_header_out]) at that
    pointer, [tag] and [num_objs]. *)
Definition alloc_ctor_out (KM: contract) : contract := fun vargs m t v m' =>
  exists tg no ss b ofs m1, vargs = Vint tg :: Vint no :: Vint ss :: nil /\ t = E0 /\
  v = Vptr b ofs /\ KM (Vint (ctor_size no ss) :: nil) m E0 (Vptr b ofs) m1 /\
  st_header_out (Vptr b ofs :: Vint tg :: Vint no :: nil) m1 E0 Vundef m'.

(** [lean_alloc_ctor] for every argument: the body calls [lean_usize_mul_checked],
    [lean_usize_add_checked] twice (none overflows), [lean_alloc_ctor_memory] and
    [lean_set_st_header] and returns the object ([alloc_ctor_out KM]), given their bodies
    (for example [mul_checked_meets], [add_checked_meets], [ctor_memory_meets] at [KM] and
    [st_header_meets]), the size of [lean_ctor_object] (8, [export_ctor_size] in each
    generated Check file) and the assignment [st_o] ([sets_ptr]). *)
Theorem alloc_ctor_meets: forall tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o
    bm hm ba ha bc hc bs hs KM,
  list_norepet (tg :: no :: ss :: o :: t4 :: t3 :: t2 :: t1 :: nil) ->
  sizeof ge (Tstruct cobj noattr) = lean_ctor_object_size ->
  Genv.find_symbol ge mul = Some bm -> Genv.find_funct_ptr ge bm = Some (Internal hm) ->
  type_of_function hm = Tfunction (tulong :: tulong :: nil) tulong cc_default ->
  body_meets function_entry2 mul_checked_out hm ge ->
  Genv.find_symbol ge add = Some ba -> Genv.find_funct_ptr ge ba = Some (Internal ha) ->
  type_of_function ha = Tfunction (tulong :: tulong :: nil) tulong cc_default ->
  body_meets function_entry2 add_checked_out ha ge ->
  Genv.find_symbol ge mem = Some bc -> Genv.find_funct_ptr ge bc = Some (Internal hc) ->
  type_of_function hc = Tfunction (tuint :: nil) (tobj obj) cc_default ->
  body_meets function_entry2 KM hc ge ->
  Genv.find_symbol ge sth = Some bs -> Genv.find_funct_ptr ge bs = Some (Internal hs) ->
  type_of_function hs = Tfunction (tobj obj :: tuint :: tuint :: nil) tvoid cc_default ->
  body_meets function_entry2 st_header_out hs ge ->
  sets_ptr st_o o (Etempvar t4 (tobj obj)) ->
  body_meets function_entry2 (alloc_ctor_out KM)
    (alloc_ctor_fn tg no ss o t1 t2 t3 t4 obj cobj mul add mem sth st_o) ge.
Proof.
  intros until KM. intros ND SZ SM FM TM BM SA FA TA BA SC FC TC BC SH FH TH BH SO.
  norepet_neq.
  intros vargs m t v m' k (x & y & z & b & ofs & m1 & -> & -> & -> & KO & HO) CC.
  pose proof (Int.unsigned_range_2 y) as UY. pose proof (Int.unsigned_range_2 z) as UZ.
  change Int.max_unsigned with 4294967295 in UY, UZ.
  assert (R: forall n, 0 <= n <= 18446744073709551615 -> Int64.unsigned (Int64.repr n) = n).
  { intros n N. apply Int64.unsigned_repr. change Int64.max_unsigned with 18446744073709551615. exact N. }
  set (s0 := Ptrofs.to_int64 (Ptrofs.repr (sizeof ge (Tstruct cobj noattr)))).
  assert (S0: Int64.unsigned s0 = lean_ctor_object_size) by (unfold s0; rewrite SZ; reflexivity).
  set (p := Int64.mul (Int64.repr 8) (Int64.repr (Int.unsigned y))).
  assert (P: Int64.unsigned p = 8 * Int.unsigned y).
  { unfold p, Int64.mul. rewrite (R 8) by zl UY UZ. rewrite (R (Int.unsigned y)) by zl UY UZ.
    apply R. zl UY UZ. }
  set (q := Int64.add s0 p).
  assert (Q: Int64.unsigned q = lean_ctor_object_size + 8 * Int.unsigned y).
  { unfold q, Int64.add. rewrite S0, P. apply R. unfold lean_ctor_object_size. zl UY UZ. }
  set (r := Int64.add q (Int64.repr (Int.unsigned z))).
  assert (E: Int.repr (Int64.unsigned r) = ctor_size y z).
  { unfold r, Int64.add, ctor_size. rewrite Q, (R (Int.unsigned z)) by zl UY UZ.
    rewrite R; [reflexivity | unfold lean_ctor_object_size; zl UY UZ]. }
  rewrite <- E in KO.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [Hd|[Hd|[Hd|[]]]]; inv Hd;
    (eexists _, _; split; [tmp | reflexivity]). }
  eapply star_left. { apply step_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := mul_checked_out) (t := E0) (m' := m) (v := Vlong p)
      (vargs := Vlong (Int64.repr 8) :: Vlong (Int64.repr (Int.unsigned y)) :: nil);
      [exact SM | exact FM | symmetry; exact TM | reflexivity | ev | exact BM | ].
    exists (Int64.repr 8), (Int64.repr (Int.unsigned y)). split; [reflexivity|].
    split; [rewrite (R 8) by zl UY UZ; rewrite R by zl UY UZ; zl UY UZ|]. split; [reflexivity|].
    split; reflexivity. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_trans.
  { eapply call_star with (K := add_checked_out) (t := E0) (m' := m) (v := Vlong q)
      (vargs := Vlong s0 :: Vlong p :: nil);
      [exact SA | exact FA | symmetry; exact TA | reflexivity | ev | exact BA | ].
    exists s0, p. split; [reflexivity|].
    split; [rewrite S0, P; unfold lean_ctor_object_size; zl UY UZ|]. split; [reflexivity|].
    split; reflexivity. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_trans.
  { eapply call_star with (K := add_checked_out) (t := E0) (m' := m) (v := Vlong r)
      (vargs := Vlong q :: Vlong (Int64.repr (Int.unsigned z)) :: nil);
      [exact SA | exact FA | symmetry; exact TA | reflexivity | ev | exact BA | ].
    exists q, (Int64.repr (Int.unsigned z)). split; [reflexivity|].
    split; [rewrite Q, R by zl UY UZ; unfold lean_ctor_object_size; zl UY UZ|]. split; [reflexivity|].
    split; reflexivity. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_trans.
  { eapply call_star with (K := KM) (t := E0) (m' := m1) (v := Vptr b ofs)
      (vargs := Vint (Int.repr (Int64.unsigned r)) :: nil);
      [exact SC | exact FC | symmetry; exact TC | reflexivity | ev | exact BC | exact KO]. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_trans. { apply SO. ev. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := st_header_out) (t := E0) (m' := m') (v := Vundef)
      (vargs := Vptr b ofs :: Vint x :: Vint y :: nil);
      [exact SH | exact FH | symmetry; exact TH | reflexivity | ev | exact BH | exact HO]. }
  eapply star_left. { apply step_skip_seq. }
  eapply return_star; [ev | reflexivity | exact CC].
  all: traceEq.
Qed.

(** [lean_io_result_mk_ok] after [SimplLocals]: [r = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(r, 0, a); return r;] (lean.h:3190-3194).  The variable [r] is a temporary;
    [st_r] is its assignment ([sets_ptr]). *)
Definition mk_ok_fn (a r t1 obj alloc cset: ident) (st_r: statement) : function := {|
  fn_return := tobj obj; fn_callconv := cc_default; fn_params := (a, tobj obj) :: nil;
  fn_vars := nil; fn_temps := (r, tobj obj) :: (t1, tobj obj) :: nil;
  fn_body := dbg ((a, tobj obj) :: nil)
    (Ssequence
      (Ssequence
        (Scall (Some t1) (Evar alloc (Tfunction (tuint :: tuint :: tuint :: nil) (tobj obj) cc_default))
          (Econst_int (Int.repr 0) tint :: Econst_int (Int.repr 1) tint :: Econst_int (Int.repr 0) tint :: nil))
        st_r)
      (Ssequence
        (Scall None (Evar cset (Tfunction (tobj obj :: tuint :: tobj obj :: nil) tvoid cc_default))
          (Etempvar r (tobj obj) :: Econst_int (Int.repr 0) tint :: Etempvar a (tobj obj) :: nil))
        (Sreturn (Some (Etempvar r (tobj obj)))))) |}.

(** The outcomes of [lean_io_result_mk_ok(a)] given the outcomes [KA] of [lean_alloc_ctor]
    and [KS] of [lean_ctor_set], at an argument a pointer or a boxed scalar ([ptr_val]): an
    outcome of [KA] at [(0, 1, 0)] that returns a pointer, then an outcome of [KS] that
    stores [a] in its field 0. *)
Definition mk_ok_out (KA KS: contract) : contract := fun vargs m t v m' =>
  exists x b ofs m1, vargs = x :: nil /\ ptr_val x /\ t = E0 /\ v = Vptr b ofs /\
  KA (Vint Int.zero :: Vint Int.one :: Vint Int.zero :: nil) m E0 (Vptr b ofs) m1 /\
  KS (Vptr b ofs :: Vint Int.zero :: x :: nil) m1 E0 Vundef m'.

(** [lean_io_result_mk_ok] for every pointer or boxed scalar: the body calls
    [lean_alloc_ctor(0, 1, 0)] and [lean_ctor_set] and returns the object ([mk_ok_out KA
    KS]), given their bodies (for example [alloc_ctor_meets] and [ctor_set_meets]) and the
    assignment [st_r] ([sets_ptr]). *)
Theorem mk_ok_meets: forall a r t1 obj alloc cset st_r ba ha bs hs KA KS,
  list_norepet (a :: r :: t1 :: nil) ->
  Genv.find_symbol ge alloc = Some ba -> Genv.find_funct_ptr ge ba = Some (Internal ha) ->
  type_of_function ha = Tfunction (tuint :: tuint :: tuint :: nil) (tobj obj) cc_default ->
  body_meets function_entry2 KA ha ge ->
  Genv.find_symbol ge cset = Some bs -> Genv.find_funct_ptr ge bs = Some (Internal hs) ->
  type_of_function hs = Tfunction (tobj obj :: tuint :: tobj obj :: nil) tvoid cc_default ->
  body_meets function_entry2 KS hs ge ->
  sets_ptr st_r r (Etempvar t1 (tobj obj)) ->
  body_meets function_entry2 (mk_ok_out KA KS) (mk_ok_fn a r t1 obj alloc cset st_r) ge.
Proof.
  intros until KS. intros ND SA FA TA BA SS FS TS BS SR. norepet_neq.
  intros vargs m t v m' k (x & b & ofs & m1 & -> & PV & -> & -> & KO & SO) CC.
  assert (CX: forall m0, sem_cast x (tobj obj) (tobj obj) m0 = Some x)
    by (intros; destruct x; try contradiction; reflexivity).
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [Hd|[]]. inv Hd.
    exists x, x. split; [apply PTree.gss | apply CX]. }
  eapply star_left. { apply step_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := KA) (t := E0) (m' := m1) (v := Vptr b ofs)
      (vargs := Vint Int.zero :: Vint Int.one :: Vint Int.zero :: nil);
      [exact SA | exact FA | symmetry; exact TA | reflexivity | ev | exact BA | exact KO]. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_trans. { apply SR. ev. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := KS) (t := E0) (m' := m') (v := Vundef)
      (vargs := Vptr b ofs :: Vint Int.zero :: x :: nil);
      [exact SS | exact FS | symmetry; exact TS | reflexivity | | exact BS | exact SO].
    ev; apply CX. }
  eapply star_left. { apply step_skip_seq. }
  eapply return_star; [ev | reflexivity | exact CC].
  all: traceEq.
Qed.

Local Transparent Mem.load Mem.loadbytes Mem.alloc Mem.free.

(** * The allocation paths of [lean_alloc_ctor] and the field [contract_alloc_ctor]

    Every outcome of [alloc_ctor_out] over [ctor_memory_out] at arguments [ctor_spec]
    accepts is the outcome of the field [contract_alloc_ctor] ([alloc_init_sem ctor_spec],
    LeanRuntimeContracts.v), final memory included: on the small path ([alloc_small_out], the
    object from [lean_alloc_small_object_core] at an aligned size [small_object_size_ok]
    accepts; [alloc_ctor_small_exact]), on the large path ([alloc_big_out mi] at every
    [mi_malloc] outcome relation [mi]; [alloc_ctor_big_exact]) and so on both
    ([alloc_ctor_out_exact]).  The body writes the bytes of the field's [store_list] by other
    stores in another order; the two final memories are equal ([mem_exact]: the same bytes
    and the same written offsets of the fresh block, after the same [Mem.alloc]).  The header
    word that [st_header_out] reads back is the one the allocation path wrote
    ([small_header_word]: [m_cs_sz] over the zeroed first word; [big_header_word]: [m_cs_sz]
    inserted into [mi_malloc]'s word), and the two [bitfield_insert]s give [header_word]
    ([header_word_insert_low]).  The arguments are those [ctor_spec] accepts: there the tag
    and [num_objs] fit their 8-bit fields, which [st_header_out] would cut off otherwise. *)

(** The byte at [q] of [setN vl p c] inside the range: the [(q - p)]-th of [vl]. *)
Lemma setN_get_in: forall vl p c q, p <= q < p + Z.of_nat (length vl) ->
  ZMap.get q (Mem.setN vl p c) = nth (Z.to_nat (q - p)) vl Undef.
Proof.
  induction vl as [|a vl IH]; simpl; intros p c q R; [lia|].
  destruct (zeq q p) as [->|N].
  - rewrite Mem.setN_outside by lia. rewrite ZMap.gss, Z.sub_diag. reflexivity.
  - rewrite IH by lia. replace (Z.to_nat (q - p)) with (S (Z.to_nat (q - (p + 1)))) by lia.
    reflexivity.
Qed.

(** The byte at [q] of the block a store wrote into. *)
Lemma store_get_same: forall chunk m b ofs v m', Mem.store chunk m b ofs v = Some m' ->
  forall q, ZMap.get q (PMap.get b (Mem.mem_contents m')) =
    if zle ofs q && zlt q (ofs + size_chunk chunk)
    then nth (Z.to_nat (q - ofs)) (encode_val chunk v) Undef
    else ZMap.get q (PMap.get b (Mem.mem_contents m)).
Proof.
  intros chunk m b ofs v m' ST q. rewrite (Mem.store_mem_contents _ _ _ _ _ _ ST), PMap.gss.
  assert (E: Z.of_nat (length (encode_val chunk v)) = size_chunk chunk).
  { rewrite encode_val_length, <- size_chunk_conv. reflexivity. }
  destruct (zle ofs q); [destruct (zlt q (ofs + size_chunk chunk))|]; cbn [proj_sumbool andb].
  - apply setN_get_in. lia.
  - apply Mem.setN_outside. lia.
  - apply Mem.setN_outside. lia.
Qed.

Lemma store_get_other: forall chunk m b ofs v m', Mem.store chunk m b ofs v = Some m' ->
  forall b' q, b' <> b ->
  ZMap.get q (PMap.get b' (Mem.mem_contents m')) = ZMap.get q (PMap.get b' (Mem.mem_contents m)).
Proof.
  intros chunk m b ofs v m' ST b' q D. rewrite (Mem.store_mem_contents _ _ _ _ _ _ ST), PMap.gso by exact D.
  reflexivity.
Qed.

Lemma valid_access_same_access: forall m1 m2 chunk b ofs p,
  Mem.mem_access m1 = Mem.mem_access m2 -> Mem.valid_access m1 chunk b ofs p ->
  Mem.valid_access m2 chunk b ofs p.
Proof.
  intros m1 m2 chunk b ofs p E (R & AL). split; [|exact AL].
  intros z Z. unfold Mem.perm. rewrite <- E. apply R. exact Z.
Qed.

(** ** Equal final memories

  [mem_exact]: two memories that stores into one block [b] reach from one memory [ma]
  ([from_stores]) are equal when they have, at every offset of [b], the same byte and the
  same entry of the byte map ([zkey]: an offset some [Mem.setN] wrote, [setN_zkey],
  [store_key]).  The byte maps are then equal ([PTree.extensionality]) and the proof fields
  of the record [mem] are equal by [Classical_Prop.proof_irrelevance] (from
  [Classical_Prop.classic], in compose/trusted-assumptions.txt). *)
Definition zkey (c: ZMap.t memval) (q: Z) : bool :=
  match PTree.get (ZIndexed.index q) (snd c) with Some _ => true | None => false end.

Local Ltac zcases := repeat match goal with
  | |- context [zle ?x ?y] => destruct (zle x y)
  | |- context [zlt ?x ?y] => destruct (zlt x y)
  end; cbn [proj_sumbool andb orb].

Lemma setN_zkey: forall vl p c q,
  zkey (Mem.setN vl p c) q = (zle p q && zlt q (p + Z.of_nat (length vl))) || zkey c q.
Proof.
  induction vl as [|a vl IH]; intros p c q; cbn [Mem.setN length].
  - zcases; first [reflexivity | lia].
  - rewrite IH. unfold zkey at 1. unfold ZMap.set, PMap.set. cbn [snd]. rewrite PTree.gsspec.
    destruct (peq (ZIndexed.index q) (ZIndexed.index p)) as [E|N].
    + apply ZIndexed.index_inj in E. subst q. zcases; first [reflexivity | lia].
    + assert (q <> p) by (intros ->; congruence). zcases; first [reflexivity | lia].
Qed.

Lemma store_key: forall chunk m b ofs v m', Mem.store chunk m b ofs v = Some m' ->
  forall q, zkey (PMap.get b (Mem.mem_contents m')) q =
    (zle ofs q && zlt q (ofs + size_chunk chunk)) || zkey (PMap.get b (Mem.mem_contents m)) q.
Proof.
  intros chunk m b ofs v m' ST q. rewrite (Mem.store_mem_contents _ _ _ _ _ _ ST), PMap.gss,
    setN_zkey, encode_val_length, <- size_chunk_conv. reflexivity.
Qed.

Lemma setN_fst: forall vl p (c: ZMap.t memval), fst (Mem.setN vl p c) = fst c.
Proof. induction vl as [|a vl IH]; intros p c; cbn [Mem.setN]; [reflexivity | rewrite IH; reflexivity]. Qed.

(** [m] is [ma] with other bytes in block [b] only. *)
Definition from_stores (ma: mem) (b: block) (m: mem) : Prop :=
  Mem.mem_contents m = PMap.set b (PMap.get b (Mem.mem_contents m)) (Mem.mem_contents ma) /\
  fst (PMap.get b (Mem.mem_contents m)) = fst (PMap.get b (Mem.mem_contents ma)) /\
  Mem.mem_access m = Mem.mem_access ma /\ Mem.nextblock m = Mem.nextblock ma.

Lemma from_store0: forall chunk ma b ofs v m, Mem.store chunk ma b ofs v = Some m ->
  from_stores ma b m.
Proof.
  intros chunk ma b ofs v m ST. unfold from_stores.
  rewrite (Mem.store_mem_contents _ _ _ _ _ _ ST), PMap.gss, (Mem.store_access _ _ _ _ _ _ ST),
    (Mem.nextblock_store _ _ _ _ _ _ ST), setN_fst.
  repeat split.
Qed.

Lemma from_store: forall ma b m chunk ofs v m', from_stores ma b m ->
  Mem.store chunk m b ofs v = Some m' -> from_stores ma b m'.
Proof.
  intros ma b m chunk ofs v m' (C & F & A & N) ST. unfold from_stores.
  rewrite (Mem.store_mem_contents _ _ _ _ _ _ ST), PMap.gss, (Mem.store_access _ _ _ _ _ _ ST),
    (Mem.nextblock_store _ _ _ _ _ _ ST), setN_fst.
  split; [|split; [exact F | split; [exact A | exact N]]].
  set (X := Mem.setN _ _ _).
  rewrite C. apply PMap.set2.
Qed.

Theorem mem_exact: forall ma b m1 m2, from_stores ma b m1 -> from_stores ma b m2 ->
  (forall q, ZMap.get q (PMap.get b (Mem.mem_contents m1)) =
             ZMap.get q (PMap.get b (Mem.mem_contents m2))) ->
  (forall q, zkey (PMap.get b (Mem.mem_contents m1)) q =
             zkey (PMap.get b (Mem.mem_contents m2)) q) ->
  m1 = m2.
Proof.
  intros ma b m1 m2 (C1 & F1 & A1 & N1) (C2 & F2 & A2 & N2) G K.
  assert (E: PMap.get b (Mem.mem_contents m1) = PMap.get b (Mem.mem_contents m2)).
  { rewrite <- F2 in F1. revert F1 G K.
    generalize (PMap.get b (Mem.mem_contents m1)) (PMap.get b (Mem.mem_contents m2)).
    intros [d1 t1] [d2 t2]. cbn [fst]. intros <- G K. f_equal.
    apply PTree.extensionality. intros i.
    assert (I: exists q, i = ZIndexed.index q)
      by (destruct i as [i|i|]; [exists (Zneg i) | exists (Zpos i) | exists 0]; reflexivity).
    destruct I as (q & ->). specialize (G q). specialize (K q).
    unfold ZMap.get, PMap.get, zkey in G, K. cbn [fst snd] in G, K.
    destruct (PTree.get (ZIndexed.index q) t1), (PTree.get (ZIndexed.index q) t2); congruence. }
  assert (C: Mem.mem_contents m1 = Mem.mem_contents m2) by (rewrite C1, C2, E; reflexivity).
  assert (A: Mem.mem_access m1 = Mem.mem_access m2) by congruence.
  assert (N: Mem.nextblock m1 = Mem.nextblock m2) by congruence.
  clear - C A N. destruct m1, m2; cbn in *; subst. f_equal; apply Classical_Prop.proof_irrelevance.
Qed.

(** [mem_access] and [nextblock] through the stores of the context, down to a common
    memory. *)
Local Ltac acc := repeat match goal with
  | H: Mem.store _ ?m1 _ _ _ = Some ?m2 |- context [Mem.mem_access ?m2] =>
      rewrite (Mem.store_access _ _ _ _ _ _ H) end; reflexivity.
Local Ltac nxt := repeat match goal with
  | H: Mem.store _ ?m1 _ _ _ = Some ?m2 |- context [Mem.nextblock ?m2] =>
      rewrite (Mem.nextblock_store _ _ _ _ _ _ H) end; reflexivity.
(** The bytes of block [b] through the stores of the context, then the cases of the
    offset. *)
Local Ltac bytes := repeat match goal with
  | H: Mem.store _ ?m1 ?b _ _ = Some ?m2 |- context [ZMap.get _ (PMap.get ?b (Mem.mem_contents ?m2))] =>
      rewrite (store_get_same _ _ _ _ _ _ H) end;
  try change (size_chunk Mptr) with 8; cbn [size_chunk];
  repeat match goal with
  | |- context [zle ?x ?y] => destruct (zle x y); try (exfalso; lia)
  | |- context [zlt ?x ?y] => destruct (zlt x y); try (exfalso; lia)
  end; cbn [proj_sumbool andb]; reflexivity.
(** [from_stores] through the stores of the context, and the written offsets of block [b]
    through them, then the cases of the offset. *)
Local Ltac chain := repeat match goal with
  | |- from_stores ?ma ?b ?m =>
      first [eapply from_store0; eassumption | eapply from_store; [|eassumption]] end.
Local Ltac keys := repeat match goal with
  | H: Mem.store _ ?m1 ?b _ _ = Some ?m2 |- context [zkey (PMap.get ?b (Mem.mem_contents ?m2)) _] =>
      rewrite (store_key _ _ _ _ _ _ H) end;
  try change (size_chunk Mptr) with 8; cbn [size_chunk];
  repeat match goal with
  | |- context [zle ?x ?y] => destruct (zle x y); try (exfalso; lia)
  | |- context [zlt ?x ?y] => destruct (zlt x y); try (exfalso; lia)
  end; cbn [proj_sumbool andb orb]; reflexivity.

(** The stores of the small path and those of [contract_alloc_ctor] (with the padding word
    [pd]) end in the same memory. *)
Lemma small_ctor_stores: forall ma b V a (pd: bool) w1 w2 m2 m3 mc mp h1 h2 m',
  Mem.store Mptr ma b (- size_chunk Mptr) V = Some m2 ->
  Mem.store Mint64 m2 b 0 (Vlong Int64.zero) = Some m3 ->
  Mem.store Mint16unsigned m3 b lean_header_word_offset (Vint a) = Some mc ->
  (if pd then Mem.store Mint64 mc b (Int.unsigned a - 8) (Vlong Int64.zero) = Some mp
   else mp = mc) ->
  Mem.store Mint32 mp b 0 (Vint Int.one) = Some h1 ->
  Mem.store Mint32 h1 b lean_header_word_offset (Vint w1) = Some h2 ->
  Mem.store Mint32 h2 b lean_header_word_offset (Vint w2) = Some m' ->
  (pd = true -> 16 <= Int.unsigned a) ->
  LeanRuntimeContracts.store_list ma b
    ((Mptr, - size_chunk Mptr, V)
       :: (if pd then (Mint64, Int.unsigned a - 8, Vlong Int64.zero) :: nil else nil)
       ++ (Mint32, lean_object_m_rc_offset, Vint Int.one)
       :: (Mint32, lean_header_word_offset, Vint w2) :: nil) = Some m'.
Proof.
  intros ma b V a pd w1 w2 m2 m3 mc mp h1 h2 m' S1 S2 S3 PD T1 T2 T3 B.
  unfold lean_header_word_offset, lean_object_m_rc_offset in *.
  change (size_chunk Mptr) with 8 in *.
  destruct pd.
  - specialize (B eq_refl).
    assert (V1: Mem.valid_access m2 Mint64 b (Int.unsigned a - 8) Writable).
    { apply (valid_access_same_access mc); [acc | eapply Mem.store_valid_access_3; exact PD]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vlong Int64.zero) V1) as [t1 U1].
    assert (V2: Mem.valid_access t1 Mint32 b 0 Writable).
    { apply (valid_access_same_access mp); [acc | eapply Mem.store_valid_access_3; exact T1]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint Int.one) V2) as [t2 U2].
    assert (V3: Mem.valid_access t2 Mint32 b 4 Writable).
    { apply (valid_access_same_access h2); [acc | eapply Mem.store_valid_access_3; exact T3]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint w2) V3) as [t3 U3].
    assert (E: m' = t3).
    { pose proof (Int.unsigned_range a) as R.
      apply (mem_exact ma b); [chain | chain | intros q; clear - B R S1 S2 S3 PD T1 T2 T3 U1 U2 U3; bytes
        | intros q; clear - B R S1 S2 S3 PD T1 T2 T3 U1 U2 U3; keys]. }
    subst m'. cbn [LeanRuntimeContracts.store_list app]; rewrite S1, U1, U2, U3; reflexivity.
  - subst mp.
    assert (V2: Mem.valid_access m2 Mint32 b 0 Writable).
    { apply (valid_access_same_access mc); [acc | eapply Mem.store_valid_access_3; exact T1]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint Int.one) V2) as [t2 U2].
    assert (V3: Mem.valid_access t2 Mint32 b 4 Writable).
    { apply (valid_access_same_access h2); [acc | eapply Mem.store_valid_access_3; exact T3]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint w2) V3) as [t3 U3].
    assert (E: m' = t3).
    { apply (mem_exact ma b); [chain | chain | intros q; clear - S1 S2 S3 T1 T2 T3 U2 U3; bytes
        | intros q; clear - S1 S2 S3 T1 T2 T3 U2 U3; keys]. }
    subst m'. cbn [LeanRuntimeContracts.store_list app]; rewrite S1, U2, U3; reflexivity.
Qed.

(** [align8] at a size of at most [2^32 - 8] is [object_size]. *)
Lemma align8_object_size: forall s, 0 <= s <= 4294967288 ->
  Int.unsigned (align8 (Int.repr s)) = LeanRuntimeContracts.object_size s.
Proof.
  intros s R. unfold align8, LeanRuntimeContracts.object_size, align, lean_object_size_delta.
  rewrite (Int.unsigned_repr s) by (change Int.max_unsigned with 4294967295; lia).
  assert (B: forall y, 0 <= y <= 4294967303 -> Int64.unsigned (Int64.repr y) = y).
  { intros y Y. apply Int64.unsigned_repr. change Int64.max_unsigned with 18446744073709551615.
    lia. }
  pose proof (Z.div_mod s 8 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound s 8 ltac:(lia)) as MB.
  unfold Int64.divu, Int64.modu, Int64.mul, Int64.add, Int64.eq.
  rewrite (B s) by lia. rewrite (B 8) by lia. rewrite (B (s / 8)) by lia.
  rewrite (B (s mod 8)) by lia. rewrite (B (s / 8 * 8)) by lia.
  change (Int64.unsigned Int64.zero) with 0.
  destruct (zeq (s mod 8) 0) as [Z0|Z0]; cbv beta iota;
    [change (Int64.unsigned Int64.zero) with 0 | rewrite (B 8) by lia]; rewrite B by lia;
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia);
    Z.div_mod_to_equations; lia.
Qed.

(** The bit [i] of [x + y 2^k], for [x] below [2^k]. *)
Lemma testbit_add_shift: forall x y k i, 0 <= k -> 0 <= x < 2 ^ k -> 0 <= y ->
  Z.testbit (x + y * 2 ^ k) i = if zlt i k then Z.testbit x i else Z.testbit y (i - k).
Proof.
  intros x y k i K X Y. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) K) as P.
  destruct (zlt i k) as [L|L].
  - destruct (zlt i 0) as [N|N]; [rewrite !Z.testbit_neg_r by lia; reflexivity|].
    rewrite <- (Z.mod_pow2_bits_low (x + y * 2 ^ k) k i) by lia.
    rewrite Z_mod_plus_full, Z.mod_small by lia. reflexivity.
  - replace (Z.testbit (x + y * 2 ^ k) i) with (Z.testbit (x + y * 2 ^ k) ((i - k) + k))
      by (f_equal; lia).
    rewrite <- Z.div_pow2_bits by lia. rewrite Z.div_add, Z.div_small by lia. reflexivity.
Qed.

(** The two [bitfield_insert]s of [st_header_out] on a word [c] whose bits 0 to 15
    ([m_cs_sz]) are those of [a] give [header_word] (the [tag] above 8 bits is cut off in
    both). *)
Lemma header_word_insert_low: forall c a no tg,
  (forall i, 0 <= i < 16 -> Int.testbit c i = Int.testbit a i) ->
  Int.unsigned a < 65536 -> Int.unsigned no < 256 ->
  Int.bitfield_insert lean_object_m_other_bit 8
    (Int.bitfield_insert lean_object_m_tag_bit 8 c tg) no =
  LeanRuntimeContracts.header_word (Int.unsigned a) (Int.unsigned no) (Int.unsigned tg).
Proof.
  intros c a no tg LOW A N. pose proof (Int.unsigned_range a). pose proof (Int.unsigned_range no).
  pose proof (Int.unsigned_range tg).
  apply Int.same_bits_eq. intros i I. change Int.zwordsize with 32 in I.
  unfold LeanRuntimeContracts.header_word, lean_object_m_cs_sz_bit, lean_object_m_other_bit,
    lean_object_m_tag_bit.
  rewrite Int.testbit_repr by (change Int.zwordsize with 32; lia).
  rewrite !Int.bits_bitfield_insert by (change Int.zwordsize with 32; lia).
  change (two_p 0) with 1. change (two_p 16) with (2 ^ 16). change (two_p 24) with (2 ^ 8 * 2 ^ 16).
  replace (Int.unsigned a * 1 + Int.unsigned no * 2 ^ 16 + Int.unsigned tg * (2 ^ 8 * 2 ^ 16))
    with (Int.unsigned a + (Int.unsigned no + Int.unsigned tg * 2 ^ 8) * 2 ^ 16) by ring.
  rewrite testbit_add_shift by (change (2 ^ 16) with 65536; change (2 ^ 8) with 256; lia).
  rewrite testbit_add_shift by (change (2 ^ 8) with 256; lia).
  replace (i - 16 - 8) with (i - 24) by lia.
  destruct (zle 16 i); destruct (zlt i (16 + 8)); destruct (zle 24 i); destruct (zlt i (24 + 8));
    destruct (zlt i 16); destruct (zlt (i - 16) 8); cbn [proj_sumbool andb];
    try (rewrite LOW by lia); unfold Int.testbit; try reflexivity; lia.
Qed.

Lemma header_word_insert: forall a no tg,
  Int.unsigned a < 65536 -> Int.unsigned no < 256 ->
  Int.bitfield_insert lean_object_m_other_bit 8
    (Int.bitfield_insert lean_object_m_tag_bit 8 a tg) no =
  LeanRuntimeContracts.header_word (Int.unsigned a) (Int.unsigned no) (Int.unsigned tg).
Proof. intros a no tg. apply header_word_insert_low. reflexivity. Qed.

(** The header word that [st_header_out] reads back on the small path: the [m_cs_sz] the
    core wrote (bytes 4 and 5) and the zeroed bytes 6 and 7, wherever the load is
    permitted. *)
Lemma small_header_word: forall ma b V a (pd: bool) m2 m3 mc mp h1,
  Mem.store Mptr ma b (- size_chunk Mptr) V = Some m2 ->
  Mem.store Mint64 m2 b 0 (Vlong Int64.zero) = Some m3 ->
  Mem.store Mint16unsigned m3 b lean_header_word_offset (Vint a) = Some mc ->
  (if pd then Mem.store Mint64 mc b (Int.unsigned a - 8) (Vlong Int64.zero) = Some mp
   else mp = mc) ->
  Mem.store Mint32 mp b 0 (Vint Int.one) = Some h1 ->
  (pd = true -> 16 <= Int.unsigned a) -> Int.unsigned a < 65536 ->
  Mem.valid_access h1 Mint32 b lean_header_word_offset Readable ->
  Mem.load Mint32 h1 b lean_header_word_offset = Some (Vint a).
Proof.
  intros ma b V a pd m2 m3 mc mp h1 S1 S2 S3 PD T1 B A VA.
  destruct (Mem.valid_access_load _ _ _ _ VA) as [c L]. rewrite L.
  apply Mem.load_result in L. unfold lean_header_word_offset in *.
  change (size_chunk Mptr) with 8 in *.
  replace (Mem.getN (size_chunk_nat Mint32) 4 (PMap.get b (Mem.mem_contents h1)))
    with (map (fun q => ZMap.get q (PMap.get b (Mem.mem_contents h1))) (4 :: 5 :: 6 :: 7 :: nil))
    in L by reflexivity.
  pose proof (Int.unsigned_range a) as R.
  assert (G: forall q, 4 <= q < 8 -> ZMap.get q (PMap.get b (Mem.mem_contents h1)) =
    if zlt q 6 then nth (Z.to_nat (q - 4)) (encode_val Mint16unsigned (Vint a)) Undef
    else nth (Z.to_nat q) (encode_val Mint64 (Vlong Int64.zero)) Undef).
  { intros q Q. clear L. destruct pd; [specialize (B eq_refl)|subst mp];
      repeat match goal with
      | H: Mem.store _ ?m1 ?b _ _ = Some ?m2 |- context [ZMap.get _ (PMap.get ?b (Mem.mem_contents ?m2))] =>
          rewrite (store_get_same _ _ _ _ _ _ H) end;
      cbn [size_chunk];
      repeat match goal with
      | |- context [zle ?x ?y] => destruct (zle x y); try (exfalso; lia)
      | |- context [zlt ?x ?y] => destruct (zlt x y); try (exfalso; lia)
      end; cbn [proj_sumbool andb]; try reflexivity; f_equal; lia. }
  cbn [map] in L. rewrite !G in L by lia. cbn [zlt Z_lt_dec] in L.
  unfold encode_val, inj_bytes, encode_int, rev_if_be in L. change Archi.big_endian with false in L.
  simpl in L. change (Int64.unsigned Int64.zero) with 0 in L. rewrite !Z.div_0_l in L by lia.
  unfold decode_val in L. cbn [proj_bytes] in L. cbv beta iota in L. subst c. do 2 f_equal.
  unfold decode_int, rev_if_be. change Archi.big_endian with false. cbn [int_of_bytes].
  rewrite !Byte.unsigned_repr_eq. change Byte.modulus with 256.
  transitivity (Int.repr (Int.unsigned a)); [f_equal | apply Int.repr_unsigned].
  clear - R A. Z.div_mod_to_equations. lia.
Qed.

(** The stores of the large path ([alloc_big_out]: the header word of [contract_mi_malloc],
    then [m_cs_sz]) and those of [contract_alloc_ctor] end in the same memory. *)
Lemma big_ctor_stores: forall ma b V a w (pd: bool) w1 w2 m2 m3 mc mp h1 h2 m',
  Mem.store Mptr ma b (- size_chunk Mptr) V = Some m2 ->
  Mem.store Mint32 m2 b lean_header_word_offset (Vint w) = Some m3 ->
  Mem.store Mint32 m3 b lean_header_word_offset
    (Vint (Int.bitfield_insert lean_object_m_cs_sz_bit lean_object_m_cs_sz_width w a)) = Some mc ->
  (if pd then Mem.store Mint64 mc b (Int.unsigned a - 8) (Vlong Int64.zero) = Some mp
   else mp = mc) ->
  Mem.store Mint32 mp b 0 (Vint Int.one) = Some h1 ->
  Mem.store Mint32 h1 b lean_header_word_offset (Vint w1) = Some h2 ->
  Mem.store Mint32 h2 b lean_header_word_offset (Vint w2) = Some m' ->
  (pd = true -> 16 <= Int.unsigned a) ->
  LeanRuntimeContracts.store_list ma b
    ((Mptr, - size_chunk Mptr, V)
       :: (if pd then (Mint64, Int.unsigned a - 8, Vlong Int64.zero) :: nil else nil)
       ++ (Mint32, lean_object_m_rc_offset, Vint Int.one)
       :: (Mint32, lean_header_word_offset, Vint w2) :: nil) = Some m'.
Proof.
  intros ma b V a w pd w1 w2 m2 m3 mc mp h1 h2 m' S1 S2 S3 PD T1 T2 T3 B.
  unfold lean_header_word_offset, lean_object_m_rc_offset in *.
  change (size_chunk Mptr) with 8 in *.
  destruct pd.
  - specialize (B eq_refl).
    assert (V1: Mem.valid_access m2 Mint64 b (Int.unsigned a - 8) Writable).
    { apply (valid_access_same_access mc); [acc | eapply Mem.store_valid_access_3; exact PD]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vlong Int64.zero) V1) as [t1 U1].
    assert (V2: Mem.valid_access t1 Mint32 b 0 Writable).
    { apply (valid_access_same_access mp); [acc | eapply Mem.store_valid_access_3; exact T1]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint Int.one) V2) as [t2 U2].
    assert (V3: Mem.valid_access t2 Mint32 b 4 Writable).
    { apply (valid_access_same_access h2); [acc | eapply Mem.store_valid_access_3; exact T3]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint w2) V3) as [t3 U3].
    assert (E: m' = t3).
    { pose proof (Int.unsigned_range a) as R.
      apply (mem_exact ma b); [chain | chain | intros q; clear - B R S1 S2 S3 PD T1 T2 T3 U1 U2 U3; bytes
        | intros q; clear - B R S1 S2 S3 PD T1 T2 T3 U1 U2 U3; keys]. }
    subst m'. cbn [LeanRuntimeContracts.store_list app]; rewrite S1, U1, U2, U3; reflexivity.
  - subst mp.
    assert (V2: Mem.valid_access m2 Mint32 b 0 Writable).
    { apply (valid_access_same_access mc); [acc | eapply Mem.store_valid_access_3; exact T1]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint Int.one) V2) as [t2 U2].
    assert (V3: Mem.valid_access t2 Mint32 b 4 Writable).
    { apply (valid_access_same_access h2); [acc | eapply Mem.store_valid_access_3; exact T3]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint w2) V3) as [t3 U3].
    assert (E: m' = t3).
    { apply (mem_exact ma b); [chain | chain | intros q; clear - S1 S2 S3 T1 T2 T3 U2 U3; bytes
        | intros q; clear - S1 S2 S3 T1 T2 T3 U2 U3; keys]. }
    subst m'. cbn [LeanRuntimeContracts.store_list app]; rewrite S1, U2, U3; reflexivity.
Qed.


Local Ltac unguard H := revert H; match goal with
  | |- context [zle ?x ?y] => destruct (zle x y); [intros H | discriminate] end.

(** Every outcome of [lean_alloc_ctor] on the small path, at arguments [ctor_spec] accepts, is
    an outcome of the field [contract_alloc_ctor], final memory included. *)
Theorem alloc_ctor_small_exact: forall se vargs m t v m',
  LeanRuntimeContracts.ctor_spec vargs <> None ->
  alloc_ctor_out (ctor_memory_out alloc_small_out) vargs m t v m' ->
  LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m'.
Proof.
  intros se vargs m t v m' CS (tg & no & ss & b & ofs & mp & -> & -> & -> & KM & SH).
  destruct KM as (n & b0 & mc & En & _ & Eb & K & PD).
  injection En as <-. injection Eb as <- ->.
  destruct K as (n' & En' & CO). injection En' as <-.
  destruct CO as (a & ma & b1 & m2 & m3 & Ea & _ & Eb1 & OK & A & S1 & S2 & S3).
  injection Ea as Ea. injection Eb1 as <-. rewrite Ea in PD.
  destruct SH as (b2 & o2 & x & y & h1 & c1 & h2 & c2 & E2 & T1 & L1 & T2 & L2 & T3 & _ & _).
  injection E2 as <- <- <- <-.
  unfold Mem.storev, Mem.loadv in T1, L1, T2, L2, T3.
  rewrite Ptrofs.add_zero_l in L1, T2, L2, T3.
  change (Ptrofs.unsigned (Ptrofs.repr lean_header_word_offset)) with lean_header_word_offset
    in L1, T2, L2, T3.
  rewrite Ptrofs.unsigned_zero in T1.
  unguard T1. unguard L1. try unguard T2. try unguard L2. try unguard T3.
  cbv beta iota in T1, L1, T2, L2, T3.
  unfold LeanRuntimeContracts.ctor_spec in CS.
  match type of CS with context [if ?c then _ else _] => destruct c eqn:BD end; [|congruence].
  pose proof BD as BD0. apply andb_prop in BD as [BD BS]. apply andb_prop in BD as [BT BN].
  apply Z.leb_le in BT. apply Z.ltb_lt in BN. apply Z.ltb_lt in BS.
  pose proof (Int.unsigned_range no) as RN. pose proof (Int.unsigned_range ss) as RS.
  set (S := lean_ctor_object_size + 8 * Int.unsigned no + Int.unsigned ss) in *.
  assert (UN: Int.unsigned (ctor_size no ss) = S).
  { unfold ctor_size. apply Int.unsigned_repr. clear - BN BS RN RS.
    unfold S, lean_ctor_object_size, lean_max_ctor_fields, lean_max_ctor_scalars_size in *.
    change Int.max_unsigned with 4294967295. lia. }
  assert (UA: Int.unsigned a = LeanRuntimeContracts.object_size S).
  { rewrite <- Ea. unfold ctor_size. apply align8_object_size. clear - BN BS RN RS.
    unfold S, lean_ctor_object_size, lean_max_ctor_fields, lean_max_ctor_scalars_size in *. lia. }
  unfold LeanRuntimeHelpers.small_object_size_ok, LeanRuntimeHelpers.mi_small_size_max in OK.
  apply andb_prop in OK as [_ OK]. apply Z.leb_le in OK.
  set (pd := Int.ltu (ctor_size no ss) a) in *.
  assert (LT: Z.ltb S (Int.unsigned a) = pd).
  { unfold pd, Int.ltu. rewrite UN. destruct (zlt S (Int.unsigned a));
      [apply Z.ltb_lt | apply Z.ltb_ge]; lia. }
  assert (B: pd = true -> 16 <= Int.unsigned a).
  { intros P. rewrite <- LT in P. apply Z.ltb_lt in P. rewrite UA in P |- *. clear - P RN RS.
    unfold S, lean_ctor_object_size in *.
    unfold LeanRuntimeContracts.object_size, align, lean_object_size_delta in *.
    Z.div_mod_to_equations. lia. }
  assert (A16: Int.unsigned a < 65536) by lia.
  assert (C1: c1 = a).
  { rewrite (small_header_word _ _ _ _ _ _ _ _ _ _ S1 S2 S3 PD T1 B A16
      (Mem.load_valid_access _ _ _ _ _ L1)) in L1. congruence. }
  subst c1. rewrite (Mem.load_store_same _ _ _ _ _ _ T2) in L2. cbn [Val.load_result] in L2.
  injection L2 as <-.
  pose proof (header_word_insert a no tg A16 ltac:(unfold lean_max_ctor_fields in BN; lia)) as HW.
  pose proof (small_ctor_stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ S1 S2 S3 PD T1 T2 T3 B) as SL.
  apply LeanRuntimeContracts.alloc_init_sem_intro
    with (sz := Ptrofs.repr (LeanRuntimeContracts.object_size S))
         (l := (LeanRuntimeContracts.padding_stores S ++
                LeanRuntimeContracts.header_stores (LeanRuntimeContracts.object_size S)
                  (Int.unsigned no) (Int.unsigned tg))%list) (m1 := ma).
  - unfold LeanRuntimeContracts.ctor_spec. rewrite BD0. reflexivity.
  - rewrite <- UA. exact A.
  - unfold LeanRuntimeContracts.object_stores, LeanRuntimeContracts.padding_stores,
      LeanRuntimeContracts.header_stores.
    rewrite <- UA, LT, <- HW. exact SL.
Qed.

(** The header word that [st_header_out] reads back on the large path: the word the body
    wrote with [m_cs_sz]. *)
Lemma big_header_word: forall a w (pd: bool) mc mp h1 b c,
  Mem.load Mint32 mc b lean_header_word_offset = Some (Vint w) ->
  (if pd then Mem.store Mint64 mc b (Int.unsigned a - 8) (Vlong Int64.zero) = Some mp
   else mp = mc) ->
  Mem.store Mint32 mp b 0 (Vint Int.one) = Some h1 ->
  (pd = true -> 16 <= Int.unsigned a) ->
  Mem.load Mint32 h1 b lean_header_word_offset = Some (Vint c) -> c = w.
Proof.
  intros a w pd mc mp h1 b c L0 PD T1 B L. unfold lean_header_word_offset in *.
  rewrite (Mem.load_store_other _ _ _ _ _ _ T1) in L by (right; right; simpl; lia).
  destruct pd; [specialize (B eq_refl) | subst mp].
  - rewrite (Mem.load_store_other _ _ _ _ _ _ PD) in L by (right; left; simpl; lia).
    rewrite L0 in L. congruence.
  - rewrite L0 in L. congruence.
Qed.

(** Every outcome of [lean_alloc_ctor] on the large path (at every outcome relation [mi] of
    [mi_malloc]), at arguments [ctor_spec] accepts, is an outcome of the field
    [contract_alloc_ctor], final memory included. *)
Theorem alloc_ctor_big_exact: forall se mi vargs m t v m',
  LeanRuntimeContracts.ctor_spec vargs <> None ->
  alloc_ctor_out (ctor_memory_out (alloc_big_out mi)) vargs m t v m' ->
  LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m'.
Proof.
  intros se mi vargs m t v m' CS (tg & no & ss & b & ofs & mp & -> & -> & -> & KM & SH).
  destruct KM as (n & b0 & mc & En & _ & Eb & K & PD).
  injection En as <-. injection Eb as <- ->.
  destruct K as (n' & b1 & ma & m2 & w & m3 & En' & _ & Eb1 & GT & A & S1 & S2 & _ & S3).
  injection En' as <-. injection Eb1 as <-.
  remember (align8 (ctor_size no ss)) as a eqn:Ea.
  destruct SH as (b2 & o2 & x & y & h1 & c1 & h2 & c2 & E2 & T1 & L1 & T2 & L2 & T3 & _ & _).
  injection E2 as <- <- <- <-.
  unfold Mem.storev, Mem.loadv in T1, L1, T2, L2, T3.
  rewrite Ptrofs.add_zero_l in L1, T2, L2, T3.
  change (Ptrofs.unsigned (Ptrofs.repr lean_header_word_offset)) with lean_header_word_offset
    in L1, T2, L2, T3.
  rewrite Ptrofs.unsigned_zero in T1.
  unguard T1. unguard L1. try unguard T2. try unguard L2. try unguard T3.
  cbv beta iota in T1, L1, T2, L2, T3.
  unfold LeanRuntimeContracts.ctor_spec in CS.
  match type of CS with context [if ?c then _ else _] => destruct c eqn:BD end; [|congruence].
  pose proof BD as BD0. apply andb_prop in BD as [BD BS]. apply andb_prop in BD as [BT BN].
  apply Z.leb_le in BT. apply Z.ltb_lt in BN. apply Z.ltb_lt in BS.
  pose proof (Int.unsigned_range no) as RN. pose proof (Int.unsigned_range ss) as RS.
  set (S := lean_ctor_object_size + 8 * Int.unsigned no + Int.unsigned ss) in *.
  assert (UN: Int.unsigned (ctor_size no ss) = S).
  { unfold ctor_size. apply Int.unsigned_repr. clear - BN BS RN RS.
    unfold S, lean_ctor_object_size, lean_max_ctor_fields, lean_max_ctor_scalars_size in *.
    change Int.max_unsigned with 4294967295. lia. }
  assert (UA: Int.unsigned a = LeanRuntimeContracts.object_size S).
  { rewrite Ea. unfold ctor_size. apply align8_object_size. clear - BN BS RN RS.
    unfold S, lean_ctor_object_size, lean_max_ctor_fields, lean_max_ctor_scalars_size in *. lia. }
  assert (A16: Int.unsigned a < 65536).
  { rewrite UA. clear - BN BS RN RS.
    unfold S, lean_ctor_object_size, lean_max_ctor_fields, lean_max_ctor_scalars_size in *.
    unfold LeanRuntimeContracts.object_size, align, lean_object_size_delta.
    Z.div_mod_to_equations. lia. }
  assert (P64: Ptrofs.of_int64 (Int64.repr (Int.unsigned a)) = Ptrofs.repr (Int.unsigned a)).
  { unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr; [reflexivity|].
    change Int64.max_unsigned with 18446744073709551615. lia. }
  rewrite P64 in A, S1.
  set (pd := Int.ltu (ctor_size no ss) a) in *.
  assert (LT: Z.ltb S (Int.unsigned a) = pd).
  { unfold pd, Int.ltu. rewrite UN. destruct (zlt S (Int.unsigned a));
      [apply Z.ltb_lt | apply Z.ltb_ge]; lia. }
  assert (B: pd = true -> 16 <= Int.unsigned a) by (intros _; lia).
  assert (C1: c1 = Int.bitfield_insert lean_object_m_cs_sz_bit lean_object_m_cs_sz_width w a).
  { eapply big_header_word; [| exact PD | exact T1 | exact B | exact L1].
    rewrite (Mem.load_store_same _ _ _ _ _ _ S3). reflexivity. }
  subst c1. rewrite (Mem.load_store_same _ _ _ _ _ _ T2) in L2. cbn [Val.load_result] in L2.
  injection L2 as <-.
  assert (HW := header_word_insert_low
    (Int.bitfield_insert lean_object_m_cs_sz_bit lean_object_m_cs_sz_width w a) a no tg).
  rewrite HW in T3; cycle 1.
  { intros i I. unfold lean_object_m_cs_sz_bit, lean_object_m_cs_sz_width.
    rewrite Int.bits_bitfield_insert by (change Int.zwordsize with 32; lia).
    destruct (zle 0 i); destruct (zlt i (0 + 16)); cbn [proj_sumbool andb]; [|lia..].
    rewrite Z.sub_0_r. reflexivity. }
  { exact A16. }
  { unfold lean_max_ctor_fields in BN. lia. }
  pose proof (big_ctor_stores _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S1 S2 S3 PD T1 T2 T3 B) as SL.
  apply LeanRuntimeContracts.alloc_init_sem_intro
    with (sz := Ptrofs.repr (LeanRuntimeContracts.object_size S))
         (l := (LeanRuntimeContracts.padding_stores S ++
                LeanRuntimeContracts.header_stores (LeanRuntimeContracts.object_size S)
                  (Int.unsigned no) (Int.unsigned tg))%list) (m1 := ma).
  - unfold LeanRuntimeContracts.ctor_spec. rewrite BD0. reflexivity.
  - rewrite <- UA. exact A.
  - unfold LeanRuntimeContracts.object_stores, LeanRuntimeContracts.padding_stores,
      LeanRuntimeContracts.header_stores.
    rewrite <- UA, LT. exact SL.
Qed.

(** The open link of the export: every outcome of [lean_alloc_ctor]'s body at the outcomes of
    its callees' bodies ([alloc_ctor_out] over [ctor_memory_out] over both branches of
    [lean_alloc_small_object], [mk_ok_alloc_new]'s relation), at arguments [ctor_spec]
    accepts, is an outcome of the field [contract_alloc_ctor], final memory included. *)
Theorem alloc_ctor_out_exact: forall se mi vargs m t v m',
  LeanRuntimeContracts.ctor_spec vargs <> None ->
  alloc_ctor_out (ctor_memory_out (fun vargs m t v m' =>
    alloc_small_out vargs m t v m' \/ alloc_big_out mi vargs m t v m')) vargs m t v m' ->
  LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec se vargs m t v m'.
Proof.
  intros se mi vargs m t v m' CS
    (tg & no & ss & b & ofs & mp & E1 & E2 & E3 & (n & b0 & mc & En & Et & Eb & K & PD) & SH).
  destruct K as [K|K]; [apply alloc_ctor_small_exact | apply (alloc_ctor_big_exact se mi)];
    try exact CS; exists tg, no, ss, b, ofs, mp; (split; [exact E1|]); (split; [exact E2|]);
    (split; [exact E3|]); (split; [|exact SH]); exists n, b0, mc; auto.
Qed.

(** The stores in the order of the Lean transition [ConstructorAllocationMemory]
    (LeanCodegen/Runtime/Concrete/Alloc.lean: the size word [V], the carrier [c] at
    offset 4, the padding word [pd], the reference count at 0, the header word [w] at 4)
    and the stores of [contract_alloc_ctor] (the size word, [pd], the reference count,
    [w]) end in the same memory, at every block size [bs] with [16 <= bs] when padded:
    the second store at offset 4 overwrites the first. *)
Lemma lean_order_ctor_stores: forall ma b V bs (pd: bool) c w m1 m2 m3 m4 m',
  Mem.store Mptr ma b (- size_chunk Mptr) V = Some m1 ->
  Mem.store Mint32 m1 b lean_header_word_offset (Vint c) = Some m2 ->
  (if pd then Mem.store Mint64 m2 b (bs - 8) (Vlong Int64.zero) = Some m3 else m3 = m2) ->
  Mem.store Mint32 m3 b lean_object_m_rc_offset (Vint Int.one) = Some m4 ->
  Mem.store Mint32 m4 b lean_header_word_offset (Vint w) = Some m' ->
  (pd = true -> 16 <= bs) ->
  LeanRuntimeContracts.store_list ma b
    ((Mptr, - size_chunk Mptr, V)
       :: (if pd then (Mint64, bs - 8, Vlong Int64.zero) :: nil else nil)
       ++ (Mint32, lean_object_m_rc_offset, Vint Int.one)
       :: (Mint32, lean_header_word_offset, Vint w) :: nil) = Some m'.
Proof.
  intros ma b V bs pd c w m1 m2 m3 m4 m' S1 S2 PD T1 T2 B.
  unfold lean_header_word_offset, lean_object_m_rc_offset in *.
  change (size_chunk Mptr) with 8 in *.
  destruct pd.
  - specialize (B eq_refl).
    assert (V1: Mem.valid_access m1 Mint64 b (bs - 8) Writable).
    { apply (valid_access_same_access m2); [acc | eapply Mem.store_valid_access_3; exact PD]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vlong Int64.zero) V1) as [t1 U1].
    assert (V2: Mem.valid_access t1 Mint32 b 0 Writable).
    { apply (valid_access_same_access m3); [acc | eapply Mem.store_valid_access_3; exact T1]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint Int.one) V2) as [t2 U2].
    assert (V3: Mem.valid_access t2 Mint32 b 4 Writable).
    { apply (valid_access_same_access m4); [acc | eapply Mem.store_valid_access_3; exact T2]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint w) V3) as [t3 U3].
    assert (E: m' = t3).
    { apply (mem_exact ma b); [chain | chain | intros q; clear - B S1 S2 PD T1 T2 U1 U2 U3; bytes
        | intros q; clear - B S1 S2 PD T1 T2 U1 U2 U3; keys]. }
    subst m'. cbn [LeanRuntimeContracts.store_list app]; rewrite S1, U1, U2, U3; reflexivity.
  - subst m3.
    assert (V2: Mem.valid_access m1 Mint32 b 0 Writable).
    { apply (valid_access_same_access m2); [acc | eapply Mem.store_valid_access_3; exact T1]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint Int.one) V2) as [t2 U2].
    assert (V3: Mem.valid_access t2 Mint32 b 4 Writable).
    { apply (valid_access_same_access m4); [acc | eapply Mem.store_valid_access_3; exact T2]. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint w) V3) as [t3 U3].
    assert (E: m' = t3).
    { apply (mem_exact ma b); [chain | chain | intros q; clear - S1 S2 T1 T2 U2 U3; bytes
        | intros q; clear - S1 S2 T1 T2 U2 U3; keys]. }
    subst m'. cbn [LeanRuntimeContracts.store_list app]; rewrite S1, U2, U3; reflexivity.
Qed.


Local Close Scope string_scope.

End BODIES.

(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * D1 instances: lean.h helper bodies that meet their contracts

  ccomp-cert writes the bodies of lean.h [static inline] helpers as internal functions in its
  Clight export of the C4 modules (ToneOf, ExitSeven, EmptyByte and the wrappers ToneOfWrap,
  ExitSevenWrap; Lean 4.35's lean.h with audit/compcert/lean_is_scalar_adapted.patch), where
  the Lean-side Clight program calls them as external functions.  This file proves
  [body_meets function_entry2] for those bodies, in the form CompCert's
  [SimplLocals.transf_function] gives them, and, for the helpers that have a field in the
  contract records, the direct lemma: the body produces every outcome of the field (the
  section "The contract fields, the initialized header and the direct lemmas").

  Each body is a Rocq function of the identifiers ccomp chose (parameters, temporaries, the
  [lean_object] composite and its fields, the callees), so each theorem holds for every
  choice of them with the stated distinctness.  Each body is also a function of a wrapper
  [dbg] that stands for the debug annotations SimplLocals adds around a body under [-g]; the
  theorems hold for every [dbg] that runs to the body with no event ([debug_ok]), and
  [debug_ok_plain] is the wrapper without annotations (ccomp without [-g]).  No theorem
  depends on CompCert's Parameter [Compopts.debug], and the file states no SimplLocals
  definition.  audit/compcert/HelperExports.v proves [debug_ok] at
  [SimplLocals.add_debug_params] ([debug_ok_simpl], with and without [-g]), and
  audit/compcert/helper_exports.sh, a step of compose/run.sh, checks by [vm_compute] for the
  eight exports that [SimplLocals.transf_function] of each export's helper is this function at
  that module's identifiers and at [SimplLocals.add_debug_params], and that the export's
  [lean_object] and [lean_ctor_object] composites satisfy [obj_layout] and [ctor_layout]; it
  fails the run on a mismatch and on a helper without a body in both files (HelperBodies.v
  and HelperAlloc.v; all 26 helpers of the eight exports have one).

  Proved, each for one helper body at the pinned lean.h, every argument and memory its
  contract allows and every caller continuation:
  - [box_meets]: [lean_box(n)] returns [(n << 1) | 1] ([box_out]).
  - [box_uint32_meets]: [lean_box_uint32(n)] returns [2 n + 1] ([box_uint32_out], the
    outcomes of [contract_box_uint32], [box_uint32_field_eq]), given a [lean_box] body that
    meets [box_out]; it runs the 64-bit branch, since [sizeof(void* ) == 4] is false.
  - [ptr_tag_meets]: [lean_ptr_tag(o)] returns bits 24 to 31 of the 32-bit header word at
    offset 4 when that word loads as an integer and the composite is lean_object's
    ([obj_layout]).
  - [is_result_meets]: [lean_io_result_is_error] ([c = 1]) and [lean_io_result_is_ok]
    ([c = 0]) return [m_tag == c] ([is_result_out c]), given a [lean_ptr_tag] body that meets
    [ptr_tag_out].  It takes two premises the contract does not state: the header word loads
    as an integer (the body reads the bitfield through the word, the contract reads the byte;
    the word gives the byte by [load_top_byte]), and the object does not wrap around the
    address space.  [is_error_direct] removes both at an object pointer whose header word is
    initialized ([obj_arg], [hdr_init]).
  - [to_ctor_meets]: [lean_to_ctor(o)] returns [o] ([same_out]).
  - [obj_cptr_meets]: [lean_ctor_obj_cptr(o)] returns [o + 8] ([objs_out]), given a
    [lean_to_ctor] body that meets [same_out] and lean.h's [lean_ctor_object] layout
    ([ctor_layout]).
  - [ctor_set_meets]: [lean_ctor_set(o, i, v)] stores [v] by [Mptr] at [o + 8 + 8 i]
    ([ctor_set_out]: the outcomes of [contract_ctor_set] when [v] is a pointer or a boxed
    scalar, [ptr_val]), given a [lean_ctor_obj_cptr] body that meets [objs_out];
    [ctor_set_direct] states it against the field, with [ptr_val] as the premise
    [stored_repr].
  - [set_scalar_meets]: the setter [lean_ctor_set_<t>(o, off, v)] of a scalar of any C type
    [ty] whose access mode is [By_value chunk] stores [v] by [chunk] at [o + 8 + off]
    ([set_scalar_out ty chunk]), given a [lean_ctor_obj_cptr] body that meets [objs_out];
    [set_uint32_meets] is its instance [lean_ctor_set_uint32] ([ty = uint32_t], [Mint32]).
  - [unbox_meets]: [lean_unbox(o)] returns [o >> 1] for a boxed scalar [o] ([unbox_out]).
  - [unbox_uint32_meets]: [lean_unbox_uint32(o)] returns the low 32 bits of [o >> 1]
    ([unbox_uint32_out]), given a [lean_unbox] body that meets [unbox_out]; it runs the
    64-bit branch.
  - [ctor_get_meets]: [lean_ctor_get(o, i)] returns the value that [Mptr] loads at
    [o + 8 + 8 i] when it is a pointer or a boxed scalar ([ctor_get_out]), given a
    [lean_ctor_obj_cptr] body that meets [objs_out].
  - [get_scalar_meets]: the getter [lean_ctor_get_<t>(o, off)] of a scalar of any C type
    [ty] whose access mode is [By_value chunk] returns the value [chunk] loads at
    [o + 8 + off], converted to [ty] ([get_scalar_out ty chunk]), given a
    [lean_ctor_obj_cptr] body that meets [objs_out]; [get_uint32_meets] is its instance
    [lean_ctor_get_uint32].
  - [get_value_meets]: [lean_io_result_get_value(r)] returns field 0 of [r]
    ([get_value_out]), given a [lean_ctor_get] body that meets [ctor_get_out].
  - [get_rc_meets], [set_rc_meets] and [sub_rc_meets]: [lean_internal_get_rc(o)] returns,
    [lean_internal_set_rc(o, n)] sets to [n] and [lean_internal_sub_rc(o, s)] decreases by
    [s] the 32-bit word [m_rc] at [o] ([get_rc_out], [set_rc_out], [sub_rc_out]), given the
    [lean_object] layout ([obj_layout]).
  - [align_meets]: [lean_align(v, a)] for [a <> 0] returns [v / a * a], plus [a] when [a]
    does not divide [v] ([align_out]).
  - [add_checked_meets] and [mul_checked_meets]: [lean_usize_add_checked(a, b)] and
    [lean_usize_mul_checked(a, b)] return [a + b] and [a * b] when the exact result is at
    most [SIZE_MAX] ([add_checked_out], [mul_checked_out]).  The contracts leave out the
    other arguments, for which the bodies call the external [lean_internal_panic_overflow].
  - [st_header_meets]: [lean_set_st_header(o, tag, other)] sets [m_rc] to 1 and stores [tag]
    and [other] into bits 24 to 31 and 16 to 23 of the header word at offset 4
    ([st_header_out]), given a [lean_internal_set_rc] body that meets [set_rc_out]; the
    stores go through [assign_bits_star], a store into any [int] bitfield of a 32-bit
    carrier.
  - [dec_ref_meets]: [lean_dec_ref(o)] with the count [n] at [o] sets it to [n - 1] when
    [n > 1], changes nothing when [n = 0], and otherwise has an outcome of [C]
    ([dec_ref_out C]), given [lean_internal_get_rc] and [lean_internal_sub_rc] bodies that
    meet [get_rc_out] and [sub_rc_out] and an external [lean_dec_ref_cold] whose semantics
    allows every outcome of [C].  [dec_ref_free_meets] is its instance at the outcomes of
    [contract_dec_ref] ([free_out], [dec_ref_field_eq]), given a [lean_dec_ref_cold] that
    allows them, the statement of [contract_dec_ref_cold]: a premise, not proved here.
  - [alloc_small_meets]: the small branch of [lean_alloc_small_object(n)]: for every [n]
    whose aligned size [align8 n] [small_object_size_ok] accepts, the body calls
    [lean_align(n, 8)], then the external [lean_alloc_small_object_core] at [align8 n], and
    returns its result ([alloc_small_out], the outcomes [core_out] of
    [contract_alloc_small_object_core] at [align8 n]), given a [lean_align] body that meets
    [align_out], the conversion [st] of the aligned size to [unsigned] ([sets_l2i];
    [HelperExports.sset_debug_l2i] proves it of SimplLocals' [Sset_debug]) and an external
    that allows [core_out] ([core_field_allows] at a semantics that meets the record).
  - [alloc_big_meets]: the large branch of [lean_alloc_small_object(n)], the statement
    [alloc_big]: for every [n] whose aligned size is above [128 * 8], the body calls
    [lean_inc_heartbeat], then the external [mi_malloc] at [align8 n], finds the result
    not [NULL], stores [align8 n] into the bitfield [m_cs_sz] ([cs_offset]) and returns the
    block ([alloc_big_out mi]: an outcome of the [mi_malloc] semantics [mi] at a fresh block
    whose header word [w] is defined, then that store), given the same [lean_align] body and
    conversion, the pointer copies [st_mem] and [st_o] ([sets_ptr];
    [HelperExports.sset_debug_ptr]), a [lean_inc_heartbeat] that returns with the memory
    unchanged and a [mi_malloc] that allows [mi].  [alloc_small_object_meets] is the body on
    both branches, [alloc_small_out \/ alloc_big_out mi], and [alloc_big_out_exists] gives
    an outcome of [alloc_big_out] at the record's [mi_malloc] field for each such [n].
  - [ctor_memory_meets]: [lean_alloc_ctor_memory(n)] for every [n]: the body calls
    [lean_align(n, 8)] and [lean_alloc_small_object(n)], and when the aligned size [align8 n]
    is above [n] stores the 64-bit 0 into the last 8 bytes below it ([ctor_memory_out K]),
    given a [lean_align] body that meets [align_out], a [lean_alloc_small_object] body that
    meets [K] ([alloc_small_object_meets] gives one) and the assignments of [sz1], [r] and
    [end] ([sets_l2i], [sets_ptr]).  [align8_ge] and [last_word_offset] place the store.
    [ctor_memory_out_exists] gives an outcome of [ctor_memory_out] at the [K] of
    [alloc_small_object_meets] for each [n] whose aligned size is above 1024 ([align8_div]:
    the store is aligned).
  - The fields: [box_uint32_field_eq], [is_error_field_eq], [ctor_set_field_eq] and
    [dec_ref_field_eq] state each of the four fields as [allows] of its outcome relation, and
    [fields_allowed] is their instance at a semantics that meets the record.  [box_uint32_out]
    and [free_out] are their fields' relations; [is_result_out_field] and
    [ctor_set_out_field] give the field from [is_result_out 1] and [ctor_set_out], and
    [is_error_field_out] and [ctor_set_field_out] the converse under [obj_arg] and
    [stored_repr].
  - The header invariant [hdr_init m b] (the 32-bit header word of the object at
    [Vptr b Ptrofs.zero] loads as an integer): [hdr_init_ctor_alloc],
    [hdr_init_small_object_core] and [hdr_init_alloc_object] establish it from the outcomes
    of [contract_alloc_ctor], [contract_alloc_small_object_core] and [contract_alloc_object]
    and keep it at the other objects; [set_rc_hdr],
    [sub_rc_hdr], [ctor_set_hdr], [set_scalar_hdr], [st_header_hdr] and [free_hdr] keep it
    across the helpers that write into objects.
  - The direct lemmas [is_error_direct] ([lean_io_result_is_error]) and [ctor_set_direct]
    ([lean_ctor_set]): the body produces every outcome of its contract field, under
    [obj_arg] and [stored_repr].
  - audit/compcert/HelperAlloc.v: the [allows] form of every other field of the two records
    and their tables; the bodies of [lean_alloc_ctor] and [lean_io_result_mk_ok];
    [mem_exact] and [alloc_ctor_out_exact] (the field, exactly).  audit/compcert/HelperHeader.v:
    the header invariant at the call sites and the allocation contracts as CompCert
    [malloc] and [free] steps.
  The tools: [debug_ok] (the debug annotations), [entry2] (entry of a function without
  variables), [call_star] (a call of an internal function whose body meets a contract),
  [ext_call_star] (a call of an external function at an outcome of its semantics),
  [return_star], [assign_return_star] (a store that ends a [void] body), [elem_addr]
  (address arithmetic), [objs_offset] (the offset of [m_objs]), [rc_offset], [rc_lvalue]
  (the lvalue [o->m_rc]), [other_offset], [cs_offset], [assign_bits_star], [size_of_uint]
  and [meets_weaken].

  The release route is the direct lemmas.  [Internalize.int_body] also needs
  [ext_meets K ef ge] (every outcome the external's semantics allows, [K] allows): an upper
  bound on CompCert's Parameter [external_functions_sem] at a helper that the compiled
  program does not call, while the contract records bound it from below, so no theorem here
  takes it.  Open: a relation
  between the bodies after SimplLocals ([semantics2]) and the Lean side's front-end classes
  before it ([semantics1]). *)

From Stdlib Require Import String ZArith.
From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight Clightdefs.
Require Import Bridge.Internalize Bridge.LeanHeaderConstants.
Require Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.

(** [lean_object *], with [obj] the identifier of the composite. *)
Definition tobj (obj: ident) : type := tptr (Tstruct obj noattr).

(** Function entry by the lemma [e] ([entry2] below and its instances in the files that
    continue this one), a temporary's value and an expression: the steps the proofs share. *)
Ltac entry_with e := apply e; simpl;
  [ repeat constructor; simpl; intuition congruence
  | intros ? ? ? ?; simpl in *; intuition congruence
  | reflexivity | reflexivity ].

Ltac tmp := try unfold set_opttemp; rewrite ?PTree.gso by congruence; apply PTree.gss.

Ltac ev := repeat match goal with
  | |- eval_expr _ _ _ _ (Etempvar _ _) _ => eapply eval_Etempvar; tmp
  | |- eval_expr _ _ _ _ (Ecast _ _) _ => eapply eval_Ecast
  | |- eval_expr _ _ _ _ (Ebinop _ _ _ _) _ => eapply eval_Ebinop
  | |- eval_expr _ _ _ _ (Econst_int _ _) _ => apply eval_Econst_int
  | |- eval_expr _ _ _ _ (Esizeof _ _) _ => apply eval_Esizeof
  | |- eval_exprlist _ _ _ _ nil _ _ => constructor
  | |- eval_exprlist _ _ _ _ (_ :: _) _ _ => eapply eval_Econs
  | |- _ = Some _ => reflexivity
  end.

Section BODIES.

Variable ge: genv.

(** Each parameter has a value in [le] that the conversion to its own type accepts. *)
Definition params_set (ps: list (ident * type)) (le: temp_env) (m: mem) : Prop :=
  forall id ty, In (id, ty) ps ->
  exists v v', le ! id = Some v /\ sem_cast v ty (typeconv ty) m = Some v'.

(** A wrapper [w] of function bodies ([dbg] below): [w ps s] is the body [s] of a function
    with parameters [ps] as the compiler leaves it, with the debug annotations of the
    parameters that [SimplLocals.transf_function] adds under [-g] around it.  The theorems
    below hold for every [w] that, in a state where each parameter has a value its type
    accepts, runs to [s] with no event ([debug_ok]).  This file states no annotation of its
    own: [debug_ok_plain] is the instance without annotations (ccomp without [-g], as
    audit/compcert/ccomp_helpers.sh and the C4 builds run it); the instance at
    [SimplLocals.add_debug_params] (its value depends on CompCert's Parameter
    [Compopts.debug]) is [debug_ok_simpl] in audit/compcert/HelperExports.v. *)
Definition debug_ok (w: list (ident * type) -> statement -> statement) : Prop :=
  forall f ps s k e le m, params_set ps le m ->
  star (stepf function_entry2) ge (State f (w ps s) k e le m) E0 (State f s k e le m).

Lemma debug_ok_plain: debug_ok (fun _ s => s).
Proof. intros f ps s k e le m _. apply star_refl. Qed.

Variable dbg: list (ident * type) -> statement -> statement.
Hypothesis DBG: debug_ok dbg.

(** Entry of a function without variables under [function_entry2]: no allocation. *)
Lemma entry2: forall f vargs m le k,
  list_norepet (var_names (fn_params f)) ->
  list_disjoint (var_names (fn_params f)) (var_names (fn_temps f)) ->
  fn_vars f = nil ->
  bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) = Some le ->
  stepf function_entry2 ge (Callstate (Internal f) vargs k m) E0 (State f (fn_body f) k empty_env le m).
Proof.
  intros f vargs m le k N D V B. apply step_internal_function.
  constructor; try rewrite V; auto; constructor.
Qed.

Lemma return_star: forall f a v v' k le m,
  eval_expr ge empty_env le m a v -> sem_cast v (typeof a) (fn_return f) m = Some v' -> is_call_cont k ->
  star (stepf function_entry2) ge (State f (Sreturn (Some a)) k empty_env le m) E0 (Returnstate v' k m).
Proof.
  intros f a v v' k le m E C CC.
  assert (CK: call_cont k = k) by (destruct k; simpl in CC; tauto).
  apply star_one. rewrite <- CK at 2. eapply step_return_1; eauto.
Qed.

(** A call of the internal function [h] at [g], whose body meets [K], at an outcome of [K]. *)
Lemma call_star: forall f optid g tyf targs tres cc args le m b h vargs K t v m' k,
  Genv.find_symbol ge g = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  tyf = type_of_function h -> classify_fun tyf = fun_case_f targs tres cc ->
  eval_exprlist ge empty_env le m args targs vargs ->
  body_meets function_entry2 K h ge -> K vargs m t v m' ->
  star (stepf function_entry2) ge (State f (Scall optid (Evar g tyf) args) k empty_env le m) t
    (State f Sskip k empty_env (set_opttemp optid v le) m').
Proof.
  intros until k. intros S F T C A BM KO.
  eapply star_left.
  { eapply step_call.
    - exact C.
    - eapply eval_Elvalue. { apply eval_Evar_global; [apply PTree.gempty | exact S]. }
      apply deref_loc_reference. subst tyf. reflexivity.
    - exact A.
    - simpl. rewrite F. reflexivity.
    - simpl. subst tyf. unfold type_of_function in *. simpl in C. congruence. }
  eapply star_trans. { apply BM; [exact KO | exact I]. }
  apply star_one. apply step_returnstate.
  all: traceEq.
Qed.

(** The entry step of the proofs below. *)
Ltac entry_tac := entry_with entry2.

(** [lean_box] after [SimplLocals]: [return (lean_object * )(((size_t)n << 1) | 1)]. *)
Definition box_fn (n obj: ident) : function := {|
  fn_return := tobj obj; fn_callconv := cc_default; fn_params := (n, tulong) :: nil;
  fn_vars := nil; fn_temps := nil;
  fn_body := dbg ((n, tulong) :: nil)
    (Sreturn (Some (Ecast (Ebinop Oor (Ebinop Oshl (Ecast (Etempvar n tulong) tulong)
       (Econst_int (Int.repr 1) tint) tulong) (Econst_int (Int.repr 1) tint) tulong) (tobj obj)))) |}.

Definition box_val (n: int64) : int64 := Int64.or (Int64.shl n Int64.one) Int64.one.

(** [lean_box]'s outcomes: memory unchanged, no event, the boxed value. *)
Definition box_out : contract := fun vargs m t v m' =>
  exists n, vargs = Vlong n :: nil /\ t = E0 /\ v = Vlong (box_val n) /\ m' = m.

Theorem box_meets: forall n obj, body_meets function_entry2 box_out (box_fn n obj) ge.
Proof.
  intros n obj vargs m t v m' k (x & -> & -> & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    exists (Vlong x), (Vlong x). split; [apply PTree.gss | reflexivity]. }
  eapply return_star; [ev|reflexivity|exact CC].
  all: traceEq.
Qed.

(** Boxing a 32-bit [n] widened without sign is [2 n + 1]. *)
Lemma box_val_u32: forall n,
  box_val (Int64.repr (Int.unsigned n)) = Int64.repr (2 * Int.unsigned n + 1).
Proof.
  intros n. assert (U: 0 <= Int.unsigned n <= Int.max_unsigned) by apply Int.unsigned_range_2.
  assert (M: Int.max_unsigned = 4294967295) by reflexivity.
  assert (M64: Int64.max_unsigned = 18446744073709551615) by reflexivity.
  unfold box_val. rewrite <- Int64.add_is_or.
  - rewrite Int64.shl_mul_two_p. unfold Int64.add, Int64.mul.
    change (two_p (Int64.unsigned Int64.one)) with 2.
    rewrite (Int64.unsigned_repr (Int.unsigned n)) by lia.
    change (Int64.unsigned (Int64.repr 2)) with 2.
    rewrite Int64.unsigned_repr by lia.
    change (Int64.unsigned Int64.one) with 1. f_equal. lia.
  - apply Int64.same_bits_eq. intros i Hi.
    rewrite Int64.bits_and, Int64.bits_shl, Int64.bits_one, Int64.bits_zero by lia.
    change (Int64.unsigned Int64.one) with 1.
    destruct (zlt i 1); [reflexivity|]. destruct (zeq i 0); [lia|]. apply andb_false_r.
Qed.

(** [lean_box_uint32] after [SimplLocals]: the branch on [sizeof(void* ) == 4], with
    [lean_alloc_ctor] and [lean_ctor_set_uint32] on 32-bit targets and [lean_box] on 64-bit
    ones. *)
Definition box_uint32_fn (v r t1 t2 obj box alloc set32: ident) (st: statement) : function := {|
  fn_return := tobj obj; fn_callconv := cc_default; fn_params := (v, tuint) :: nil;
  fn_vars := nil; fn_temps := (r, tobj obj) :: (t2, tobj obj) :: (t1, tobj obj) :: nil;
  fn_body := dbg ((v, tuint) :: nil)
    (Sifthenelse (Ebinop Oeq (Esizeof (tptr tvoid) tulong) (Econst_int (Int.repr 4) tint) tint)
      (Ssequence
        (Ssequence
          (Scall (Some t1) (Evar alloc (Tfunction (tuint :: tuint :: tuint :: nil) (tobj obj) cc_default))
            (Econst_int (Int.repr 0) tint :: Econst_int (Int.repr 0) tint :: Esizeof tuint tulong :: nil))
          st)
        (Ssequence
          (Scall None (Evar set32 (Tfunction (tobj obj :: tuint :: tuint :: nil) tvoid cc_default))
            (Etempvar r (tobj obj) :: Econst_int (Int.repr 0) tint :: Etempvar v tuint :: nil))
          (Sreturn (Some (Etempvar r (tobj obj))))))
      (Ssequence
        (Scall (Some t2) (Evar box (Tfunction (tulong :: nil) (tobj obj) cc_default))
          (Etempvar v tuint :: nil))
        (Sreturn (Some (Etempvar t2 (tobj obj)))))) |}.

(** The outcomes of [contract_box_uint32] (LeanRuntimeContracts.v). *)
Definition box_uint32_out : contract := fun vargs m t v m' =>
  exists n, vargs = Vint n :: nil /\ t = E0 /\ v = Vlong (Int64.repr (2 * Int.unsigned n + 1)) /\ m' = m.

Theorem box_uint32_meets: forall v r t1 t2 obj box alloc set32 st b h,
  v <> r -> v <> t2 -> v <> t1 ->
  Genv.find_symbol ge box = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tulong :: nil) (tobj obj) cc_default ->
  body_meets function_entry2 box_out h ge ->
  body_meets function_entry2 box_uint32_out (box_uint32_fn v r t1 t2 obj box alloc set32 st) ge.
Proof.
  intros v r t1 t2 obj box alloc set32 st b h D1 D2 D3 S F T BM vargs m t res m' k
    (n & -> & -> & -> & ->) CC.
  rewrite <- box_val_u32.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    exists (Vint n), (Vint n). split; [apply PTree.gss | reflexivity]. }
  eapply star_left. { eapply step_ifthenelse with (b := false); [ev | reflexivity]. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := box_out) (t := E0) (m' := m)
      (v := Vlong (box_val (Int64.repr (Int.unsigned n))));
      [exact S | exact F | symmetry; exact T | reflexivity | ev | exact BM | ].
    eexists; repeat split; reflexivity. }
  eapply star_left. { apply step_skip_seq. }
  eapply return_star; [ev | reflexivity | exact CC].
  all: traceEq.
Qed.

(** The byte at [ofs + 3] of a 32-bit word that loads as an integer [c] is bits 24 to 31 of
    [c] (x86 is little-endian). *)
Lemma load_top_byte: forall m b ofs c,
  Mem.load Mint32 m b ofs = Some (Vint c) ->
  Mem.load Mint8unsigned m b (ofs + 3) = Some (Vint (Int.zero_ext 8 (Int.shru c (Int.repr 24)))).
Proof.
  intros m b ofs c L.
  destruct (Mem.load_loadbytes _ _ _ _ _ L) as (bytes & LB & DEC).
  pose proof (Mem.loadbytes_length _ _ _ _ _ LB) as LEN.
  change (size_chunk Mint32) with (3 + 1) in LB.
  destruct (Mem.loadbytes_split _ _ _ _ _ _ LB) as (l1 & l2 & L1 & L2 & APP); try lia.
  pose proof (Mem.loadbytes_length _ _ _ _ _ L1) as LEN1.
  pose proof (Mem.loadbytes_length _ _ _ _ _ L2) as LEN2.
  destruct l1 as [|x0 [|x1 [|x2 [|]]]]; try discriminate.
  destruct l2 as [|x3 [|]]; try discriminate.
  subst bytes. change 1 with (size_chunk Mint8unsigned) in L2.
  rewrite (Mem.loadbytes_load _ _ _ _ _ L2) by (apply Z.divide_1_l). f_equal.
  destruct x0; try discriminate; destruct x1; try discriminate;
  destruct x2; try discriminate; destruct x3; try discriminate.
  unfold decode_val in *. simpl in DEC |- *. inv DEC. f_equal.
  unfold decode_int, rev_if_be. change Archi.big_endian with false. simpl.
  rewrite Int.shru_div_two_p. change (two_p (Int.unsigned (Int.repr 24))) with 16777216.
  pose proof (Byte.unsigned_range i). pose proof (Byte.unsigned_range i0).
  pose proof (Byte.unsigned_range i1). pose proof (Byte.unsigned_range i2).
  change Byte.modulus with 256 in *.
  rewrite Int.unsigned_repr by (unfold Int.max_unsigned; simpl; lia).
  f_equal. f_equal.
  apply Z.div_unique with (r := Byte.unsigned i + Byte.unsigned i0 * 256 + Byte.unsigned i1 * 65536); lia.
Qed.

(** The header word of [lean_object] (lean.h): [m_rc], then the bitfields [m_cs_sz:16],
    [m_other:8] and [m_tag:8] in one 32-bit unit. *)
Definition obj_members (rc cs other tag: ident) : members :=
  Member_plain rc tint :: Member_bitfield cs I32 Unsigned noattr 16 false ::
  Member_bitfield other I32 Unsigned noattr 8 false ::
  Member_bitfield tag I32 Unsigned noattr 8 false :: nil.

Lemma tag_offset: forall env rc cs other tag,
  tag <> rc -> tag <> cs -> tag <> other ->
  field_offset env tag (obj_members rc cs other tag) =
  OK (lean_header_word_offset, Bits I32 Unsigned lean_object_m_tag_bit 8).
Proof.
  intros env rc cs other tag A B C. unfold field_offset, obj_members. simpl.
  destruct (ident_eq tag rc); [congruence|]. destruct (ident_eq tag cs); [congruence|].
  destruct (ident_eq tag other); [congruence|]. destruct (ident_eq tag tag); [|congruence].
  reflexivity.
Qed.

(** [lean_ptr_tag] after [SimplLocals]: [return o->m_tag]. *)
Definition ptr_tag_fn (o obj tag: ident) : function := {|
  fn_return := tuchar; fn_callconv := cc_default; fn_params := (o, tobj obj) :: nil;
  fn_vars := nil; fn_temps := nil;
  fn_body := dbg ((o, tobj obj) :: nil)
    (Sreturn (Some (Efield (Ederef (Etempvar o (tobj obj)) (Tstruct obj noattr)) tag tint))) |}.

(** [m_tag] of the object at [Vptr b ofs], read as the body reads it: the 32-bit header word
    at [lean_header_word_offset] loads as an integer [w], and the tag is its bits 24 to 31. *)
Definition ptr_tag_out : contract := fun vargs m t v m' =>
  exists b ofs w, vargs = Vptr b ofs :: nil /\
  Mem.loadv Mint32 m (Vptr b (Ptrofs.add ofs (Ptrofs.repr lean_header_word_offset))) = Some (Vint w) /\
  t = E0 /\ v = Vint (Int.zero_ext 8 (Int.shru w (Int.repr lean_object_m_tag_bit))) /\ m' = m.

(** The composite [obj] of [ge] is [lean_object]. *)
Definition obj_layout (obj rc cs other tag: ident) : Prop :=
  exists co, (genv_cenv ge) ! obj = Some co /\ co_members co = obj_members rc cs other tag.

Theorem ptr_tag_meets: forall o obj rc cs other tag,
  tag <> rc -> tag <> cs -> tag <> other -> obj_layout obj rc cs other tag ->
  body_meets function_entry2 ptr_tag_out (ptr_tag_fn o obj tag) ge.
Proof.
  intros o obj rc cs other tag A B C (co & CO & MS) vargs m t v m' k
    (b & ofs & w & -> & L & -> & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    eexists _, _. split; [apply PTree.gss | reflexivity]. }
  eapply return_star; [| |exact CC].
  - eapply eval_Elvalue.
    + eapply eval_Efield_struct.
      * eapply eval_Elvalue. { apply eval_Ederef. eapply eval_Etempvar. apply PTree.gss. }
        apply deref_loc_copy. reflexivity.
      * reflexivity.
      * exact CO.
      * rewrite MS. apply tag_offset; auto.
    + apply deref_loc_bitfield. apply load_bitfield_intro;
        unfold lean_object_m_tag_bit; simpl; try lia; [reflexivity | exact L].
  - unfold sem_cast. simpl. unfold bitfield_extract, first_bit, Int.unsigned_bitfield_extract.
    change Archi.big_endian with false. simpl.
    destruct (intsize_eq I32 IBool); [discriminate|].
    destruct (signedness_eq Unsigned Unsigned); [|congruence]. simpl.
    rewrite Int.zero_ext_idem by lia. reflexivity.
  - traceEq.
  - traceEq.
Qed.

(** [lean_io_result_is_error] ([c = 1]) and [lean_io_result_is_ok] ([c = 0]) after
    [SimplLocals]: [return lean_ptr_tag(r) == c]. *)
Definition is_result_fn (r t1 ptag obj: ident) (c: Z) : function := {|
  fn_return := tbool; fn_callconv := cc_default; fn_params := (r, tobj obj) :: nil;
  fn_vars := nil; fn_temps := (t1, tuchar) :: nil;
  fn_body := dbg ((r, tobj obj) :: nil)
    (Ssequence
      (Scall (Some t1) (Evar ptag (Tfunction (tobj obj :: nil) tuchar cc_default))
        (Etempvar r (tobj obj) :: nil))
      (Sreturn (Some (Ebinop Oeq (Etempvar t1 tuchar) (Econst_int (Int.repr c) tint) tint)))) |}.

(** The outcomes of [contract_io_result_is_error] (LeanRuntimeContracts.v) at [c = 1], for a
    pointer argument whose header word loads as an integer and whose object does not wrap
    around the address space: two premises the contract does not state, which
    [is_error_direct] removes at an initialized object ([obj_arg]). *)
Definition is_result_out (c: Z) : contract := fun vargs m t v m' =>
  exists b ofs w tg, vargs = Vptr b ofs :: nil /\
  Ptrofs.unsigned ofs + lean_object_size <= Ptrofs.max_unsigned /\
  Mem.loadv Mint32 m (Vptr b (Ptrofs.add ofs (Ptrofs.repr lean_header_word_offset))) = Some (Vint w) /\
  Mem.loadv Mint8unsigned m (Val.offset_ptr (Vptr b ofs) (Ptrofs.repr lean_object_m_tag_offset)) = Some (Vint tg) /\
  t = E0 /\ v = Vint (if Int.eq tg (Int.repr c) then Int.one else Int.zero) /\ m' = m.

Theorem is_result_meets: forall r t1 ptag obj c b h,
  r <> t1 ->
  Genv.find_symbol ge ptag = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: nil) tuchar cc_default ->
  body_meets function_entry2 ptr_tag_out h ge ->
  body_meets function_entry2 (is_result_out c) (is_result_fn r t1 ptag obj c) ge.
Proof.
  intros r t1 ptag obj c b h D S F T BM vargs m t v m' k
    (bb & ofs & w & tg & -> & NW & L & LT & -> & -> & ->) CC.
  assert (TG: tg = Int.zero_ext 8 (Int.shru w (Int.repr lean_object_m_tag_bit))).
  { pose proof L as L1. pose proof LT as LT1.
    assert (PM: Ptrofs.max_unsigned = 18446744073709551615) by reflexivity.
    pose proof (Ptrofs.unsigned_range_2 ofs).
    unfold lean_header_word_offset, lean_object_m_tag_offset, lean_object_size, lean_object_m_tag_bit in *.
    simpl in L1, LT1. unfold Ptrofs.add in L1, LT1.
    rewrite (Ptrofs.unsigned_repr 4), Ptrofs.unsigned_repr in L1 by lia.
    rewrite (Ptrofs.unsigned_repr 7), Ptrofs.unsigned_repr in LT1 by lia.
    assert (PMod: Ptrofs.modulus = 18446744073709551616) by reflexivity.
    rewrite zle_true in L1, LT1 by (simpl; lia).
    apply load_top_byte in L1. replace (Ptrofs.unsigned ofs + 4 + 3) with (Ptrofs.unsigned ofs + 7) in L1 by lia.
    congruence. }
  subst tg.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    eexists _, _. split; [apply PTree.gss | reflexivity]. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := ptr_tag_out) (t := E0) (m' := m)
      (v := Vint (Int.zero_ext 8 (Int.shru w (Int.repr lean_object_m_tag_bit))));
      [exact S | exact F | symmetry; exact T | reflexivity | ev | exact BM | ].
    exists bb, ofs, w. repeat split; auto. }
  eapply star_left. { apply step_skip_seq. }
  eapply return_star; [ev | | exact CC].
  { simpl. destruct (Int.eq _ _); reflexivity. }
  all: traceEq.
Qed.

(** A body that meets [K] meets every contract whose outcomes [K] allows. *)
Lemma meets_weaken: forall (K K': contract) f,
  (forall vargs m t v m', K' vargs m t v m' -> K vargs m t v m') ->
  body_meets function_entry2 K f ge -> body_meets function_entry2 K' f ge.
Proof. intros K K' f W B vargs m t v m' k O CC. apply B; auto. Qed.

(** An assignment to a scalar lvalue followed by the end of a [void] function's body. *)
Lemma assign_return_star: forall f a rhs b ofs x x' chunk k le m m',
  eval_lvalue ge empty_env le m a b ofs Full -> eval_expr ge empty_env le m rhs x ->
  sem_cast x (typeof rhs) (typeof a) m = Some x' -> access_mode (typeof a) = By_value chunk ->
  Mem.storev chunk m (Vptr b ofs) x' = Some m' -> is_call_cont k ->
  star (stepf function_entry2) ge (State f (Sassign a rhs) k empty_env le m) E0 (Returnstate Vundef k m').
Proof.
  intros until m'. intros LV E C A ST CC.
  eapply star_left. { eapply step_assign; eauto. eapply assign_loc_value; eauto. }
  apply star_one. apply step_skip_call; auto.
  traceEq.
Qed.

(** The address [p + a + s * u] of element [u] of size [s] of an array at [p + a]. *)
Lemma elem_addr: forall ofs a s u,
  Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr a)) (Ptrofs.mul (Ptrofs.repr s) (Ptrofs.repr u)) =
  Ptrofs.add ofs (Ptrofs.repr (a + s * u)).
Proof.
  intros. rewrite Ptrofs.add_assoc. f_equal. unfold Ptrofs.add, Ptrofs.mul.
  apply Ptrofs.eqm_samerepr, Ptrofs.eqm_sym. apply Ptrofs.eqm_add; [apply Ptrofs.eqm_unsigned_repr |].
  eapply Ptrofs.eqm_trans; [| apply Ptrofs.eqm_unsigned_repr].
  apply Ptrofs.eqm_mult; apply Ptrofs.eqm_unsigned_repr.
Qed.

(** [lean_to_ctor] after [SimplLocals]: [return (lean_ctor_object * )o]. *)
Definition to_ctor_fn (o obj cobj: ident) : function := {|
  fn_return := tptr (Tstruct cobj noattr); fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := dbg ((o, tobj obj) :: nil)
    (Sreturn (Some (Ecast (Etempvar o (tobj obj)) (tptr (Tstruct cobj noattr))))) |}.

(** The pointer argument comes back, memory unchanged. *)
Definition same_out : contract := fun vargs m t v m' =>
  exists b ofs, vargs = Vptr b ofs :: nil /\ t = E0 /\ v = Vptr b ofs /\ m' = m.

Theorem to_ctor_meets: forall o obj cobj,
  body_meets function_entry2 same_out (to_ctor_fn o obj cobj) ge.
Proof.
  intros o obj cobj vargs m t v m' k (b & ofs & -> & -> & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    eexists _, _. split; [apply PTree.gss | reflexivity]. }
  eapply return_star; [ev | reflexivity | exact CC].
  all: traceEq.
Qed.

(** lean.h's [lean_ctor_object]: [{ lean_object m_header; lean_object * m_objs[0]; }], with a
    [lean_object] of [lean_object_size] bytes. *)
Definition ctor_layout (obj cobj hdr objs: ident) : Prop :=
  exists co cco, (genv_cenv ge) ! obj = Some co /\ co_sizeof co = lean_object_size /\
  (genv_cenv ge) ! cobj = Some cco /\
  co_members cco = Member_plain hdr (Tstruct obj noattr) :: Member_plain objs (tarray (tobj obj) 0) :: nil.

Lemma objs_offset: forall (env: composite_env) obj hdr objs co,
  objs <> hdr -> env ! obj = Some co -> co_sizeof co = lean_object_size ->
  field_offset env objs (Member_plain hdr (Tstruct obj noattr) :: Member_plain objs (tarray (tobj obj) 0) :: nil)
  = OK (lean_ctor_object_m_objs_offset, Full).
Proof.
  intros env obj hdr objs co N CO SZ. unfold field_offset. simpl.
  destruct (ident_eq objs hdr); [congruence|]. destruct (ident_eq objs objs); [|congruence].
  unfold next_field, layout_field, bitalignof, bitsizeof.
  assert (A: align 0 (alignof env (Tstruct obj noattr) * 8) = 0).
  { pose proof (alignof_pos env (Tstruct obj noattr)). unfold align. rewrite Z.div_small by lia. lia. }
  rewrite A. simpl. rewrite CO, SZ. reflexivity.
Qed.

(** [lean_ctor_obj_cptr] after [SimplLocals]: [return lean_to_ctor(o)->m_objs]. *)
Definition obj_cptr_fn (o t1 obj cobj objs tc: ident) : function := {|
  fn_return := tptr (tobj obj); fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (Tstruct cobj noattr)) :: nil;
  fn_body := dbg ((o, tobj obj) :: nil)
    (Ssequence
      (Scall (Some t1) (Evar tc (Tfunction (tobj obj :: nil) (tptr (Tstruct cobj noattr)) cc_default))
        (Etempvar o (tobj obj) :: nil))
      (Sreturn (Some (Efield (Ederef (Etempvar t1 (tptr (Tstruct cobj noattr))) (Tstruct cobj noattr))
        objs (tarray (tobj obj) 0))))) |}.

(** The address of the fields of the object at the pointer argument, memory unchanged. *)
Definition objs_out : contract := fun vargs m t v m' =>
  exists b ofs, vargs = Vptr b ofs :: nil /\ t = E0 /\
  v = Vptr b (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset)) /\ m' = m.

Theorem obj_cptr_meets: forall o t1 obj cobj hdr objs tc b h,
  o <> t1 -> objs <> hdr -> ctor_layout obj cobj hdr objs ->
  Genv.find_symbol ge tc = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: nil) (tptr (Tstruct cobj noattr)) cc_default ->
  body_meets function_entry2 same_out h ge ->
  body_meets function_entry2 objs_out (obj_cptr_fn o t1 obj cobj objs tc) ge.
Proof.
  intros o t1 obj cobj hdr objs tc b h D N (co & cco & CO & SZ & CCO & MS) S F T BM
    vargs m t v m' k (bb & ofs & -> & -> & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    eexists _, _. split; [tmp | reflexivity]. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := same_out) (t := E0) (m' := m) (v := Vptr bb ofs);
      [exact S | exact F | symmetry; exact T | reflexivity | ev | exact BM | ].
    exists bb, ofs. repeat split; auto. }
  eapply star_left. { apply step_skip_seq. }
  eapply return_star; [ | | exact CC].
  { eapply eval_Elvalue.
    - eapply eval_Efield_struct.
      + eapply eval_Elvalue. { apply eval_Ederef. eapply eval_Etempvar. apply PTree.gss. }
        apply deref_loc_copy. reflexivity.
      + reflexivity.
      + exact CCO.
      + rewrite MS. eapply objs_offset; eauto.
    - apply deref_loc_reference. reflexivity. }
  { reflexivity. }
  all: traceEq.
Qed.

(** [lean_ctor_set] after [SimplLocals]: [lean_ctor_obj_cptr(o)[i] = v]. *)
Definition ctor_set_fn (o i v t1 obj cptr: ident) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (i, tuint) :: (v, tobj obj) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (tobj obj)) :: nil;
  fn_body := dbg ((o, tobj obj) :: (i, tuint) :: (v, tobj obj) :: nil)
    (Ssequence
      (Scall (Some t1) (Evar cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default))
        (Etempvar o (tobj obj) :: nil))
      (Sassign (Ederef (Ebinop Oadd (Etempvar t1 (tptr (tobj obj))) (Etempvar i tuint)
          (tptr (tobj obj))) (tobj obj))
        (Etempvar v (tobj obj)))) |}.

(** A value a [lean_object * ] can hold on a 64-bit target: a pointer or a boxed scalar. *)
Definition ptr_val (x: val) : Prop := match x with Vptr _ _ | Vlong _ => True | _ => False end.

(** The outcomes of [contract_ctor_set] at a [ptr_val] value; [ctor_set_direct] states the
    body against the field, with [ptr_val] as the premise [stored_repr]. *)
Definition ctor_set_out : contract := fun vargs m t v m' =>
  exists b ofs i x, vargs = Vptr b ofs :: Vint i :: x :: nil /\ ptr_val x /\
  Mem.storev Mptr m (Vptr b (Ptrofs.add ofs (LeanRuntimeContracts.field_offset i))) x = Some m' /\
  t = E0 /\ v = Vundef.

Theorem ctor_set_meets: forall o i v t1 obj cptr b h,
  o <> i -> o <> v -> i <> v -> o <> t1 -> i <> t1 -> v <> t1 ->
  Genv.find_symbol ge cptr = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default ->
  body_meets function_entry2 objs_out h ge ->
  body_meets function_entry2 ctor_set_out (ctor_set_fn o i v t1 obj cptr) ge.
Proof.
  intros o i v t1 obj cptr b h D1 D2 D3 D4 D5 D6 S F T BM
    vargs m t vr m' k (bb & ofs & n & x & -> & P & ST & -> & ->) CC.
  assert (C: forall ty', sem_cast x (tobj obj) (tptr ty') m = Some x)
    by (intros; destruct x; try contradiction; reflexivity).
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[H|[H|[]]]]; inv H;
    (eexists _, _; split; [tmp | try reflexivity]). apply C. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := objs_out) (t := E0) (m' := m)
      (v := Vptr bb (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset)));
      [exact S | exact F | symmetry; exact T | reflexivity | ev | exact BM | ].
    exists bb, ofs. repeat split; auto. }
  eapply star_left. { apply step_skip_seq. }
  eapply assign_return_star; [ | ev | apply C | reflexivity | | exact CC].
  { apply eval_Ederef. ev. }
  { match goal with |- Mem.storev _ _ (Vptr _ ?a) _ = _ =>
      replace a with (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))
        (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned n)))) by reflexivity end.
    rewrite elem_addr. exact ST. }
  all: traceEq.
Qed.

(** The setters [lean_ctor_set_<t>] of a scalar of C type [ty] after [SimplLocals]:
    [*(ty * )((uint8_t * )lean_ctor_obj_cptr(o) + off) = v]. *)
Definition set_scalar_fn (o off v t1 obj cptr: ident) (ty: type) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (off, tuint) :: (v, ty) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (tobj obj)) :: nil;
  fn_body := dbg ((o, tobj obj) :: (off, tuint) :: (v, ty) :: nil)
    (Ssequence
      (Scall (Some t1) (Evar cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default))
        (Etempvar o (tobj obj) :: nil))
      (Sassign (Ederef (Ecast (Ebinop Oadd (Ecast (Etempvar t1 (tptr (tobj obj))) (tptr tuchar))
          (Etempvar off tuint) (tptr tuchar)) (tptr ty)) ty)
        (Etempvar v ty))) |}.

(** A store of [x] by [chunk] at byte [off] of the scalar area, where [x] is a value of [ty]
    (the conversions to [ty] and to its promoted type accept it). *)
Definition set_scalar_out (ty: type) (chunk: memory_chunk) : contract := fun vargs m t v m' =>
  exists b ofs off x x', vargs = Vptr b ofs :: Vint off :: x :: nil /\
  sem_cast x ty ty m = Some x /\ sem_cast x ty (typeconv ty) m = Some x' /\
  Mem.storev chunk m (Vptr b (Ptrofs.add ofs
    (Ptrofs.repr (lean_ctor_object_m_objs_offset + Int.unsigned off)))) x = Some m' /\
  t = E0 /\ v = Vundef.

Theorem set_scalar_meets: forall o off v t1 obj cptr ty chunk b h,
  o <> off -> o <> v -> off <> v -> o <> t1 -> off <> t1 -> v <> t1 ->
  access_mode ty = By_value chunk ->
  Genv.find_symbol ge cptr = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default ->
  body_meets function_entry2 objs_out h ge ->
  body_meets function_entry2 (set_scalar_out ty chunk) (set_scalar_fn o off v t1 obj cptr ty) ge.
Proof.
  intros o off v t1 obj cptr ty chunk b h D1 D2 D3 D4 D5 D6 A S F T BM
    vargs m t vr m' k (bb & ofs & n & x & x' & -> & C & C' & ST & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id tv [H|[H|[H|[]]]]; inv H;
    (eexists _, _; split; [tmp | try reflexivity]). exact C'. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := objs_out) (t := E0) (m' := m)
      (v := Vptr bb (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset)));
      [exact S | exact F | symmetry; exact T | reflexivity | ev | exact BM | ].
    exists bb, ofs. repeat split; auto. }
  eapply star_left. { apply step_skip_seq. }
  eapply assign_return_star; [ | ev | exact C | exact A | | exact CC].
  { apply eval_Ederef. ev. }
  { match goal with |- Mem.storev _ _ (Vptr _ ?a) _ = _ =>
      replace a with (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))
        (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr (Int.unsigned n)))) by reflexivity end.
    rewrite elem_addr, Z.mul_1_l. exact ST. }
  all: traceEq.
Qed.

(** The instance [lean_ctor_set_uint32]: [ty = uint32_t], a 32-bit store of [n]. *)
Definition set_uint32_out : contract := fun vargs m t v m' =>
  exists b ofs off n, vargs = Vptr b ofs :: Vint off :: Vint n :: nil /\
  Mem.storev Mint32 m (Vptr b (Ptrofs.add ofs
    (Ptrofs.repr (lean_ctor_object_m_objs_offset + Int.unsigned off)))) (Vint n) = Some m' /\
  t = E0 /\ v = Vundef.

Corollary set_uint32_meets: forall o off v t1 obj cptr b h,
  o <> off -> o <> v -> off <> v -> o <> t1 -> off <> t1 -> v <> t1 ->
  Genv.find_symbol ge cptr = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default ->
  body_meets function_entry2 objs_out h ge ->
  body_meets function_entry2 set_uint32_out (set_scalar_fn o off v t1 obj cptr tuint) ge.
Proof.
  intros. eapply meets_weaken; [| eapply set_scalar_meets with (chunk := Mint32); eauto].
  intros ? ? ? ? ? (b' & ofs & off' & n & -> & ST & -> & ->).
  exists b', ofs, off', (Vint n), (Vint n). repeat split; auto.
Qed.

(** [lean_unbox] after [SimplLocals]: [return (size_t)o >> 1]. *)
Definition unbox_fn (o obj: ident) : function := {|
  fn_return := tulong; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := dbg ((o, tobj obj) :: nil)
    (Sreturn (Some (Ebinop Oshr (Ecast (Etempvar o (tobj obj)) tulong)
      (Econst_int (Int.repr 1) tint) tulong))) |}.

(** A boxed scalar [n] gives [n >> 1], memory unchanged. *)
Definition unbox_out : contract := fun vargs m t v m' =>
  exists n, vargs = Vlong n :: nil /\ t = E0 /\ v = Vlong (Int64.shru n Int64.one) /\ m' = m.

Theorem unbox_meets: forall o obj, body_meets function_entry2 unbox_out (unbox_fn o obj) ge.
Proof.
  intros o obj vargs m t v m' k (n & -> & -> & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    eexists _, _. split; [apply PTree.gss | reflexivity]. }
  eapply return_star; [ev | reflexivity | exact CC].
  all: traceEq.
Qed.

(** [lean_unbox_uint32] after [SimplLocals]: [lean_ctor_get_uint32(o, 0)] on 32-bit targets
    and [lean_unbox(o)] on 64-bit ones. *)
Definition unbox_uint32_fn (o t1 t2 obj unbox get32: ident) : function := {|
  fn_return := tuint; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: nil; fn_vars := nil;
  fn_temps := (t2, tulong) :: (t1, tuint) :: nil;
  fn_body := dbg ((o, tobj obj) :: nil)
    (Sifthenelse (Ebinop Oeq (Esizeof (tptr tvoid) tulong) (Econst_int (Int.repr 4) tint) tint)
      (Ssequence
        (Scall (Some t1) (Evar get32 (Tfunction (tobj obj :: tuint :: nil) tuint cc_default))
          (Etempvar o (tobj obj) :: Econst_int (Int.repr 0) tint :: nil))
        (Sreturn (Some (Etempvar t1 tuint))))
      (Ssequence
        (Scall (Some t2) (Evar unbox (Tfunction (tobj obj :: nil) tulong cc_default))
          (Etempvar o (tobj obj) :: nil))
        (Sreturn (Some (Etempvar t2 tulong))))) |}.

(** A boxed scalar [n] gives the low 32 bits of [n >> 1], memory unchanged. *)
Definition unbox_uint32_out : contract := fun vargs m t v m' =>
  exists n, vargs = Vlong n :: nil /\ t = E0 /\
  v = Vint (Int.repr (Int64.unsigned (Int64.shru n Int64.one))) /\ m' = m.

Theorem unbox_uint32_meets: forall o t1 t2 obj unbox get32 b h,
  o <> t1 -> o <> t2 ->
  Genv.find_symbol ge unbox = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: nil) tulong cc_default ->
  body_meets function_entry2 unbox_out h ge ->
  body_meets function_entry2 unbox_uint32_out (unbox_uint32_fn o t1 t2 obj unbox get32) ge.
Proof.
  intros o t1 t2 obj unbox get32 b h D1 D2 S F T BM vargs m t v m' k (n & -> & -> & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    eexists _, _. split; [tmp | reflexivity]. }
  eapply star_left. { eapply step_ifthenelse with (b := false); [ev | reflexivity]. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := unbox_out) (t := E0) (m' := m) (v := Vlong (Int64.shru n Int64.one));
      [exact S | exact F | symmetry; exact T | reflexivity | ev | exact BM | ].
    exists n. repeat split; auto. }
  eapply star_left. { apply step_skip_seq. }
  eapply return_star; [ev | reflexivity | exact CC].
  all: traceEq.
Qed.

(** [lean_ctor_get] after [SimplLocals]: [return lean_ctor_obj_cptr(o)[i]]. *)
Definition ctor_get_fn (o i t1 obj cptr: ident) : function := {|
  fn_return := tobj obj; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (i, tuint) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (tobj obj)) :: nil;
  fn_body := dbg ((o, tobj obj) :: (i, tuint) :: nil)
    (Ssequence
      (Scall (Some t1) (Evar cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default))
        (Etempvar o (tobj obj) :: nil))
      (Sreturn (Some (Ederef (Ebinop Oadd (Etempvar t1 (tptr (tobj obj))) (Etempvar i tuint)
        (tptr (tobj obj))) (tobj obj))))) |}.

(** Field [i]: the [ptr_val] that [Mptr] loads at [o + 8 + 8 i], memory unchanged. *)
Definition ctor_get_out : contract := fun vargs m t v m' =>
  exists b ofs i, vargs = Vptr b ofs :: Vint i :: nil /\
  Mem.loadv Mptr m (Vptr b (Ptrofs.add ofs (LeanRuntimeContracts.field_offset i))) = Some v /\
  ptr_val v /\ t = E0 /\ m' = m.

Theorem ctor_get_meets: forall o i t1 obj cptr b h,
  o <> i -> o <> t1 -> i <> t1 ->
  Genv.find_symbol ge cptr = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default ->
  body_meets function_entry2 objs_out h ge ->
  body_meets function_entry2 ctor_get_out (ctor_get_fn o i t1 obj cptr) ge.
Proof.
  intros o i t1 obj cptr b h D1 D2 D3 S F T BM
    vargs m t v m' k (bb & ofs & n & -> & L & P & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[H|[]]]; inv H;
    (eexists _, _; split; [tmp | reflexivity]). }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := objs_out) (t := E0) (m' := m)
      (v := Vptr bb (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset)));
      [exact S | exact F | symmetry; exact T | reflexivity | ev | exact BM | ].
    exists bb, ofs. repeat split; auto. }
  eapply star_left. { apply step_skip_seq. }
  eapply return_star; [ | | exact CC].
  { eapply eval_Elvalue. { apply eval_Ederef. ev. }
    eapply deref_loc_value; [reflexivity |].
    match goal with |- Mem.loadv _ _ (Vptr _ ?a) = _ =>
      replace a with (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))
        (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned n)))) by reflexivity end.
    rewrite elem_addr. exact L. }
  { destruct v; try contradiction; reflexivity. }
  all: traceEq.
Qed.

(** The getters [lean_ctor_get_<t>] of a scalar of C type [ty] after [SimplLocals]:
    [return *(ty * )((uint8_t * )lean_ctor_obj_cptr(o) + off)]. *)
Definition get_scalar_fn (o off t1 obj cptr: ident) (ty: type) : function := {|
  fn_return := ty; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (off, tuint) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (tobj obj)) :: nil;
  fn_body := dbg ((o, tobj obj) :: (off, tuint) :: nil)
    (Ssequence
      (Scall (Some t1) (Evar cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default))
        (Etempvar o (tobj obj) :: nil))
      (Sreturn (Some (Ederef (Ecast (Ebinop Oadd (Ecast (Etempvar t1 (tptr (tobj obj))) (tptr tuchar))
        (Etempvar off tuint) (tptr tuchar)) (tptr ty)) ty)))) |}.

(** The value [chunk] loads at byte [off] of the scalar area, converted to [ty], memory
    unchanged. *)
Definition get_scalar_out (ty: type) (chunk: memory_chunk) : contract := fun vargs m t v m' =>
  exists b ofs off x, vargs = Vptr b ofs :: Vint off :: nil /\
  Mem.loadv chunk m (Vptr b (Ptrofs.add ofs
    (Ptrofs.repr (lean_ctor_object_m_objs_offset + Int.unsigned off)))) = Some x /\
  sem_cast x ty ty m = Some v /\ t = E0 /\ m' = m.

Theorem get_scalar_meets: forall o off t1 obj cptr ty chunk b h,
  o <> off -> o <> t1 -> off <> t1 -> access_mode ty = By_value chunk ->
  Genv.find_symbol ge cptr = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default ->
  body_meets function_entry2 objs_out h ge ->
  body_meets function_entry2 (get_scalar_out ty chunk) (get_scalar_fn o off t1 obj cptr ty) ge.
Proof.
  intros o off t1 obj cptr ty chunk b h D1 D2 D3 A S F T BM
    vargs m t v m' k (bb & ofs & n & x & -> & L & C & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id tv [H|[H|[]]]; inv H;
    (eexists _, _; split; [tmp | reflexivity]). }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := objs_out) (t := E0) (m' := m)
      (v := Vptr bb (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset)));
      [exact S | exact F | symmetry; exact T | reflexivity | ev | exact BM | ].
    exists bb, ofs. repeat split; auto. }
  eapply star_left. { apply step_skip_seq. }
  eapply return_star; [ | exact C | exact CC].
  { eapply eval_Elvalue. { apply eval_Ederef. ev. }
    eapply deref_loc_value; [exact A |].
    match goal with |- Mem.loadv _ _ (Vptr _ ?a) = _ =>
      replace a with (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))
        (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.repr (Int.unsigned n)))) by reflexivity end.
    rewrite elem_addr, Z.mul_1_l. exact L. }
  all: traceEq.
Qed.

(** The instance [lean_ctor_get_uint32]: [ty = uint32_t], a 32-bit load of an integer. *)
Definition get_uint32_out : contract := fun vargs m t v m' =>
  exists b ofs off n, vargs = Vptr b ofs :: Vint off :: nil /\
  Mem.loadv Mint32 m (Vptr b (Ptrofs.add ofs
    (Ptrofs.repr (lean_ctor_object_m_objs_offset + Int.unsigned off)))) = Some (Vint n) /\
  v = Vint n /\ t = E0 /\ m' = m.

Corollary get_uint32_meets: forall o off t1 obj cptr b h,
  o <> off -> o <> t1 -> off <> t1 ->
  Genv.find_symbol ge cptr = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default ->
  body_meets function_entry2 objs_out h ge ->
  body_meets function_entry2 get_uint32_out (get_scalar_fn o off t1 obj cptr tuint) ge.
Proof.
  intros. eapply meets_weaken; [| eapply get_scalar_meets with (chunk := Mint32); eauto].
  intros ? ? ? ? ? (b' & ofs & off' & n & -> & L & -> & -> & ->).
  exists b', ofs, off', (Vint n). repeat split; auto.
Qed.

(** [lean_io_result_get_value] after [SimplLocals]: [return lean_ctor_get(r, 0)]. *)
Definition get_value_fn (r t1 obj get: ident) : function := {|
  fn_return := tobj obj; fn_callconv := cc_default;
  fn_params := (r, tobj obj) :: nil; fn_vars := nil;
  fn_temps := (t1, tobj obj) :: nil;
  fn_body := dbg ((r, tobj obj) :: nil)
    (Ssequence
      (Scall (Some t1) (Evar get (Tfunction (tobj obj :: tuint :: nil) (tobj obj) cc_default))
        (Etempvar r (tobj obj) :: Econst_int (Int.repr 0) tint :: nil))
      (Sreturn (Some (Etempvar t1 (tobj obj))))) |}.

(** Field 0 of the result object, memory unchanged. *)
Definition get_value_out : contract := fun vargs m t v m' =>
  exists b ofs, vargs = Vptr b ofs :: nil /\
  Mem.loadv Mptr m (Vptr b (Ptrofs.add ofs (LeanRuntimeContracts.field_offset Int.zero))) = Some v /\
  ptr_val v /\ t = E0 /\ m' = m.

Theorem get_value_meets: forall r t1 obj get b h,
  r <> t1 ->
  Genv.find_symbol ge get = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: tuint :: nil) (tobj obj) cc_default ->
  body_meets function_entry2 ctor_get_out h ge ->
  body_meets function_entry2 get_value_out (get_value_fn r t1 obj get) ge.
Proof.
  intros r t1 obj get b h D S F T BM vargs m t v m' k (bb & ofs & -> & L & P & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    eexists _, _. split; [tmp | reflexivity]. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := ctor_get_out) (t := E0) (m' := m) (v := v);
      [exact S | exact F | symmetry; exact T | reflexivity | ev | exact BM | ].
    exists bb, ofs, Int.zero. repeat split; auto. }
  eapply star_left. { apply step_skip_seq. }
  eapply return_star; [ev | | exact CC].
  { destruct v; try contradiction; reflexivity. }
  all: traceEq.
Qed.

(** The offset of [m_rc], the first member of [lean_object]. *)
Lemma rc_offset: forall env rc cs other tag,
  field_offset env rc (obj_members rc cs other tag) = OK (0, Full).
Proof.
  intros. unfold field_offset, obj_members. simpl.
  destruct (ident_eq rc rc); [reflexivity | congruence].
Qed.

(** The lvalue [o->m_rc] of an object at [Vptr b ofs]: the word at [ofs]. *)
Lemma rc_lvalue: forall le m o obj rc cs other tag b ofs,
  obj_layout obj rc cs other tag -> le ! o = Some (Vptr b ofs) ->
  eval_lvalue ge empty_env le m
    (Efield (Ederef (Etempvar o (tobj obj)) (Tstruct obj noattr)) rc tint) b ofs Full.
Proof.
  intros le m o obj rc cs other tag b ofs (co & CO & MS) LE.
  rewrite <- (Ptrofs.add_zero ofs). change Ptrofs.zero with (Ptrofs.repr 0).
  eapply eval_Efield_struct.
  - eapply eval_Elvalue. { apply eval_Ederef. eapply eval_Etempvar. exact LE. }
    apply deref_loc_copy. reflexivity.
  - reflexivity.
  - exact CO.
  - rewrite MS. apply rc_offset.
Qed.

(** [lean_internal_get_rc] after [SimplLocals]: [return o->m_rc]. *)
Definition get_rc_fn (o obj rc: ident) : function := {|
  fn_return := tint; fn_callconv := cc_default; fn_params := (o, tobj obj) :: nil;
  fn_vars := nil; fn_temps := nil;
  fn_body := dbg ((o, tobj obj) :: nil)
    (Sreturn (Some (Efield (Ederef (Etempvar o (tobj obj)) (Tstruct obj noattr)) rc tint))) |}.

(** The reference count: the 32-bit word at the object's address, memory unchanged. *)
Definition get_rc_out : contract := fun vargs m t v m' =>
  exists b ofs n, vargs = Vptr b ofs :: nil /\ Mem.loadv Mint32 m (Vptr b ofs) = Some (Vint n) /\
  t = E0 /\ v = Vint n /\ m' = m.

Theorem get_rc_meets: forall o obj rc cs other tag,
  obj_layout obj rc cs other tag -> body_meets function_entry2 get_rc_out (get_rc_fn o obj rc) ge.
Proof.
  intros o obj rc cs other tag LY vargs m t v m' k (b & ofs & n & -> & L & -> & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    eexists _, _. split; [apply PTree.gss | reflexivity]. }
  eapply return_star; [ | | exact CC].
  { eapply eval_Elvalue. { eapply rc_lvalue; [exact LY | tmp]. }
    eapply deref_loc_value; [reflexivity | exact L]. }
  { reflexivity. }
  all: traceEq.
Qed.

(** [lean_internal_set_rc] after [SimplLocals]: [o->m_rc = n]. *)
Definition set_rc_fn (o n obj rc: ident) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (n, tint) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := dbg ((o, tobj obj) :: (n, tint) :: nil)
    (Sassign (Efield (Ederef (Etempvar o (tobj obj)) (Tstruct obj noattr)) rc tint)
      (Etempvar n tint)) |}.

(** The 32-bit store of [n] at the object's address. *)
Definition set_rc_out : contract := fun vargs m t v m' =>
  exists b ofs n, vargs = Vptr b ofs :: Vint n :: nil /\
  Mem.storev Mint32 m (Vptr b ofs) (Vint n) = Some m' /\ t = E0 /\ v = Vundef.

Theorem set_rc_meets: forall o n obj rc cs other tag, o <> n ->
  obj_layout obj rc cs other tag -> body_meets function_entry2 set_rc_out (set_rc_fn o n obj rc) ge.
Proof.
  intros o n obj rc cs other tag D LY vargs m t v m' k (b & ofs & x & -> & ST & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[H|[]]]; inv H;
    (eexists _, _; split; [tmp | reflexivity]). }
  eapply assign_return_star;
    [eapply rc_lvalue; [exact LY | tmp] | ev | reflexivity | reflexivity | exact ST | exact CC].
  all: traceEq.
Qed.

(** [lean_internal_sub_rc] after [SimplLocals]: [o->m_rc = o->m_rc - s]. *)
Definition sub_rc_fn (o s obj rc: ident) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (s, tint) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := dbg ((o, tobj obj) :: (s, tint) :: nil)
    (Sassign (Efield (Ederef (Etempvar o (tobj obj)) (Tstruct obj noattr)) rc tint)
      (Ebinop Osub (Efield (Ederef (Etempvar o (tobj obj)) (Tstruct obj noattr)) rc tint)
        (Etempvar s tint) tint)) |}.

(** The word [n] at the object's address becomes [n - s]. *)
Definition sub_rc_out : contract := fun vargs m t v m' =>
  exists b ofs n s, vargs = Vptr b ofs :: Vint s :: nil /\
  Mem.loadv Mint32 m (Vptr b ofs) = Some (Vint n) /\
  Mem.storev Mint32 m (Vptr b ofs) (Vint (Int.sub n s)) = Some m' /\ t = E0 /\ v = Vundef.

Theorem sub_rc_meets: forall o s obj rc cs other tag, o <> s ->
  obj_layout obj rc cs other tag -> body_meets function_entry2 sub_rc_out (sub_rc_fn o s obj rc) ge.
Proof.
  intros o s obj rc cs other tag D LY vargs m t v m' k (b & ofs & n & x & -> & L & ST & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[H|[]]]; inv H;
    (eexists _, _; split; [tmp | reflexivity]). }
  eapply assign_return_star; [eapply rc_lvalue; [exact LY | tmp] |
    eapply eval_Ebinop; [eapply eval_Elvalue; [eapply rc_lvalue; [exact LY | tmp] |
      eapply deref_loc_value; [reflexivity | exact L]] | ev | reflexivity] |
    reflexivity | reflexivity | exact ST | exact CC].
  all: traceEq.
Qed.

(** [lean_align] after [SimplLocals]: [return v / a * a + a * (v % a != 0)]. *)
Definition align_fn (v a: ident) : function := {|
  fn_return := tulong; fn_callconv := cc_default;
  fn_params := (v, tulong) :: (a, tulong) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := dbg ((v, tulong) :: (a, tulong) :: nil)
    (Sreturn (Some (Ebinop Oadd
      (Ebinop Omul (Ebinop Odiv (Etempvar v tulong) (Etempvar a tulong) tulong)
        (Etempvar a tulong) tulong)
      (Ebinop Omul (Etempvar a tulong)
        (Ebinop One (Ebinop Omod (Etempvar v tulong) (Etempvar a tulong) tulong)
          (Econst_int (Int.repr 0) tint) tint) tulong) tulong))) |}.

(** For [y <> 0]: [x / y * y], plus [y] when [y] does not divide [x] (unsigned, modulo
    [2^64]), memory unchanged. *)
Definition align_out : contract := fun vargs m t r m' =>
  exists x y, vargs = Vlong x :: Vlong y :: nil /\ y <> Int64.zero /\ t = E0 /\
  r = Vlong (Int64.add (Int64.mul (Int64.divu x y) y)
    (if Int64.eq (Int64.modu x y) Int64.zero then Int64.zero else y)) /\ m' = m.

Theorem align_meets: forall v a, v <> a -> body_meets function_entry2 align_out (align_fn v a) ge.
Proof.
  intros v a D vargs m t r m' k (x & y & -> & NZ & -> & -> & ->) CC.
  apply Int64.eq_false in NZ.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[H|[]]]; inv H;
    (eexists _, _; split; [tmp | reflexivity]). }
  destruct (Int64.eq (Int64.modu x y) Int64.zero) eqn:E;
  (eapply return_star; [ | | exact CC];
   [ eapply eval_Ebinop;
     [ eapply eval_Ebinop; [eapply eval_Ebinop; [ev | ev | (simpl; unfold sem_div, sem_mod, sem_binarith, sem_cast; simpl; change Archi.ptr64 with true; simpl; rewrite NZ; reflexivity)] | ev | reflexivity]
     | eapply eval_Ebinop; [ev | eapply eval_Ebinop; [eapply eval_Ebinop; [ev | ev | (simpl; unfold sem_div, sem_mod, sem_binarith, sem_cast; simpl; change Archi.ptr64 with true; simpl; rewrite NZ; reflexivity)] | ev | reflexivity]
       | change (cast_int_long Signed (Int.repr 0)) with Int64.zero; unfold Int64.cmpu;
         rewrite E; reflexivity]
     | reflexivity ]
   | unfold sem_cast; simpl; change Archi.ptr64 with true; simpl; do 3 f_equal;
     first [apply Int64.mul_zero | apply Int64.mul_one] ]).
  all: traceEq.
Qed.

(** [lean_usize_add_checked] after [SimplLocals]:
    [if (a > SIZE_MAX - b) lean_internal_panic_overflow(); return a + b]. *)
Definition add_checked_fn (a b panic: ident) : function := {|
  fn_return := tulong; fn_callconv := cc_default;
  fn_params := (a, tulong) :: (b, tulong) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := dbg ((a, tulong) :: (b, tulong) :: nil)
    (Ssequence
      (Sifthenelse (Ebinop Ogt (Etempvar a tulong)
          (Ebinop Osub (Econst_long (Int64.repr (-1)) tulong) (Etempvar b tulong) tulong) tint)
        (Scall None (Evar panic (Tfunction nil tvoid cc_default)) nil)
        Sskip)
      (Sreturn (Some (Ebinop Oadd (Etempvar a tulong) (Etempvar b tulong) tulong)))) |}.

(** The sum, for arguments whose sum is at most [SIZE_MAX] (the overflow branch calls an
    external), memory unchanged. *)
Definition add_checked_out : contract := fun vargs m t v m' =>
  exists x y, vargs = Vlong x :: Vlong y :: nil /\
  Int64.unsigned x + Int64.unsigned y <= Int64.max_unsigned /\
  t = E0 /\ v = Vlong (Int64.add x y) /\ m' = m.

Theorem add_checked_meets: forall a b panic, a <> b ->
  body_meets function_entry2 add_checked_out (add_checked_fn a b panic) ge.
Proof.
  intros a b panic D vargs m t v m' k (x & y & -> & LE & -> & -> & ->) CC.
  assert (NO: Int64.ltu (Int64.sub (Int64.repr (-1)) y) x = false).
  { unfold Int64.ltu, Int64.sub. change (Int64.unsigned (Int64.repr (-1))) with Int64.max_unsigned.
    pose proof (Int64.unsigned_range y). pose proof (Int64.unsigned_range x).
    unfold Int64.max_unsigned in *.
    rewrite Int64.unsigned_repr by (unfold Int64.max_unsigned; lia).
    destruct (zlt _ _); [lia | reflexivity]. }
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[H|[]]]; inv H;
    (eexists _, _; split; [tmp | reflexivity]). }
  eapply star_left. { apply step_seq. }
  eapply star_left.
  { eapply step_ifthenelse with (v1 := Vint Int.zero) (b := false); [| reflexivity].
    eapply eval_Ebinop; [ev | eapply eval_Ebinop; [apply eval_Econst_long | ev | reflexivity] |].
    simpl. unfold sem_cmp, sem_binarith, sem_cast. simpl. change Archi.ptr64 with true. simpl.
    unfold Int64.cmpu. rewrite NO. reflexivity. }
  eapply star_left. { apply step_skip_seq. }
  eapply return_star; [ev | reflexivity | exact CC].
  all: traceEq.
Qed.

(** [lean_usize_mul_checked] after [SimplLocals]:
    [if (a != 0 && b > SIZE_MAX / a) lean_internal_panic_overflow(); return a * b]. *)
Definition mul_checked_fn (a b t1 panic: ident) : function := {|
  fn_return := tulong; fn_callconv := cc_default;
  fn_params := (a, tulong) :: (b, tulong) :: nil; fn_vars := nil;
  fn_temps := (t1, tint) :: nil;
  fn_body := dbg ((a, tulong) :: (b, tulong) :: nil)
    (Ssequence
      (Ssequence
        (Sifthenelse (Ebinop One (Etempvar a tulong) (Econst_int (Int.repr 0) tint) tint)
          (Sset t1 (Ecast (Ebinop Ogt (Etempvar b tulong)
            (Ebinop Odiv (Econst_long (Int64.repr (-1)) tulong) (Etempvar a tulong) tulong)
            tint) tbool))
          (Sset t1 (Econst_int (Int.repr 0) tint)))
        (Sifthenelse (Etempvar t1 tint)
          (Scall None (Evar panic (Tfunction nil tvoid cc_default)) nil)
          Sskip))
      (Sreturn (Some (Ebinop Omul (Etempvar a tulong) (Etempvar b tulong) tulong)))) |}.

(** The product, for arguments whose product is at most [SIZE_MAX] (the overflow branch
    calls an external), memory unchanged. *)
Definition mul_checked_out : contract := fun vargs m t v m' =>
  exists x y, vargs = Vlong x :: Vlong y :: nil /\
  Int64.unsigned x * Int64.unsigned y <= Int64.max_unsigned /\
  t = E0 /\ v = Vlong (Int64.mul x y) /\ m' = m.

Theorem mul_checked_meets: forall a b t1 panic, a <> b -> a <> t1 -> b <> t1 ->
  body_meets function_entry2 mul_checked_out (mul_checked_fn a b t1 panic) ge.
Proof.
  intros a b t1 panic D1 D2 D3 vargs m t v m' k (x & y & -> & LE & -> & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[H|[]]]; inv H;
    (eexists _, _; split; [tmp | reflexivity]). }
  eapply star_left. { apply step_seq. }
  eapply star_left. { apply step_seq. }
  destruct (Int64.eq x Int64.zero) eqn:Z0.
  { eapply star_left.
    { eapply step_ifthenelse with (v1 := Vint Int.zero) (b := false); [| reflexivity].
      eapply eval_Ebinop; [ev | ev |].
      simpl. unfold sem_cmp, sem_binarith, sem_cast. simpl. change Archi.ptr64 with true. simpl.
      change (Int64.repr (Int.signed (Int.repr 0))) with Int64.zero.
      rewrite Z0. reflexivity. }
    eapply star_left. { apply step_set. ev. }
    eapply star_left. { apply step_skip_seq. }
    eapply star_left. { eapply step_ifthenelse with (b := false); [ev | reflexivity]. }
    eapply star_left. { apply step_skip_seq. }
    eapply return_star; [ev | reflexivity | exact CC].
    all: traceEq. }
  { assert (NO: Int64.ltu (Int64.divu (Int64.repr (-1)) x) y = false).
    { assert (XP: Int64.unsigned x <> 0).
      { intro E. pose proof (Int64.eq_spec x Int64.zero) as S. rewrite Z0 in S. apply S.
        rewrite <- (Int64.repr_unsigned x), E. reflexivity. }
      pose proof (Int64.unsigned_range x). pose proof (Int64.unsigned_range y).
      unfold Int64.ltu, Int64.divu. change (Int64.unsigned (Int64.repr (-1))) with Int64.max_unsigned.
      assert (Q: Int64.unsigned y <= Int64.max_unsigned / Int64.unsigned x).
      { apply Z.div_le_lower_bound; lia. }
      assert (R: 0 <= Int64.max_unsigned / Int64.unsigned x <= Int64.max_unsigned).
      { split; [apply Z.div_pos | apply Z.div_le_upper_bound]; unfold Int64.max_unsigned in *; nia. }
      rewrite Int64.unsigned_repr by lia.
      destruct (zlt _ _); [lia | reflexivity]. }
    eapply star_left.
    { eapply step_ifthenelse with (v1 := Vint Int.one) (b := true); [| reflexivity].
      eapply eval_Ebinop; [ev | ev |].
      simpl. unfold sem_cmp, sem_binarith, sem_cast. simpl. change Archi.ptr64 with true. simpl.
      change (Int64.repr (Int.signed (Int.repr 0))) with Int64.zero.
      rewrite Z0. reflexivity. }
    eapply star_left.
    { apply step_set. eapply eval_Ecast;
        [eapply eval_Ebinop; [ev | eapply eval_Ebinop; [apply eval_Econst_long | ev |] |] |].
      - simpl. unfold sem_div, sem_binarith, sem_cast. simpl. change Archi.ptr64 with true. simpl.
        rewrite Z0. reflexivity.
      - simpl. unfold sem_cmp, sem_binarith, sem_cast. simpl. change Archi.ptr64 with true. simpl.
        unfold Int64.cmpu. rewrite NO. reflexivity.
      - reflexivity. }
    eapply star_left. { apply step_skip_seq. }
    eapply star_left. { eapply step_ifthenelse with (b := false); [ev | reflexivity]. }
    eapply star_left. { apply step_skip_seq. }
    eapply return_star; [ev | reflexivity | exact CC].
    all: traceEq. }
  all: traceEq.
Qed.

(** The offset of [m_other] in [lean_object]. *)
Lemma other_offset: forall env rc cs other tag,
  other <> rc -> other <> cs ->
  field_offset env other (obj_members rc cs other tag) =
  OK (lean_header_word_offset, Bits I32 Unsigned lean_object_m_other_bit 8).
Proof.
  intros env rc cs other tag A B. unfold field_offset, obj_members. simpl.
  destruct (ident_eq other rc); [congruence|]. destruct (ident_eq other cs); [congruence|].
  destruct (ident_eq other other); [|congruence]. reflexivity.
Qed.

(** A store into an [int] bitfield of a 32-bit carrier: the carrier word [c] becomes [c]
    with bits [pos] to [pos + width - 1] replaced by [n]. *)
Lemma assign_bits_star: forall f a rhs b ofs sg pos width x n c k le m m',
  eval_lvalue ge empty_env le m a b ofs (Bits I32 sg pos width) ->
  eval_expr ge empty_env le m rhs x -> sem_cast x (typeof rhs) (typeof a) m = Some (Vint n) ->
  typeof a = tint -> 0 <= pos -> 0 < width < 32 -> pos + width <= 32 ->
  Mem.loadv Mint32 m (Vptr b ofs) = Some (Vint c) ->
  Mem.storev Mint32 m (Vptr b ofs) (Vint (Int.bitfield_insert pos width c n)) = Some m' ->
  star (stepf function_entry2) ge (State f (Sassign a rhs) k empty_env le m) E0
    (State f Sskip k empty_env le m').
Proof.
  intros until m'. intros LV E C T P W PW L ST.
  apply star_one. eapply step_assign; [exact LV | exact E | exact C |].
  apply assign_loc_bitfield with (v' := Vint (bitfield_normalize I32 sg width n)). rewrite T.
  eapply store_bitfield_intro.
  - exact P.
  - simpl; lia.
  - simpl; lia.
  - simpl. destruct (zlt width 32); [reflexivity | lia].
  - exact L.
  - unfold first_bit. change Archi.big_endian with false. exact ST.
Qed.

(** [lean_set_st_header] after [SimplLocals]:
    [lean_internal_set_rc(o, 1); o->m_tag = tag; o->m_other = other]. *)
Definition st_header_fn (o tg ot obj othf tagf setrc: ident) : function := {|
  fn_return := tvoid; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (tg, tuint) :: (ot, tuint) :: nil; fn_vars := nil;
  fn_temps := nil;
  fn_body := dbg ((o, tobj obj) :: (tg, tuint) :: (ot, tuint) :: nil)
    (Ssequence
      (Scall None (Evar setrc (Tfunction (tobj obj :: tint :: nil) tvoid cc_default))
        (Etempvar o (tobj obj) :: Econst_int (Int.repr 1) tint :: nil))
      (Ssequence
        (Sassign (Efield (Ederef (Etempvar o (tobj obj)) (Tstruct obj noattr)) tagf tint)
          (Etempvar tg tuint))
        (Sassign (Efield (Ederef (Etempvar o (tobj obj)) (Tstruct obj noattr)) othf tint)
          (Etempvar ot tuint)))) |}.

(** The three stores: [m_rc] becomes 1, then the header word [c1] at offset 4 gets [tag] in
    bits 24 to 31, then the word [c2] gets [other] in bits 16 to 23. *)
Definition st_header_out : contract := fun vargs m t v m' =>
  exists b ofs tg ot m1 c1 m2 c2, vargs = Vptr b ofs :: Vint tg :: Vint ot :: nil /\
  Mem.storev Mint32 m (Vptr b ofs) (Vint Int.one) = Some m1 /\
  Mem.loadv Mint32 m1 (Vptr b (Ptrofs.add ofs (Ptrofs.repr lean_header_word_offset))) = Some (Vint c1) /\
  Mem.storev Mint32 m1 (Vptr b (Ptrofs.add ofs (Ptrofs.repr lean_header_word_offset)))
    (Vint (Int.bitfield_insert lean_object_m_tag_bit 8 c1 tg)) = Some m2 /\
  Mem.loadv Mint32 m2 (Vptr b (Ptrofs.add ofs (Ptrofs.repr lean_header_word_offset))) = Some (Vint c2) /\
  Mem.storev Mint32 m2 (Vptr b (Ptrofs.add ofs (Ptrofs.repr lean_header_word_offset)))
    (Vint (Int.bitfield_insert lean_object_m_other_bit 8 c2 ot)) = Some m' /\
  t = E0 /\ v = Vundef.

Theorem st_header_meets: forall o tg ot obj rc cs othf tagf setrc bs h,
  o <> tg -> o <> ot -> tg <> ot -> tagf <> rc -> tagf <> cs -> tagf <> othf ->
  othf <> rc -> othf <> cs -> obj_layout obj rc cs othf tagf ->
  Genv.find_symbol ge setrc = Some bs -> Genv.find_funct_ptr ge bs = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: tint :: nil) tvoid cc_default ->
  body_meets function_entry2 set_rc_out h ge ->
  body_meets function_entry2 st_header_out (st_header_fn o tg ot obj othf tagf setrc) ge.
Proof.
  intros o tg ot obj rc cs othf tagf setrc bs h D1 D2 D3 T1 T2 T3 O1 O2 (co & CO & MS) S F T BM
    vargs m t v m' k (b & ofs & x & y & m1 & c1 & m2 & c2 & -> & ST1 & L1 & ST2 & L2 & ST3 & -> & ->) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[H|[H|[]]]]; inv H;
    (eexists _, _; split; [tmp | reflexivity]). }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := set_rc_out) (t := E0) (m' := m1) (v := Vundef);
      [exact S | exact F | symmetry; exact T | reflexivity | ev | exact BM | ].
    exists b, ofs, Int.one. repeat split; auto. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply assign_bits_star with (pos := lean_object_m_tag_bit) (width := 8);
      [ | ev | reflexivity | reflexivity | unfold lean_object_m_tag_bit; lia | lia
      | unfold lean_object_m_tag_bit; lia | exact L1 | exact ST2].
    eapply eval_Efield_struct; [ | reflexivity | exact CO | rewrite MS; apply tag_offset; auto].
    eapply eval_Elvalue. { apply eval_Ederef. ev. } apply deref_loc_copy. reflexivity. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_trans.
  { eapply assign_bits_star with (pos := lean_object_m_other_bit) (width := 8);
      [ | ev | reflexivity | reflexivity | unfold lean_object_m_other_bit; lia | lia
      | unfold lean_object_m_other_bit; lia | exact L2 | exact ST3].
    eapply eval_Efield_struct; [ | reflexivity | exact CO | rewrite MS; apply other_offset; auto].
    eapply eval_Elvalue. { apply eval_Ederef. ev. } apply deref_loc_copy. reflexivity. }
  apply star_one. apply step_skip_call; [exact CC | reflexivity].
  all: traceEq.
Qed.

(** A call of the external function [ef] at [g], at an outcome of [ef]'s semantics. *)
Lemma ext_call_star: forall f optid g tyf targs tres cc args le m b ef vargs t v m' k,
  Genv.find_symbol ge g = Some b -> Genv.find_funct_ptr ge b = Some (External ef targs tres cc) ->
  tyf = Tfunction targs tres cc ->
  eval_exprlist ge empty_env le m args targs vargs -> external_call ef ge vargs m t v m' ->
  star (stepf function_entry2) ge (State f (Scall optid (Evar g tyf) args) k empty_env le m) t
    (State f Sskip k empty_env (set_opttemp optid v le) m').
Proof.
  intros until k. intros S F T A X.
  eapply star_left.
  { eapply step_call.
    - subst tyf. reflexivity.
    - eapply eval_Elvalue. { apply eval_Evar_global; [apply PTree.gempty | exact S]. }
      apply deref_loc_reference. subst tyf. reflexivity.
    - exact A.
    - simpl. rewrite F. reflexivity.
    - simpl. subst tyf. reflexivity. }
  eapply star_left. { apply step_external_function. exact X. }
  apply star_one. apply step_returnstate.
  all: traceEq.
Qed.

(** [lean_dec_ref] after [SimplLocals]: [if (get_rc(o) > 1) sub_rc(o, 1); else if
    (get_rc(o) != 0) lean_dec_ref_cold(o)]. *)
Definition dec_ref_fn (o t1 t2 obj get sub cold: ident) : function := {|
  fn_return := tvoid; fn_callconv := cc_default; fn_params := (o, tobj obj) :: nil;
  fn_vars := nil; fn_temps := (t2, tint) :: (t1, tint) :: nil;
  fn_body := dbg ((o, tobj obj) :: nil)
    (Ssequence
      (Scall (Some t2) (Evar get (Tfunction (tobj obj :: nil) tint cc_default))
        (Etempvar o (tobj obj) :: nil))
      (Sifthenelse (Ebinop Ogt (Etempvar t2 tint) (Econst_int (Int.repr 1) tint) tint)
        (Scall None (Evar sub (Tfunction (tobj obj :: tint :: nil) tvoid cc_default))
          (Etempvar o (tobj obj) :: Econst_int (Int.repr 1) tint :: nil))
        (Ssequence
          (Scall (Some t1) (Evar get (Tfunction (tobj obj :: nil) tint cc_default))
            (Etempvar o (tobj obj) :: nil))
          (Sifthenelse (Ebinop One (Etempvar t1 tint) (Econst_int (Int.repr 0) tint) tint)
            (Scall None (Evar cold (Tfunction (tobj obj :: nil) tvoid cc_default))
              (Etempvar o (tobj obj) :: nil))
            Sskip)))) |}.

(** The count [n] at the object's address: above 1 it becomes [n - 1]; at 0 nothing
    changes; otherwise the outcome is one of [C], the contract of [lean_dec_ref_cold]. *)
Definition dec_ref_out (C: contract) : contract := fun vargs m t v m' =>
  exists b ofs n, vargs = Vptr b ofs :: nil /\ Mem.loadv Mint32 m (Vptr b ofs) = Some (Vint n) /\
  v = Vundef /\
  if Int.lt Int.one n then t = E0 /\ Mem.storev Mint32 m (Vptr b ofs) (Vint (Int.sub n Int.one)) = Some m'
  else if Int.eq n Int.zero then t = E0 /\ m' = m else C vargs m t Vundef m'.

Theorem dec_ref_meets: forall o t1 t2 obj get sub cold bg hg bs hs bc ef (C: contract),
  o <> t1 -> o <> t2 ->
  Genv.find_symbol ge get = Some bg -> Genv.find_funct_ptr ge bg = Some (Internal hg) ->
  type_of_function hg = Tfunction (tobj obj :: nil) tint cc_default ->
  body_meets function_entry2 get_rc_out hg ge ->
  Genv.find_symbol ge sub = Some bs -> Genv.find_funct_ptr ge bs = Some (Internal hs) ->
  type_of_function hs = Tfunction (tobj obj :: tint :: nil) tvoid cc_default ->
  body_meets function_entry2 sub_rc_out hs ge ->
  Genv.find_symbol ge cold = Some bc ->
  Genv.find_funct_ptr ge bc = Some (External ef (tobj obj :: nil) tvoid cc_default) ->
  (forall vargs m t m', C vargs m t Vundef m' -> external_call ef ge vargs m t Vundef m') ->
  body_meets function_entry2 (dec_ref_out C) (dec_ref_fn o t1 t2 obj get sub cold) ge.
Proof.
  intros until C. intros D1 D2 SG FG TG BG SS FS TS BS SC FC EC vargs m t v m' k
    (b & ofs & n & -> & L & -> & O) CC.
  eapply star_left with (t2 := t). { entry_tac. }
  eapply star_trans with (t2 := t). { apply DBG. intros id ty [H|[]]. inv H.
    eexists _, _. split; [tmp | reflexivity]. }
  eapply star_left with (t2 := t). { apply step_seq. }
  eapply star_trans with (t2 := t).
  { eapply call_star with (K := get_rc_out) (t := E0) (m' := m) (v := Vint n);
      [exact SG | exact FG | symmetry; exact TG | reflexivity | ev | exact BG | ].
    exists b, ofs, n. repeat split; auto. }
  eapply star_left with (t2 := t). { apply step_skip_seq. }
  change (Int.repr 1) with Int.one. change (Int.repr 0) with Int.zero.
  destruct (Int.lt Int.one n) eqn:LT.
  { destruct O as [-> ST].
    eapply star_left. { eapply step_ifthenelse with (b := true); [ev | simpl; rewrite LT; reflexivity]. }
    eapply star_trans.
    { eapply call_star with (K := sub_rc_out) (t := E0) (m' := m') (v := Vundef);
        [exact SS | exact FS | symmetry; exact TS | reflexivity | ev | exact BS | ].
      exists b, ofs, n, Int.one. repeat split; auto. }
    apply star_one. apply step_skip_call; [exact CC | reflexivity].
    all: traceEq. }
  eapply star_left with (t2 := t).
  { eapply step_ifthenelse with (b := false); [ev | simpl; rewrite LT; reflexivity]. }
  eapply star_left with (t2 := t). { apply step_seq. }
  eapply star_trans with (t2 := t).
  { eapply call_star with (K := get_rc_out) (t := E0) (m' := m) (v := Vint n);
      [exact SG | exact FG | symmetry; exact TG | reflexivity | ev | exact BG | ].
    exists b, ofs, n. repeat split; auto. }
  eapply star_left with (t2 := t). { apply step_skip_seq. }
  destruct (Int.eq n Int.zero) eqn:Z.
  { destruct O as [-> ->].
    eapply star_left. { eapply step_ifthenelse with (b := false); [ev | simpl; rewrite Z; reflexivity]. }
    apply star_one. apply step_skip_call; [exact CC | reflexivity].
    all: traceEq. }
  { eapply star_left. { eapply step_ifthenelse with (b := true); [ev | simpl; rewrite Z; reflexivity]. }
    eapply star_trans.
    { eapply ext_call_star with (t := t) (m' := m') (v := Vundef);
        [exact SC | exact FC | reflexivity | ev | apply EC; exact O]. }
    apply star_one. apply step_skip_call; [exact CC | reflexivity].
    all: traceEq. }
  all: traceEq.
Qed.

(** The outcomes of [contract_dec_ref] and [contract_dec_ref_cold]: an unshared constructor
    whose fields are scalars, with its size word at [-8], is freed. *)
Definition free_out : contract := fun vargs m t v m' =>
  exists b sz, vargs = Vptr b Ptrofs.zero :: nil /\ t = E0 /\ v = Vundef /\
  LeanRuntimeContracts.unshared_scalar_ctor Mem.loadv m (Vptr b Ptrofs.zero) = true /\
  Mem.load Mptr m b (- size_chunk Mptr) = Some (Vptrofs sz) /\
  Mem.free m b (- size_chunk Mptr) (Ptrofs.unsigned sz) = Some m'.

(** At count 1 the body calls [lean_dec_ref_cold], so a [lean_dec_ref_cold] that allows the
    outcomes of [contract_dec_ref_cold] gives those of [contract_dec_ref]. *)
Corollary dec_ref_free_meets: forall o t1 t2 obj get sub cold bg hg bs hs bc ef,
  o <> t1 -> o <> t2 ->
  Genv.find_symbol ge get = Some bg -> Genv.find_funct_ptr ge bg = Some (Internal hg) ->
  type_of_function hg = Tfunction (tobj obj :: nil) tint cc_default ->
  body_meets function_entry2 get_rc_out hg ge ->
  Genv.find_symbol ge sub = Some bs -> Genv.find_funct_ptr ge bs = Some (Internal hs) ->
  type_of_function hs = Tfunction (tobj obj :: tint :: nil) tvoid cc_default ->
  body_meets function_entry2 sub_rc_out hs ge ->
  Genv.find_symbol ge cold = Some bc ->
  Genv.find_funct_ptr ge bc = Some (External ef (tobj obj :: nil) tvoid cc_default) ->
  (forall vargs m t m', free_out vargs m t Vundef m' -> external_call ef ge vargs m t Vundef m') ->
  body_meets function_entry2 free_out (dec_ref_fn o t1 t2 obj get sub cold) ge.
Proof.
  intros. eapply meets_weaken; [ | eapply dec_ref_meets; eauto].
  intros vargs m t v m' O. pose proof O as (b & sz & -> & -> & -> & U & _).
  revert U. unfold LeanRuntimeContracts.unshared_scalar_ctor.
  destruct (Mem.loadv Mint32 m _) as [[| rc | | | |]|] eqn:R; try (intro; discriminate);
  destruct (Mem.loadv Mint8unsigned m _) as [[| ot | | | |]|]; try (intro; discriminate);
  destruct (Mem.loadv Mint8unsigned m _) as [[| tg | | | |]|]; try (intro; discriminate).
  intros U. apply andb_prop in U as [U _]. apply andb_prop in U as [U _].
  pose proof (Int.eq_spec rc Int.one) as E. rewrite U in E. subst rc.
  cbn [Val.offset_ptr] in R. rewrite Ptrofs.add_zero in R.
  exists b, Ptrofs.zero, Int.one. split; [reflexivity |]. split; [exact R |]. split; [reflexivity |].
  change (Int.lt Int.one Int.one) with false. change (Int.eq Int.one Int.zero) with false.
  exact O.
Qed.

(** ** The contract fields, the initialized header and the direct lemmas

  The route for a helper that ccomp compiles as an internal function: the compiled program
  makes no external call there, so the statement is that the body produces every outcome the
  helper's contract field (LeanRuntimeContracts.v) grants the external of the Lean-side
  program, at the premises the field states and those listed here.  No premise on CompCert's
  Parameter [external_functions_sem] enters ([Internalize.ext_meets] is not used).  [*_field]
  is the outcome relation of a field, and [*_field_eq] proves that the field is the statement
  that a semantics allows all of it ([allows]); [fields_allowed] is the instance at the record.

  The [*_meets] whose precondition is stronger than the field, with the extra premise:
  - [is_result_meets] ([lean_io_result_is_error], [lean_io_result_is_ok]): the header word
    loads as an integer and the object does not wrap around the address space.  At an object
    pointer [Vptr b Ptrofs.zero] (the pointer the allocation contracts return) the second
    holds, and the first is [hdr_init m b], an invariant of the objects ([obj_arg]):
    [hdr_init_ctor_alloc], [hdr_init_small_object_core] and [hdr_init_alloc_object]
    establish it from the outcomes of [contract_alloc_ctor] (LeanRuntimeContracts.v, the
    external [lean_alloc_ctor] of the Lean-side program), [contract_alloc_small_object_core]
    and [contract_alloc_object] (LeanRuntimeHelpers.v, the externals
    [lean_alloc_small_object_core] and [lean_alloc_object] of the mimalloc build,
    include/lean/config.h:10) and keep it at the other objects, and [set_rc_hdr],
    [sub_rc_hdr], [ctor_set_hdr], [set_scalar_hdr], [st_header_hdr] and [free_hdr] keep it
    for the helpers that write into objects.  [is_error_direct] is the result.
    [contract_alloc_object] takes the bytes 6 and 7 of the header word (the [m_other] and
    [m_tag] bitfields), which the C allocator does not write, to be defined bytes of some
    value it does not state, and [contract_mi_malloc] the whole word: a modelling assumption
    about the external allocator (each field's docstring separates the abstract contract from
    its concrete-runtime justification, which no theorem checks).  [alloc_ctor_new] takes of
    the allocator only [fresh_obj]: [st_header_out] states the loads of the word it reads, so
    the invariant holds at every outcome; that an outcome exists on the large path
    ([alloc_big_out_exists]) is where [contract_mi_malloc]'s defined word enters.
  - [ctor_set_meets] ([lean_ctor_set]): the stored value is a pointer or a boxed scalar
    ([ptr_val], [stored_repr]): the body converts it to [lean_object *], which CompCert's
    [sem_cast] defines on a 64-bit target for those values only.  This is the value
    representation of the Lean side (a Lean value is an object pointer or a boxed scalar), a
    premise at each call.  [ctor_set_direct] is the result; the field's premise that the block
    is not volatile is not needed.
  - [box_uint32_meets] and [dec_ref_free_meets]: none; [box_uint32_out] and [free_out] are
    the outcomes of [contract_box_uint32] and [contract_dec_ref] ([box_uint32_field_eq],
    [dec_ref_field_eq]).  [dec_ref_free_meets] also takes, for the external
    [lean_dec_ref_cold] that the compiled body does call, the outcomes of
    [contract_dec_ref_cold] (LeanRuntimeHelpers.v) as a premise.
  The other [*_out] have no field in either record: they are the contracts of lean.h
  helpers that other helpers call, and the callers' theorems take them as premises. *)

Local Open Scope string_scope.

(** A semantics [sem] allows at [name] and [sg] every outcome of [K] in each symbol
    environment. *)
Definition allows (sem: string -> signature -> extcall_sem) (name: string) (sg: signature)
    (K: Senv.t -> contract) : Prop :=
  forall se vargs m t v m', K se vargs m t v m' -> sem name sg se vargs m t v m'.

(** The outcomes of [K] from arguments and memory that satisfy [P]. *)
Definition under (P: list val -> mem -> Prop) (K: contract) : contract :=
  fun vargs m t v m' => P vargs m /\ K vargs m t v m'.

Lemma box_uint32_field_eq: forall sem,
  (forall se n m, sem "lean_box_uint32" LeanRuntimeContracts.sig_box_uint32 se (Vint n :: nil) m E0
      (Vlong (Int64.repr (2 * Int.unsigned n + 1))) m) <->
  allows sem "lean_box_uint32" LeanRuntimeContracts.sig_box_uint32 (fun _ => box_uint32_out).
Proof.
  intros sem. split.
  - intros F se vargs m t v m' (n & -> & -> & -> & ->). apply F.
  - intros A se n m. apply A. exists n. repeat split.
Qed.

(** The outcomes of [contract_io_result_is_error]: the tag byte of the argument loads as [tg],
    the result is [tg == 1], nothing else changes. *)
Definition is_error_field : contract := fun vargs m t v m' =>
  exists p tg, vargs = p :: nil /\
  Mem.loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_tag_offset)) = Some (Vint tg) /\
  t = E0 /\ v = Vint (if Int.eq tg Int.one then Int.one else Int.zero) /\ m' = m.

Lemma is_error_field_eq: forall sem,
  (forall se p t m,
    Mem.loadv Mint8unsigned m (Val.offset_ptr p (Ptrofs.repr lean_object_m_tag_offset)) = Some (Vint t) ->
    sem "lean_io_result_is_error" LeanRuntimeContracts.sig_ptr_bool se (p :: nil) m E0
      (Vint (if Int.eq t Int.one then Int.one else Int.zero)) m) <->
  allows sem "lean_io_result_is_error" LeanRuntimeContracts.sig_ptr_bool (fun _ => is_error_field).
Proof.
  intros sem. split.
  - intros F se vargs m t v m' (p & tg & -> & L & -> & -> & ->). apply F. exact L.
  - intros A se p t m L. apply A. exists p, t. repeat split. exact L.
Qed.

(** The outcomes of [contract_ctor_set] in the symbol environment [se]. *)
Definition ctor_set_field (se: Senv.t) : contract := fun vargs m t v m' =>
  exists b o i x, vargs = Vptr b o :: Vint i :: x :: nil /\ Senv.block_is_volatile se b = false /\
  Mem.storev Mptr m (Vptr b (Ptrofs.add o (LeanRuntimeContracts.field_offset i))) x = Some m' /\
  t = E0 /\ v = Vundef.

Lemma ctor_set_field_eq: forall sem,
  (forall se b o i x m m', Senv.block_is_volatile se b = false ->
    Mem.storev Mptr m (Vptr b (Ptrofs.add o (LeanRuntimeContracts.field_offset i))) x = Some m' ->
    sem "lean_ctor_set" LeanRuntimeContracts.sig_ctor_set se (Vptr b o :: Vint i :: x :: nil) m E0 Vundef m') <->
  allows sem "lean_ctor_set" LeanRuntimeContracts.sig_ctor_set ctor_set_field.
Proof.
  intros sem. split.
  - intros F se vargs m t v m' (b & o & i & x & -> & V & S & -> & ->). apply F; assumption.
  - intros A se b o i x m m' V S. apply A. exists b, o, i, x. repeat split; assumption.
Qed.

(** [free_out] at any name and signature: the shape of [contract_dec_ref] and
    [contract_dec_ref_cold] (LeanRuntimeHelpers.v). *)
Lemma free_out_allows: forall sem name sg,
  (forall se b sz m m',
    LeanRuntimeContracts.unshared_scalar_ctor Mem.loadv m (Vptr b Ptrofs.zero) = true ->
    Mem.load Mptr m b (- size_chunk Mptr) = Some (Vptrofs sz) ->
    Mem.free m b (- size_chunk Mptr) (Ptrofs.unsigned sz) = Some m' ->
    sem name sg se (Vptr b Ptrofs.zero :: nil) m E0 Vundef m') <->
  allows sem name sg (fun _ => free_out).
Proof.
  intros sem name sg. split.
  - intros F se vargs m t v m' (b & sz & -> & -> & -> & U & L & FR). eapply F; eassumption.
  - intros A se b sz m m' U L FR. apply A. exists b, sz. repeat split; assumption.
Qed.

Lemma dec_ref_field_eq: forall sem,
  (forall se b sz m m',
    LeanRuntimeContracts.unshared_scalar_ctor Mem.loadv m (Vptr b Ptrofs.zero) = true ->
    Mem.load Mptr m b (- size_chunk Mptr) = Some (Vptrofs sz) ->
    Mem.free m b (- size_chunk Mptr) (Ptrofs.unsigned sz) = Some m' ->
    sem "lean_dec_ref" LeanRuntimeContracts.sig_ptr_void se (Vptr b Ptrofs.zero :: nil) m E0 Vundef m') <->
  allows sem "lean_dec_ref" LeanRuntimeContracts.sig_ptr_void (fun _ => free_out).
Proof. intros sem. apply free_out_allows. Qed.

(** The four fields of the record, at any semantics that meets it. *)
Corollary fields_allowed: forall sem, LeanRuntimeContracts.LeanRuntimeContracts sem ->
  allows sem "lean_box_uint32" LeanRuntimeContracts.sig_box_uint32 (fun _ => box_uint32_out) /\
  allows sem "lean_io_result_is_error" LeanRuntimeContracts.sig_ptr_bool (fun _ => is_error_field) /\
  allows sem "lean_ctor_set" LeanRuntimeContracts.sig_ctor_set ctor_set_field /\
  allows sem "lean_dec_ref" LeanRuntimeContracts.sig_ptr_void (fun _ => free_out).
Proof.
  intros sem R. repeat split.
  - exact (proj1 (box_uint32_field_eq sem) (LeanRuntimeContracts.contract_box_uint32 sem R)).
  - exact (proj1 (is_error_field_eq sem) (LeanRuntimeContracts.contract_io_result_is_error sem R)).
  - exact (proj1 (ctor_set_field_eq sem) (LeanRuntimeContracts.contract_ctor_set sem R)).
  - exact (proj1 (dec_ref_field_eq sem) (LeanRuntimeContracts.contract_dec_ref sem R)).
Qed.

Local Close Scope string_scope.

(** The header word of the object at [Vptr b Ptrofs.zero] (offset [lean_header_word_offset])
    loads as an integer: its four bytes are initialized. *)
Definition hdr_init (m: mem) (b: block) : Prop :=
  exists w, Mem.load Mint32 m b lean_header_word_offset = Some (Vint w).

(** Every object whose header word is initialized in [m] has it initialized in [m']. *)
Definition hdr_kept (m m': mem) : Prop := forall b, hdr_init m b -> hdr_init m' b.

(** The argument list starts with an object pointer whose header word is initialized. *)
Definition obj_arg (vargs: list val) (m: mem) : Prop :=
  exists b rest, vargs = Vptr b Ptrofs.zero :: rest /\ hdr_init m b.

Lemma hdr_init_valid: forall m b, hdr_init m b -> Mem.valid_block m b.
Proof.
  intros m b [w L]. eapply Mem.valid_access_valid_block.
  eapply Mem.valid_access_implies; [eapply Mem.load_valid_access; exact L | constructor].
Qed.

Lemma hdr_init_store_word: forall m b n m',
  Mem.store Mint32 m b lean_header_word_offset (Vint n) = Some m' -> hdr_init m' b.
Proof. intros m b n m' S. exists n. erewrite Mem.load_store_same by exact S. reflexivity. Qed.

Lemma hdr_init_store_other: forall chunk m b' ofs v m' b,
  Mem.store chunk m b' ofs v = Some m' ->
  b <> b' \/ lean_header_word_offset + 4 <= ofs \/ ofs + size_chunk chunk <= lean_header_word_offset ->
  hdr_init m b -> hdr_init m' b.
Proof.
  intros chunk m b' ofs v m' b S D [w L]. exists w. rewrite <- L.
  eapply Mem.load_store_other; [exact S |]. exact D.
Qed.

Lemma hdr_init_alloc_other: forall m lo hi m' b' b,
  Mem.alloc m lo hi = (m', b') -> hdr_init m b -> hdr_init m' b.
Proof.
  intros m lo hi m' b' b A H. pose proof (hdr_init_valid _ _ H) as V. destruct H as [w L].
  exists w. rewrite <- L. eapply Mem.load_alloc_unchanged; eauto.
Qed.

Lemma hdr_init_alloc_fresh: forall m lo hi m' b' b,
  Mem.alloc m lo hi = (m', b') -> hdr_init m b -> b <> b'.
Proof.
  intros m lo hi m' b' b A H E. subst. apply (Mem.fresh_block_alloc _ _ _ _ _ A).
  exact (hdr_init_valid _ _ H).
Qed.

(** A store outside the header word keeps the header words of all objects. *)
Lemma hdr_kept_store: forall chunk m b ofs v m',
  Mem.store chunk m b ofs v = Some m' ->
  lean_header_word_offset + 4 <= ofs \/ ofs + size_chunk chunk <= lean_header_word_offset ->
  hdr_kept m m'.
Proof.
  intros chunk m b ofs v m' S D b0 H. eapply hdr_init_store_other; [exact S | | exact H].
  destruct (eq_block b0 b); [right; exact D | left; exact n].
Qed.

Lemma hdr_init_store_list_other: forall l m b' m' b,
  LeanRuntimeContracts.store_list m b' l = Some m' -> b <> b' -> hdr_init m b -> hdr_init m' b.
Proof.
  induction l as [|[[c o] v] l IH]; simpl; intros m b' m' b S D H.
  - congruence.
  - destruct (Mem.store c m b' o v) as [m1|] eqn:S1; [|discriminate].
    eapply IH; [exact S | exact D |]. eapply hdr_init_store_other; [exact S1 | left; exact D | exact H].
Qed.

Lemma hdr_init_store_list_last: forall l w m b m',
  LeanRuntimeContracts.store_list m b (l ++ (Mint32, lean_header_word_offset, Vint w) :: nil) = Some m' ->
  hdr_init m' b.
Proof.
  induction l as [|[[c o] v] l IH]; simpl; intros w m b m' S.
  - destruct (Mem.store _ _ _ _ _) as [m1|] eqn:S1; [|discriminate].
    inv S. eapply hdr_init_store_word; exact S1.
  - destruct (Mem.store c m b o v) as [m1|]; [|discriminate]. eapply IH; exact S.
Qed.

Lemma last_two {A: Type}: forall (x r c: A) l, x :: l ++ r :: c :: nil = (x :: l ++ r :: nil) ++ c :: nil.
Proof. intros. simpl. rewrite <- app_assoc. reflexivity. Qed.

(** [contract_alloc_ctor]: the stores of [ctor_spec] end with the 32-bit header word, so the
    header word of the fresh object is initialized, and those of the other objects stay. *)
Lemma hdr_init_ctor_alloc: forall args sz l m m1 b m2,
  LeanRuntimeContracts.ctor_spec args = Some (sz, l) ->
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned sz) = (m1, b) ->
  LeanRuntimeContracts.store_list m1 b (LeanRuntimeContracts.object_stores sz l) = Some m2 ->
  hdr_init m2 b /\ hdr_kept m m2.
Proof.
  intros args sz l m m1 b m2 C A S. split.
  - assert (E: exists l0 w, LeanRuntimeContracts.object_stores sz l =
        l0 ++ (Mint32, lean_header_word_offset, Vint w) :: nil).
    { unfold LeanRuntimeContracts.ctor_spec in C.
      destruct args as [|[] [|[] [|[] [|]]]]; try discriminate C.
      match type of C with (if ?c then _ else _) = _ => destruct c end; [|discriminate C].
      inv C. unfold LeanRuntimeContracts.object_stores, LeanRuntimeContracts.header_stores.
      eexists _, _. apply last_two. }
    destruct E as (l0 & w & E). rewrite E in S. eapply hdr_init_store_list_last; exact S.
  - intros b0 H0. eapply hdr_init_store_list_other; [exact S | eapply hdr_init_alloc_fresh; eauto |].
    eapply hdr_init_alloc_other; [exact A | exact H0].
Qed.

(** [contract_alloc_small_object_core] (LeanRuntimeHelpers.v): the 8-byte 0 at offset 0 and
    the 16-bit size at offset 4 initialize the header word of the fresh object, and those of
    the other objects stay. *)
Lemma hdr_init_small_object_core: forall n m m1 b m2 m3 m4,
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_intu n)) = (m1, b) ->
  Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu n)) = Some m2 ->
  Mem.store Mint64 m2 b 0 (Vlong Int64.zero) = Some m3 ->
  Mem.store Mint16unsigned m3 b lean_header_word_offset (Vint n) = Some m4 ->
  hdr_init m4 b /\ hdr_kept m m4.
Proof.
  intros n m m1 b m2 m3 m4 A S2 S3 S4. split.
  - pose proof (Mem.loadbytes_store_same _ _ _ _ _ _ S3) as L3.
    change (size_chunk Mint64) with (6 + 2) in L3.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ L3) as (l1 & l2 & _ & L2 & E); try lia.
    change (encode_val Mint64 (Vlong Int64.zero))
      with (inj_bytes (encode_int 8 (Int64.unsigned Int64.zero))) in E.
    apply map_eq_app in E as (l1' & l2' & _ & _ & E2). subst l2.
    pose proof (Mem.loadbytes_store_same _ _ _ _ _ _ S4) as L4.
    rewrite <- (Mem.loadbytes_store_other _ _ _ _ _ _ S4 b (0 + 6) 2) in L2
      by (right; right; right; unfold lean_header_word_offset; simpl; lia).
    replace (0 + 6) with (lean_header_word_offset + size_chunk Mint16unsigned) in L2 by reflexivity.
    pose proof (Mem.loadbytes_concat _ _ _ _ _ _ _ L4 L2) as L.
    change (size_chunk Mint16unsigned + 2) with (size_chunk Mint32) in L.
    change (encode_val Mint16unsigned (Vint n))
      with (inj_bytes (encode_int 2 (Int.unsigned n))) in L.
    unfold inj_bytes in L. rewrite <- map_app in L. fold (inj_bytes (encode_int 2 (Int.unsigned n) ++ l2')) in L.
    apply Mem.loadbytes_load in L; [| simpl; lia | simpl; lia | exists 1; reflexivity].
    unfold decode_val in L. rewrite proj_inj_bytes in L. eexists. exact L.
  - intros b0 H0. assert (D: b0 <> b) by (eapply hdr_init_alloc_fresh; eauto).
    eapply hdr_init_store_other; [exact S4 | left; exact D |].
    eapply hdr_init_store_other; [exact S3 | left; exact D |].
    eapply hdr_init_store_other; [exact S2 | left; exact D |].
    eapply hdr_init_alloc_other; [exact A | exact H0].
Qed.

(** [contract_alloc_object] (LeanRuntimeHelpers.v): a 32-bit header word at offset 4 (there
    [h << 16], for every [h]) after the size word initializes the header word of the fresh
    object, and those of the other objects stay. *)
Lemma hdr_init_alloc_object: forall lo hi v w m m1 b m2 m3,
  Mem.alloc m lo hi = (m1, b) ->
  Mem.store Mptr m1 b (- size_chunk Mptr) v = Some m2 ->
  Mem.store Mint32 m2 b lean_header_word_offset (Vint w) = Some m3 ->
  hdr_init m3 b /\ hdr_kept m m3.
Proof.
  intros lo hi v w m m1 b m2 m3 A S2 S3. split; [eapply hdr_init_store_word; exact S3|].
  intros b0 H0. assert (D: b0 <> b) by (eapply hdr_init_alloc_fresh; eauto).
  eapply hdr_init_store_other; [exact S3 | left; exact D |].
  eapply hdr_init_store_other; [exact S2 | left; exact D |].
  eapply hdr_init_alloc_other; [exact A | exact H0].
Qed.

(** The helpers that write into an object, at an object pointer: [m_rc] (bytes 0 to 3) and the
    fields and scalars (from byte 8) lie outside the header word, [st_header_out] writes the
    word as an integer (and so also initializes it), and [free_out] frees only its object. *)
Lemma set_rc_hdr: forall b n m t v m',
  set_rc_out (Vptr b Ptrofs.zero :: Vint n :: nil) m t v m' -> hdr_kept m m'.
Proof.
  intros b n m t v m' (b' & ofs & x & E & S & _ & _). inv E.
  unfold Mem.storev in S. rewrite Ptrofs.unsigned_zero in S.
  eapply hdr_kept_store; [exact S | right; unfold lean_header_word_offset; simpl; lia].
Qed.

Lemma sub_rc_hdr: forall b s m t v m',
  sub_rc_out (Vptr b Ptrofs.zero :: Vint s :: nil) m t v m' -> hdr_kept m m'.
Proof.
  intros b s m t v m' (b' & ofs & n & x & E & _ & S & _ & _). inv E.
  unfold Mem.storev in S. rewrite Ptrofs.unsigned_zero in S.
  eapply hdr_kept_store; [exact S | right; unfold lean_header_word_offset; simpl; lia].
Qed.

Lemma ctor_set_hdr: forall b i x m t v m',
  ctor_set_out (Vptr b Ptrofs.zero :: Vint i :: x :: nil) m t v m' -> hdr_kept m m'.
Proof.
  intros b i x m t v m' (b' & ofs & n & y & E & _ & S & _ & _). inv E.
  pose proof (Int.unsigned_range_2 n) as R.
  assert (M: Int.max_unsigned = 4294967295) by reflexivity.
  assert (PM: Ptrofs.max_unsigned = 18446744073709551615) by reflexivity.
  unfold Mem.storev, LeanRuntimeContracts.field_offset in S. rewrite Ptrofs.add_zero_l in S.
  rewrite Ptrofs.unsigned_repr in S by (unfold lean_ctor_object_m_objs_offset; lia).
  assert (PMod: Ptrofs.modulus = 18446744073709551616) by reflexivity.
  rewrite zle_true in S by (unfold lean_ctor_object_m_objs_offset; change (size_chunk Mptr) with 8; lia).
  eapply hdr_kept_store; [exact S | left; unfold lean_header_word_offset, lean_ctor_object_m_objs_offset; lia].
Qed.

Lemma set_scalar_hdr: forall ty chunk b off x m t v m',
  set_scalar_out ty chunk (Vptr b Ptrofs.zero :: Vint off :: x :: nil) m t v m' -> hdr_kept m m'.
Proof.
  intros ty chunk b off x m t v m' (b' & ofs & n & y & y' & E & _ & _ & S & _ & _). inv E.
  pose proof (Int.unsigned_range_2 n) as R.
  assert (M: Int.max_unsigned = 4294967295) by reflexivity.
  assert (PM: Ptrofs.max_unsigned = 18446744073709551615) by reflexivity.
  unfold Mem.storev in S. rewrite Ptrofs.add_zero_l in S.
  rewrite Ptrofs.unsigned_repr in S by (unfold lean_ctor_object_m_objs_offset; lia).
  assert (PMod: Ptrofs.modulus = 18446744073709551616) by reflexivity.
  assert (SC: size_chunk chunk <= 8) by (destruct chunk; simpl size_chunk; lia).
  rewrite zle_true in S by (unfold lean_ctor_object_m_objs_offset; lia).
  eapply hdr_kept_store; [exact S | left; unfold lean_header_word_offset, lean_ctor_object_m_objs_offset; lia].
Qed.

Lemma st_header_hdr: forall b tg ot m t v m',
  st_header_out (Vptr b Ptrofs.zero :: Vint tg :: Vint ot :: nil) m t v m' ->
  hdr_kept m m' /\ hdr_init m' b.
Proof.
  intros b tg ot m t v m' (b' & ofs & x & y & m1 & c1 & m2 & c2 & E & S1 & _ & S2 & _ & S3 & _ & _).
  inv E. unfold Mem.storev in S1, S2, S3. rewrite Ptrofs.add_zero_l in S2, S3.
  change (Ptrofs.unsigned (Ptrofs.repr lean_header_word_offset)) with lean_header_word_offset in S2, S3.
  rewrite Ptrofs.unsigned_zero in S1.
  assert (I: hdr_init m' b') by (eapply hdr_init_store_word; exact S3).
  split; [| exact I].
  intros b0 H0. destruct (eq_block b0 b'); [subst; exact I |].
  eapply hdr_init_store_other; [exact S3 | left; exact n |].
  eapply hdr_init_store_other; [exact S2 | left; exact n |].
  eapply hdr_init_store_other; [exact S1 | left; exact n | exact H0].
Qed.

Lemma free_hdr: forall b m t v m',
  free_out (Vptr b Ptrofs.zero :: nil) m t v m' ->
  forall b0, b0 <> b -> hdr_init m b0 -> hdr_init m' b0.
Proof.
  intros b m t v m' (b' & sz & E & _ & _ & _ & _ & F) b0 D [w L]. inv E.
  exists w. rewrite <- L. eapply Mem.load_free; [exact F | left; exact D].
Qed.

(** [is_result_out 1] gives the outcomes of [contract_io_result_is_error]; at an object pointer
    whose header word is initialized, every outcome of the field is one of [is_result_out 1]. *)
Lemma is_result_out_field: forall vargs m t v m',
  is_result_out 1 vargs m t v m' -> is_error_field vargs m t v m'.
Proof.
  intros vargs m t v m' (b & ofs & w & tg & -> & _ & _ & LT & -> & -> & ->).
  exists (Vptr b ofs), tg. repeat split. exact LT.
Qed.

Lemma is_error_field_out: forall vargs m t v m',
  under obj_arg is_error_field vargs m t v m' -> is_result_out 1 vargs m t v m'.
Proof.
  intros vargs m t v m' ((b & rest & E & w & L) & (p & tg & E' & LT & -> & -> & ->)).
  rewrite E in E'. inv E'.
  assert (PM: Ptrofs.max_unsigned = 18446744073709551615) by reflexivity.
  exists b, Ptrofs.zero, w, tg. repeat split.
  - rewrite Ptrofs.unsigned_zero, PM. unfold lean_object_size. lia.
  - unfold Mem.loadv. rewrite Ptrofs.add_zero_l.
    change (Ptrofs.unsigned (Ptrofs.repr lean_header_word_offset)) with lean_header_word_offset. exact L.
  - exact LT.
Qed.

(** [lean_io_result_is_error]'s body produces every outcome of [contract_io_result_is_error] at
    an object pointer whose header word is initialized. *)
Theorem is_error_direct: forall r t1 ptag obj b h,
  r <> t1 ->
  Genv.find_symbol ge ptag = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: nil) tuchar cc_default ->
  body_meets function_entry2 ptr_tag_out h ge ->
  body_meets function_entry2 (under obj_arg is_error_field) (is_result_fn r t1 ptag obj 1) ge.
Proof.
  intros. eapply meets_weaken; [apply is_error_field_out | eapply is_result_meets; eauto].
Qed.

(** The stored value (the third argument) is a pointer or a boxed scalar. *)
Definition stored_repr (vargs: list val) (m: mem) : Prop :=
  exists o i x, vargs = o :: i :: x :: nil /\ ptr_val x.

(** At a pointer or boxed scalar [ctor_set_out] is the outcome of [contract_ctor_set], and it
    gives the field's outcomes at every block that is not volatile. *)
Lemma ctor_set_field_out: forall se vargs m t v m',
  under stored_repr (ctor_set_field se) vargs m t v m' -> ctor_set_out vargs m t v m'.
Proof.
  intros se vargs m t v m' ((o & i & x & E & P) & (b & ofs & n & y & E' & _ & S & -> & ->)).
  rewrite E in E'. inv E'. exists b, ofs, n, y. repeat split; assumption.
Qed.

Lemma ctor_set_out_field: forall se vargs m t v m',
  ctor_set_out vargs m t v m' ->
  (forall b ofs rest, vargs = Vptr b ofs :: rest -> Senv.block_is_volatile se b = false) ->
  ctor_set_field se vargs m t v m'.
Proof.
  intros se vargs m t v m' (b & ofs & n & y & -> & _ & S & -> & ->) V.
  exists b, ofs, n, y. repeat split; auto. eapply V; reflexivity.
Qed.

(** [lean_ctor_set]'s body produces every outcome of [contract_ctor_set], in every symbol
    environment, whose stored value is a pointer or a boxed scalar. *)
Theorem ctor_set_direct: forall se o i v t1 obj cptr b h,
  o <> i -> o <> v -> i <> v -> o <> t1 -> i <> t1 -> v <> t1 ->
  Genv.find_symbol ge cptr = Some b -> Genv.find_funct_ptr ge b = Some (Internal h) ->
  type_of_function h = Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default ->
  body_meets function_entry2 objs_out h ge ->
  body_meets function_entry2 (under stored_repr (ctor_set_field se)) (ctor_set_fn o i v t1 obj cptr) ge.
Proof.
  intros. eapply meets_weaken; [apply ctor_set_field_out | eapply ctor_set_meets; eauto].
Qed.

(** [lean_alloc_small_object] after [SimplLocals] on x86-64 ([sizeof(void * ) = 8]):
    [sz = lean_align(sz, 8); if (sz <= 128 * sizeof(void * )) return
    lean_alloc_small_object_core(sz);], then [big], the branch for larger sizes
    ([lean_inc_heartbeat], [mi_malloc], [lean_internal_panic_out_of_memory] and the header
    store; [alloc_big]), which [alloc_small_meets] does not run and [alloc_big_meets] runs.
    [st] is the assignment of the aligned size to the lifted parameter [sz] (SimplLocals'
    [Sset_debug], [sets_l2i]). *)
Definition alloc_small_fn (sz t1 t2 t3 mem o obj align core: ident) (st big: statement)
    : function := {|
  fn_return := tobj obj; fn_callconv := cc_default; fn_params := (sz, tuint) :: nil;
  fn_vars := nil;
  fn_temps := (mem, tptr tvoid) :: (o, tobj obj) :: (t3, tptr tvoid) :: (t2, tobj obj) ::
    (t1, tulong) :: nil;
  fn_body := dbg ((sz, tuint) :: nil)
    (Ssequence
      (Ssequence
        (Scall (Some t1) (Evar align (Tfunction (tulong :: tulong :: nil) tulong cc_default))
          (Etempvar sz tuint :: Econst_int (Int.repr 8) tint :: nil))
        st)
      (Ssequence
        (Sifthenelse (Ebinop Ole (Etempvar sz tuint)
            (Ebinop Omul (Econst_int (Int.repr 128) tint) (Esizeof (tptr tvoid) tulong) tulong)
            tint)
          (Ssequence
            (Scall (Some t2) (Evar core (Tfunction (tuint :: nil) (tobj obj) cc_default))
              (Etempvar sz tuint :: nil))
            (Sreturn (Some (Etempvar t2 (tobj obj)))))
          Sskip)
        big)) |}.

(** [st] sets [sz] to the [unsigned long] temporary [t1] converted to [unsigned], with no
    event: SimplLocals' [Sset_debug sz tuint (Etempvar t1 tulong)] with and without [-g]
    ([HelperExports.sset_debug_l2i]). *)
Definition sets_l2i (st: statement) (sz t1: ident) : Prop :=
  forall f k le m x, le ! t1 = Some (Vlong x) ->
  star (stepf function_entry2) ge (State f st k empty_env le m) E0
    (State f Sskip k empty_env (PTree.set sz (Vint (Int.repr (Int64.unsigned x))) le) m).

(** [lean_align(n, 8)] ([align_out]) at the [unsigned] [n], converted back to [unsigned]:
    [n] rounded up to a multiple of 8, modulo [2^32]. *)
Definition align8 (n: int) : int :=
  let x := Int64.repr (Int.unsigned n) in let y := Int64.repr 8 in
  Int.repr (Int64.unsigned (Int64.add (Int64.mul (Int64.divu x y) y)
    (if Int64.eq (Int64.modu x y) Int64.zero then Int64.zero else y))).

(** The outcomes of [contract_alloc_small_object_core] (LeanRuntimeHelpers.v): at a size [n]
    that [small_object_size_ok] accepts, a fresh block at the malloc layout whose first 8
    bytes are 0 and whose 16-bit [m_cs_sz] (offset 4) is [n]. *)
Definition core_out : contract := fun vargs m t v m' =>
  exists n m1 b m2 m3, vargs = Vint n :: nil /\ t = E0 /\ v = Vptr b Ptrofs.zero /\
  LeanRuntimeHelpers.small_object_size_ok n = true /\
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_intu n)) = (m1, b) /\
  Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu n)) = Some m2 /\
  Mem.store Mint64 m2 b 0 (Vlong Int64.zero) = Some m3 /\
  Mem.store Mint16unsigned m3 b lean_header_word_offset (Vint n) = Some m'.

(** The field [contract_alloc_small_object_core] of the helper records: [sem] allows every
    outcome of [core_out] at [lean_alloc_small_object_core]. *)
Lemma core_field_allows: forall init_run mark_run io_error sem,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  allows sem "lean_alloc_small_object_core" LeanRuntimeHelpers.sig_alloc_small_object_core
    (fun _ => core_out).
Proof.
  intros init_run mark_run io_error sem R se vargs m t v m'
    (n & m1 & b & m2 & m3 & -> & -> & -> & S & A & S2 & S3 & S4).
  eapply LeanRuntimeHelpers.contract_alloc_small_object_core; eauto.
Qed.

(** The small branch of [lean_alloc_small_object(n)]: the outcomes of
    [contract_alloc_small_object_core] at the aligned size [align8 n]. *)
Definition alloc_small_out : contract := fun vargs m t v m' =>
  exists n, vargs = Vint n :: nil /\ core_out (Vint (align8 n) :: nil) m t v m'.

(** [lean_alloc_small_object(n)] for every [n] whose aligned size [small_object_size_ok]
    accepts: the body calls [lean_align], then the external [lean_alloc_small_object_core]
    at the aligned size (through [ext_call_star]) and returns its result, given a
    [lean_align] body that meets [align_out] and an external that allows the outcomes of
    [contract_alloc_small_object_core] ([core_out], [core_field_allows]). *)
Theorem alloc_small_meets: forall sz t1 t2 t3 mem o obj align core st big ba ha bc ef,
  sz <> mem -> sz <> o -> sz <> t3 -> sz <> t2 -> sz <> t1 ->
  Genv.find_symbol ge align = Some ba -> Genv.find_funct_ptr ge ba = Some (Internal ha) ->
  type_of_function ha = Tfunction (tulong :: tulong :: nil) tulong cc_default ->
  body_meets function_entry2 align_out ha ge ->
  sets_l2i st sz t1 ->
  Genv.find_symbol ge core = Some bc ->
  Genv.find_funct_ptr ge bc = Some (External ef (tuint :: nil) (tobj obj) cc_default) ->
  (forall vargs m t v m', core_out vargs m t v m' -> external_call ef ge vargs m t v m') ->
  body_meets function_entry2 alloc_small_out
    (alloc_small_fn sz t1 t2 t3 mem o obj align core st big) ge.
Proof.
  intros until ef. intros D1 D2 D3 D4 D5 SA FA TA BA ST SC FC EC vargs m t v m' k
    (n & -> & O) CC.
  pose proof O as (n' & m1 & b & m2 & m3 & E & -> & -> & OK & _).
  injection E as E. subst n'.
  assert (LE: Int.unsigned (align8 n) <= 128 * 8).
  { unfold LeanRuntimeHelpers.small_object_size_ok in OK.
    apply andb_prop in OK as [_ OK]. apply Z.leb_le in OK. exact OK. }
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    exists (Vint n), (Vint n). split; [apply PTree.gss | reflexivity]. }
  eapply star_left. { apply step_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := align_out) (t := E0) (m' := m)
      (vargs := Vlong (Int64.repr (Int.unsigned n)) :: Vlong (Int64.repr 8) :: nil);
      [exact SA | exact FA | symmetry; exact TA | reflexivity | ev | exact BA | ].
    eexists _, _. split; [reflexivity |]. split; [intro H; discriminate (f_equal Int64.unsigned H) |].
    split; [reflexivity |]. split; reflexivity. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_trans. { apply ST. apply PTree.gss. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_left.
  { eapply step_ifthenelse with (b := true); [ev |].
    simpl. unfold Int64.ltu. rewrite zlt_false; [reflexivity |].
    match goal with |- ?c >= Int64.unsigned (Int64.repr (Int.unsigned ?w)) =>
      change w with (align8 n); replace c with (128 * 8) by (vm_compute; reflexivity) end.
    pose proof (Int.unsigned_range_2 (align8 n)) as R. change Int.max_unsigned with 4294967295 in R.
    rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia).
    lia. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply ext_call_star with (t := E0) (m' := m') (v := Vptr b Ptrofs.zero)
      (vargs := Vint (align8 n) :: nil);
      [exact SC | exact FC | reflexivity | ev | apply EC; exact O]. }
  eapply star_left. { apply step_skip_seq. }
  apply star_one. assert (CK: call_cont k = k) by (destruct k; simpl in CC; tauto).
  rewrite <- CK at 2. change (call_cont k) with (call_cont (Kseq big k)).
  eapply step_return_1; [ev | reflexivity | reflexivity].
  all: traceEq.
Qed.

(** The offset of [m_cs_sz] in [lean_object]. *)
Lemma cs_offset: forall env rc cs other tag,
  cs <> rc ->
  field_offset env cs (obj_members rc cs other tag) =
  OK (lean_header_word_offset, Bits I32 Unsigned lean_object_m_cs_sz_bit lean_object_m_cs_sz_width).
Proof.
  intros env rc cs other tag A. unfold field_offset, obj_members. simpl.
  destruct (ident_eq cs rc); [congruence|]. destruct (ident_eq cs cs); [|congruence]. reflexivity.
Qed.

(** [st] sets the temporary [id] to the pointer that [a] evaluates to, with no event:
    SimplLocals' [Sset_debug id ty a] at a pointer type [ty] and a pointer-typed [a], with
    and without [-g] ([HelperExports.sset_debug_ptr]). *)
Definition sets_ptr (st: statement) (id: ident) (a: expr) : Prop :=
  forall f k le m b ofs, eval_expr ge empty_env le m a (Vptr b ofs) ->
  star (stepf function_entry2) ge (State f st k empty_env le m) E0
    (State f Sskip k empty_env (PTree.set id (Vptr b ofs) le) m).

(** The branch of [lean_alloc_small_object] for larger sizes (lean.h:515-522) after
    [SimplLocals], where [mem] and [o] are temporaries: [lean_inc_heartbeat(); mem =
    mi_malloc(sz); if (mem == 0) lean_internal_panic_out_of_memory(); o = (lean_object * )mem;
    o->m_cs_sz = sz; return o;].  [st_mem] and [st_o] are the two assignments ([sets_ptr]). *)
Definition alloc_big (sz t3 mem o obj cs hb mim oom: ident) (st_mem st_o: statement)
    : statement :=
  Ssequence (Scall None (Evar hb (Tfunction nil tvoid cc_default)) nil)
    (Ssequence
      (Ssequence
        (Scall (Some t3) (Evar mim (Tfunction (tulong :: nil) (tptr tvoid) cc_default))
          (Etempvar sz tuint :: nil))
        st_mem)
      (Ssequence
        (Sifthenelse (Ebinop Oeq (Etempvar mem (tptr tvoid))
            (Ecast (Econst_int (Int.repr 0) tint) (tptr tvoid)) tint)
          (Scall None (Evar oom (Tfunction nil tvoid cc_default)) nil)
          Sskip)
        (Ssequence st_o
          (Ssequence
            (Sassign (Efield (Ederef (Etempvar o (tobj obj)) (Tstruct obj noattr)) cs tint)
              (Etempvar sz tuint))
            (Sreturn (Some (Etempvar o (tobj obj)))))))).

(** The large branch of [lean_alloc_small_object(n)], at an external [mi_malloc] with the
    outcomes [mi]: the aligned size [align8 n] is above [MI_SMALL_SIZE_MAX] (1024); [mi]
    allows, at the 64-bit size [N = align8 n], the outcome of [contract_mi_malloc]
    (LeanRuntimeHelpers.v) for a header word [w]: a fresh block [b] of [N] bytes at the malloc
    layout whose 32-bit word at offset 4 is [w]; the body then stores [align8 n] into bits 0
    to 15 of that word ([m_cs_sz]) and returns [b].  [alloc_big_out_exists] shows that a
    semantics that meets the record has such an outcome at every such [n] and memory. *)
Definition alloc_big_out (mi: contract) : contract := fun vargs m t v m' =>
  exists n b m1 m2 w m3, vargs = Vint n :: nil /\ t = E0 /\ v = Vptr b Ptrofs.zero /\
  128 * 8 < Int.unsigned (align8 n) /\
  let N := Int64.repr (Int.unsigned (align8 n)) in
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 N)) = (m1, b) /\
  Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 N)) = Some m2 /\
  Mem.store Mint32 m2 b lean_header_word_offset (Vint w) = Some m3 /\
  mi (Vlong N :: nil) m E0 (Vptr b Ptrofs.zero) m3 /\
  Mem.store Mint32 m3 b lean_header_word_offset
    (Vint (Int.bitfield_insert lean_object_m_cs_sz_bit lean_object_m_cs_sz_width w (align8 n)))
    = Some m'.

(** A 32-bit size, as the 64-bit [size_t] and then as the size of a block. *)
Lemma size_of_uint: forall x: int,
  Ptrofs.unsigned (Ptrofs.of_int64 (Int64.repr (Int.unsigned x))) = Int.unsigned x.
Proof.
  intros x. pose proof (Int.unsigned_range_2 x) as R. change Int.max_unsigned with 4294967295 in R.
  unfold Ptrofs.of_int64.
  rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia).
  apply Ptrofs.unsigned_repr. unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize,
    Wordsize_Ptrofs.wordsize. change Archi.ptr64 with true. simpl. lia.
Qed.

(** The large branch: [lean_alloc_small_object(n)] for every [n] whose aligned size
    [align8 n] is above 1024 runs [lean_align(n, 8)], the external [lean_inc_heartbeat], the
    external [mi_malloc] at [align8 n], the test against [NULL] (false: the block is valid at
    offset 0), the store of [m_cs_sz] and the return ([alloc_big_out mi]), given a
    [lean_align] body that meets [align_out], the assignments [st], [st_mem] and [st_o]
    ([sets_l2i], [sets_ptr]), an external [lean_inc_heartbeat] that returns with no event
    and no memory effect ([contract_inc_heartbeat]), an external [mi_malloc] that allows the
    outcomes [mi], and the [lean_object] layout. *)
Theorem alloc_big_meets: forall sz t1 t2 t3 mem o obj rc cs other tag align core hb mim oom
    st st_mem st_o ba ha bh efh bm efm mi,
  sz <> mem -> sz <> o -> sz <> t3 -> sz <> t2 -> sz <> t1 -> mem <> t3 -> o <> mem ->
  o <> t3 -> cs <> rc -> obj_layout obj rc cs other tag ->
  Genv.find_symbol ge align = Some ba -> Genv.find_funct_ptr ge ba = Some (Internal ha) ->
  type_of_function ha = Tfunction (tulong :: tulong :: nil) tulong cc_default ->
  body_meets function_entry2 align_out ha ge ->
  sets_l2i st sz t1 -> sets_ptr st_mem mem (Etempvar t3 (tptr tvoid)) ->
  sets_ptr st_o o (Ecast (Etempvar mem (tptr tvoid)) (tobj obj)) ->
  Genv.find_symbol ge hb = Some bh ->
  Genv.find_funct_ptr ge bh = Some (External efh nil tvoid cc_default) ->
  (forall m, external_call efh ge nil m E0 Vundef m) ->
  Genv.find_symbol ge mim = Some bm ->
  Genv.find_funct_ptr ge bm = Some (External efm (tulong :: nil) (tptr tvoid) cc_default) ->
  (forall vargs m t v m', mi vargs m t v m' -> external_call efm ge vargs m t v m') ->
  body_meets function_entry2 (alloc_big_out mi)
    (alloc_small_fn sz t1 t2 t3 mem o obj align core st
      (alloc_big sz t3 mem o obj cs hb mim oom st_mem st_o)) ge.
Proof.
  intros until mi. intros D1 D2 D3 D4 D5 D6 D7 D8 CR (co & CO & MS) SA FA TA BA ST SM SO
    SH FH EH SMM FM EM vargs m t v m' k
    (n & b & m1 & m2 & w & m3 & -> & -> & -> & BIG & A & S1 & S2 & MI & S3) CC.
  pose proof (size_of_uint (align8 n)) as SZ.
  assert (VP: Mem.valid_pointer m3 b 0 = true).
  { apply Mem.valid_pointer_nonempty_perm.
    eapply Mem.perm_store_1; [exact S2|]. eapply Mem.perm_store_1; [exact S1|].
    eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; [exact A|] | constructor].
    rewrite SZ. change (size_chunk Mptr) with 8. lia. }
  assert (L3: Mem.load Mint32 m3 b lean_header_word_offset = Some (Vint w)).
  { rewrite (Mem.load_store_same _ _ _ _ _ _ S2). reflexivity. }
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    exists (Vint n), (Vint n). split; [apply PTree.gss | reflexivity]. }
  eapply star_left. { apply step_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := align_out) (t := E0) (m' := m)
      (vargs := Vlong (Int64.repr (Int.unsigned n)) :: Vlong (Int64.repr 8) :: nil);
      [exact SA | exact FA | symmetry; exact TA | reflexivity | ev | exact BA | ].
    eexists _, _. split; [reflexivity |]. split; [intro H; discriminate (f_equal Int64.unsigned H) |].
    split; [reflexivity |]. split; reflexivity. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_trans. { apply ST. apply PTree.gss. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_left.
  { eapply step_ifthenelse with (b := false); [ev |].
    simpl. unfold Int64.ltu. rewrite zlt_true; [reflexivity |].
    match goal with |- ?c < Int64.unsigned (Int64.repr (Int.unsigned ?w)) =>
      change w with (align8 n); replace c with (128 * 8) by (vm_compute; reflexivity) end.
    pose proof (Int.unsigned_range_2 (align8 n)) as R. change Int.max_unsigned with 4294967295 in R.
    rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia).
    lia. }
  eapply star_left. { apply step_skip_seq. }
  unfold alloc_big.
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply ext_call_star with (t := E0) (m' := m) (v := Vundef) (vargs := nil);
      [exact SH | exact FH | reflexivity | constructor | apply EH]. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply ext_call_star with (t := E0) (m' := m3) (v := Vptr b Ptrofs.zero)
      (vargs := Vlong (Int64.repr (Int.unsigned (align8 n))) :: nil);
      [exact SMM | exact FM | reflexivity | ev | apply EM; exact MI]. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_trans. { apply SM. ev. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_left.
  { eapply step_ifthenelse with (v1 := Vint Int.zero) (b := false); [|reflexivity].
    eapply eval_Ebinop; [ev | ev |].
    simpl. unfold Cop.sem_cmp, cmp_ptr. simpl. unfold Val.cmplu_bool. simpl.
    change Archi.ptr64 with true. rewrite Ptrofs.unsigned_zero, VP. reflexivity. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans. { apply SO. ev. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply assign_bits_star with (pos := lean_object_m_cs_sz_bit) (width := lean_object_m_cs_sz_width)
      (c := w) (m' := m');
      [ | ev | reflexivity | reflexivity | unfold lean_object_m_cs_sz_bit; lia
      | unfold lean_object_m_cs_sz_width; lia
      | unfold lean_object_m_cs_sz_bit, lean_object_m_cs_sz_width; lia | | ].
    - eapply eval_Efield_struct; [ | reflexivity | exact CO | rewrite MS; apply cs_offset; auto].
      eapply eval_Elvalue. { apply eval_Ederef. ev. } apply deref_loc_copy. reflexivity.
    - exact L3.
    - exact S3. }
  eapply star_left. { apply step_skip_seq. }
  eapply return_star; [ev | reflexivity | exact CC].
  all: traceEq.
Qed.

(** [lean_alloc_small_object(n)] on both branches: the outcomes of [alloc_small_out] (the
    aligned size at most 1024) and of [alloc_big_out mi] (above 1024), given the premises of
    [alloc_small_meets] and [alloc_big_meets]. *)
Corollary alloc_small_object_meets: forall sz t1 t2 t3 mem o obj rc cs other tag align core
    hb mim oom st st_mem st_o ba ha bc ef bh efh bm efm mi,
  sz <> mem -> sz <> o -> sz <> t3 -> sz <> t2 -> sz <> t1 -> mem <> t3 -> o <> mem ->
  o <> t3 -> cs <> rc -> obj_layout obj rc cs other tag ->
  Genv.find_symbol ge align = Some ba -> Genv.find_funct_ptr ge ba = Some (Internal ha) ->
  type_of_function ha = Tfunction (tulong :: tulong :: nil) tulong cc_default ->
  body_meets function_entry2 align_out ha ge ->
  sets_l2i st sz t1 -> sets_ptr st_mem mem (Etempvar t3 (tptr tvoid)) ->
  sets_ptr st_o o (Ecast (Etempvar mem (tptr tvoid)) (tobj obj)) ->
  Genv.find_symbol ge core = Some bc ->
  Genv.find_funct_ptr ge bc = Some (External ef (tuint :: nil) (tobj obj) cc_default) ->
  (forall vargs m t v m', core_out vargs m t v m' -> external_call ef ge vargs m t v m') ->
  Genv.find_symbol ge hb = Some bh ->
  Genv.find_funct_ptr ge bh = Some (External efh nil tvoid cc_default) ->
  (forall m, external_call efh ge nil m E0 Vundef m) ->
  Genv.find_symbol ge mim = Some bm ->
  Genv.find_funct_ptr ge bm = Some (External efm (tulong :: nil) (tptr tvoid) cc_default) ->
  (forall vargs m t v m', mi vargs m t v m' -> external_call efm ge vargs m t v m') ->
  body_meets function_entry2
    (fun vargs m t v m' => alloc_small_out vargs m t v m' \/ alloc_big_out mi vargs m t v m')
    (alloc_small_fn sz t1 t2 t3 mem o obj align core st
      (alloc_big sz t3 mem o obj cs hb mim oom st_mem st_o)) ge.
Proof.
  intros. intros vargs m t v m' k [K|K] CC;
    [eapply alloc_small_meets | eapply alloc_big_meets]; eauto.
Qed.

(** [alloc_big_out] is not empty: at a semantics [sem] that meets the helper record, for
    every [n] whose aligned size is above 1024 and every memory, [contract_mi_malloc] gives
    an outcome of [alloc_big_out] at [sem]'s [mi_malloc]. *)
Lemma alloc_big_out_exists: forall init_run mark_run io_error sem se n m,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  128 * 8 < Int.unsigned (align8 n) ->
  exists v m', alloc_big_out (sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object se)
    (Vint n :: nil) m E0 v m'.
Proof.
  intros init_run mark_run io_error sem se n m R BIG.
  pose proof (size_of_uint (align8 n)) as SZ.
  set (N := Int64.repr (Int.unsigned (align8 n))) in *.
  destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_int64 N))) as [m1 b] eqn:A.
  assert (V: forall ofs chunk, - size_chunk Mptr <= ofs -> ofs + size_chunk chunk <= 1024 ->
            (align_chunk chunk | ofs) -> Mem.valid_access m1 chunk b ofs Writable).
  { intros ofs chunk L H D. apply Mem.valid_access_implies with Freeable; [|constructor].
    eapply Mem.valid_access_alloc_same; [exact A | exact L | rewrite SZ; lia | exact D]. }
  destruct (Mem.valid_access_store m1 Mptr b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_int64 N)))
    as [m2 S1].
  { apply V; [lia | change (size_chunk Mptr) with 8; lia | change (align_chunk Mptr) with 8;
      exists (-1); reflexivity]. }
  destruct (LeanRuntimeHelpers.contract_mi_malloc _ _ _ _ R se N m m1 b m2)
    as (w & m3 & S2 & MI); [rewrite SZ; unfold lean_object_size; lia | exact A | exact S1 |].
  destruct (Mem.valid_access_store m3 Mint32 b lean_header_word_offset
    (Vint (Int.bitfield_insert lean_object_m_cs_sz_bit lean_object_m_cs_sz_width w (align8 n))))
    as [m' S3].
  { eapply Mem.store_valid_access_1; [exact S2|]. eapply Mem.store_valid_access_1; [exact S1|].
    apply V; unfold lean_header_word_offset; change (size_chunk Mptr) with 8; simpl;
      [lia | lia | exists 1; reflexivity]. }
  exists (Vptr b Ptrofs.zero), m'. exists n, b, m1, m2, w, m3. repeat split; auto.
Qed.

(** [lean_alloc_ctor_memory] after [SimplLocals] on x86-64: [sz1 = (unsigned)lean_align(sz,
    8); r = lean_alloc_small_object(sz); if (sz1 > sz) { end = (size_t * )((char * )r +
    sz1); end[-1] = 0; } return r;] (lean.h:532-549, the [LEAN_MIMALLOC] branch).  The
    variables [sz1], [r] and [end] are temporaries; [st1], [st_r] and [st_e] are their
    assignments (SimplLocals' [Sset_debug]; [sets_l2i], [sets_ptr]). *)
Definition ctor_memory_fn (sz sz1 r e t1 t2 obj align aso: ident) (st1 st_r st_e: statement)
    : function := {|
  fn_return := tobj obj; fn_callconv := cc_default; fn_params := (sz, tuint) :: nil;
  fn_vars := nil;
  fn_temps := (sz1, tuint) :: (r, tobj obj) :: (e, tptr tulong) :: (t2, tobj obj) ::
    (t1, tulong) :: nil;
  fn_body := dbg ((sz, tuint) :: nil)
    (Ssequence
      (Ssequence
        (Scall (Some t1) (Evar align (Tfunction (tulong :: tulong :: nil) tulong cc_default))
          (Etempvar sz tuint :: Econst_int (Int.repr 8) tint :: nil))
        st1)
      (Ssequence
        (Ssequence
          (Scall (Some t2) (Evar aso (Tfunction (tuint :: nil) (tobj obj) cc_default))
            (Etempvar sz tuint :: nil))
          st_r)
        (Ssequence
          (Sifthenelse (Ebinop Ogt (Etempvar sz1 tuint) (Etempvar sz tuint) tint)
            (Ssequence st_e
              (Sassign
                (Ederef (Ebinop Oadd (Etempvar e (tptr tulong))
                  (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) (tptr tulong)) tulong)
                (Econst_int (Int.repr 0) tint)))
            Sskip)
          (Sreturn (Some (Etempvar r (tobj obj))))))) |}.

(** The outcomes of [lean_alloc_ctor_memory(n)] given the outcomes [K] of
    [lean_alloc_small_object]: an outcome of [K] at [n] that returns a block [b] at offset 0
    in the memory [m1], then, when the aligned size [align8 n] is above [n], the 64-bit 0
    stored into the last 8 bytes below [align8 n]. *)
Definition ctor_memory_out (K: contract) : contract := fun vargs m t v m' =>
  exists n b m1, vargs = Vint n :: nil /\ t = E0 /\ v = Vptr b Ptrofs.zero /\
  K (Vint n :: nil) m E0 (Vptr b Ptrofs.zero) m1 /\
  if Int.ltu n (align8 n)
  then Mem.store Mint64 m1 b (Int.unsigned (align8 n) - 8) (Vlong Int64.zero) = Some m'
  else m' = m1.

(** Every aligned size is a multiple of 8, also when it wraps modulo [2^32]. *)
Lemma align8_div: forall n, (8 | Int.unsigned (align8 n)).
Proof.
  intros n. pose proof (Int.unsigned_range_2 n) as R. change Int.max_unsigned with 4294967295 in R.
  revert R. unfold align8. generalize (Int.unsigned n) as x. intros x R.
  assert (B: forall y, 0 <= y <= 4294967303 -> Int64.unsigned (Int64.repr y) = y).
  { intros y Y. apply Int64.unsigned_repr. change Int64.max_unsigned with 18446744073709551615.
    lia. }
  pose proof (Z.div_mod x 8 ltac:(lia)) as DM. pose proof (Z.mod_pos_bound x 8 ltac:(lia)) as MB.
  unfold Int64.divu, Int64.modu, Int64.mul, Int64.add, Int64.eq.
  rewrite (B x) by lia. rewrite (B 8) by lia. rewrite (B (x / 8)) by lia.
  rewrite (B (x mod 8)) by lia. rewrite (B (x / 8 * 8)) by lia.
  change (Int64.unsigned Int64.zero) with 0.
  apply Z.mod_divide; [lia|].
  destruct (zeq (x mod 8) 0) as [Z0|Z0]; cbv beta iota;
    [change (Int64.unsigned Int64.zero) with 0 | rewrite (B 8) by lia]; rewrite B by lia;
    rewrite Int.unsigned_repr_eq; change Int.modulus with 4294967296;
    Z.div_mod_to_equations; lia.
Qed.

(** An aligned size above [n] is at least 8. *)
Lemma align8_ge: forall n, Int.ltu n (align8 n) = true -> 8 <= Int.unsigned (align8 n).
Proof.
  intros n LT. unfold Int.ltu in LT. destruct (zlt _ _) as [L|]; [clear LT | discriminate].
  pose proof (Int.unsigned_range n). destruct (align8_div n) as [q Q]. lia.
Qed.

(** The address [end - 1] of [lean_alloc_ctor_memory], at an aligned size [a] of at least
    8: offset [a - 8] of the block. *)
Lemma last_word_offset: forall a: int, 8 <= Int.unsigned a ->
  Ptrofs.unsigned (Ptrofs.add (Ptrofs.add Ptrofs.zero
      (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_intu a)))
    (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.neg Int.one)))) = Int.unsigned a - 8.
Proof.
  intros a A. pose proof (Int.unsigned_range_2 a) as R. change Int.max_unsigned with 4294967295 in R.
  unfold Ptrofs.of_intu, Ptrofs.of_ints. change (Int.signed (Int.neg Int.one)) with (-1).
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite (Ptrofs.mul_commut Ptrofs.one), Ptrofs.mul_one.
  unfold Ptrofs.of_int. rewrite elem_addr, Ptrofs.add_zero_l.
  apply Ptrofs.unsigned_repr. unfold Ptrofs.max_unsigned, Ptrofs.modulus, Ptrofs.wordsize,
    Wordsize_Ptrofs.wordsize. change Archi.ptr64 with true. simpl. lia.
Qed.

(** [lean_alloc_ctor_memory(n)] for every [n]: the body calls [lean_align(n, 8)], then
    [lean_alloc_small_object(n)], and when the aligned size is above [n] stores 0 into the
    last 8 bytes of the block, and returns it ([ctor_memory_out K]), given a [lean_align]
    body that meets [align_out], a [lean_alloc_small_object] body that meets [K] (for
    example [alloc_small_object_meets]) and the assignments [st1], [st_r] and [st_e]
    ([sets_l2i], [sets_ptr]). *)
Theorem ctor_memory_meets: forall sz sz1 r e t1 t2 obj align aso st1 st_r st_e ba ha bs hs K,
  sz <> sz1 -> sz <> r -> sz <> e -> sz <> t1 -> sz <> t2 -> sz1 <> r -> sz1 <> t2 -> r <> e ->
  Genv.find_symbol ge align = Some ba -> Genv.find_funct_ptr ge ba = Some (Internal ha) ->
  type_of_function ha = Tfunction (tulong :: tulong :: nil) tulong cc_default ->
  body_meets function_entry2 align_out ha ge ->
  Genv.find_symbol ge aso = Some bs -> Genv.find_funct_ptr ge bs = Some (Internal hs) ->
  type_of_function hs = Tfunction (tuint :: nil) (tobj obj) cc_default ->
  body_meets function_entry2 K hs ge ->
  sets_l2i st1 sz1 t1 -> sets_ptr st_r r (Etempvar t2 (tobj obj)) ->
  sets_ptr st_e e (Ecast (Ebinop Oadd (Ecast (Etempvar r (tobj obj)) (tptr tschar))
    (Etempvar sz1 tuint) (tptr tschar)) (tptr tulong)) ->
  body_meets function_entry2 (ctor_memory_out K)
    (ctor_memory_fn sz sz1 r e t1 t2 obj align aso st1 st_r st_e) ge.
Proof.
  intros until K. intros D1 D2 D3 D4 D5 D6 D7 D8 SA FA TA BA SS FS TS BS S1 SR SE
    vargs m t v m' k (n & b & m1 & -> & -> & -> & KO & ST2) CC.
  eapply star_left. { entry_tac. }
  eapply star_trans. { apply DBG. intros id ty [H|[]]. inv H.
    exists (Vint n), (Vint n). split; [apply PTree.gss | reflexivity]. }
  eapply star_left. { apply step_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := align_out) (t := E0) (m' := m)
      (vargs := Vlong (Int64.repr (Int.unsigned n)) :: Vlong (Int64.repr 8) :: nil);
      [exact SA | exact FA | symmetry; exact TA | reflexivity | ev | exact BA | ].
    eexists _, _. split; [reflexivity |]. split; [intro H; discriminate (f_equal Int64.unsigned H) |].
    split; [reflexivity |]. split; reflexivity. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_trans. { apply S1. apply PTree.gss. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_left. { apply step_seq. }
  eapply star_trans.
  { eapply call_star with (K := K) (t := E0) (m' := m1) (vargs := Vint n :: nil);
      [exact SS | exact FS | symmetry; exact TS | reflexivity | ev | exact BS | exact KO]. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_trans. { apply SR. ev. }
  eapply star_left. { apply step_skip_seq. }
  eapply star_left. { apply step_seq. }
  destruct (Int.ltu n (align8 n)) eqn:LT.
  { pose proof (align8_ge n LT) as G.
    eapply star_left.
    { eapply step_ifthenelse with (b := true); [ev |].
      match goal with |- context [Int.repr (Int64.unsigned ?w)] =>
        change (Int.repr (Int64.unsigned w)) with (align8 n) end.
      simpl. unfold Int.cmpu. rewrite LT. reflexivity. }
    eapply star_left. { apply step_seq. }
    eapply star_trans. { apply SE. ev. }
    eapply star_left. { apply step_skip_seq. }
    eapply star_left.
    { eapply step_assign.
      - apply eval_Ederef. eapply eval_Ebinop; [ev | eapply eval_Eunop; [ev | reflexivity] |].
        reflexivity.
      - ev.
      - reflexivity.
      - eapply assign_loc_value; [reflexivity |].
        match goal with |- Mem.storev _ _ (Vptr _ ?o) _ = _ =>
          change o with (Ptrofs.add (Ptrofs.add Ptrofs.zero
            (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_intu (align8 n))))
            (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.neg Int.one)))) end.
        unfold Mem.storev. cbv beta iota. rewrite last_word_offset by exact G.
        rewrite zle_true; [exact ST2|]. pose proof (Int.unsigned_range_2 (align8 n)) as R.
        change Int.max_unsigned with 4294967295 in R. change (size_chunk Mint64) with 8.
        change Ptrofs.modulus with 18446744073709551616. lia. }
    eapply star_left. { apply step_skip_seq. }
    eapply return_star; [ev | reflexivity | exact CC].
    all: traceEq. }
  { subst m'. eapply star_left.
    { eapply step_ifthenelse with (b := false); [ev |].
      match goal with |- context [Int.repr (Int64.unsigned ?w)] =>
        change (Int.repr (Int64.unsigned w)) with (align8 n) end.
      simpl. unfold Int.cmpu. rewrite LT. reflexivity. }
    eapply star_left. { apply step_skip_seq. }
    eapply return_star; [ev | reflexivity | exact CC].
    all: traceEq. }
  all: traceEq.
Qed.

(** [ctor_memory_out] is not empty: at a semantics [sem] that meets the helper record, for
    every [n] whose aligned size is above 1024 and every memory, the outcome of
    [alloc_big_out_exists] at [sem]'s [mi_malloc], an outcome of the [K] of
    [alloc_small_object_meets], extends to an outcome of [ctor_memory_out K]: the 8-byte
    store at [align8 n - 8] is inside the block and aligned ([align8_div]). *)
Lemma ctor_memory_out_exists: forall init_run mark_run io_error sem se n m,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error sem ->
  128 * 8 < Int.unsigned (align8 n) ->
  exists v m', ctor_memory_out (fun vargs m t v m' => alloc_small_out vargs m t v m' \/
      alloc_big_out (sem "mi_malloc"%string LeanRuntimeHelpers.sig_alloc_object se)
        vargs m t v m')
    (Vint n :: nil) m E0 v m'.
Proof.
  intros init_run mark_run io_error sem se n m R BIG.
  destruct (alloc_big_out_exists _ _ _ _ se n m R BIG) as (v & m1 & K).
  pose proof K as (n' & b & m1a & m2 & w & m3 & E & _ & V & _ & A & S1 & S2 & _ & S3).
  injection E as <-. subst v.
  destruct (Int.ltu n (align8 n)) eqn:LT.
  - destruct (Mem.valid_access_store m1 Mint64 b (Int.unsigned (align8 n) - 8)
      (Vlong Int64.zero)) as [m' S].
    { eapply Mem.store_valid_access_1; [exact S3|]. eapply Mem.store_valid_access_1; [exact S2|].
      eapply Mem.store_valid_access_1; [exact S1|].
      apply Mem.valid_access_implies with Freeable; [|constructor].
      eapply Mem.valid_access_alloc_same; [exact A | change (size_chunk Mptr) with 8; lia
        | rewrite size_of_uint; change (size_chunk Mint64) with 8; lia |].
      change (align_chunk Mint64) with 8.
      apply Z.divide_sub_r; [apply align8_div | apply Z.divide_refl]. }
    exists (Vptr b Ptrofs.zero), m'. exists n, b, m1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [right; exact K|]. rewrite LT. exact S.
  - exists (Vptr b Ptrofs.zero), m1. exists n, b, m1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [right; exact K|]. rewrite LT. reflexivity.
Qed.


End BODIES.

(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * A nonempty table of contracts at a real program, [route_K]'s premise discharged

  The program is ccomp's export of WrapOfWrap.c (helper_exports.sh's [ExportWrapOfWrap.prog]:
  WrapOf.c's [wrap] and [wrapOf] with lean.h's helpers and the [main] of
  audit/bridge/frontend/wrap-main.py, [lean_unbox (lean_ctor_get (wrapOf 7, 0))]), after
  SimplLocals ([E2]).  Its [main] calls five helpers, each with a body in the export:
  [lean_box_uint32], [lean_alloc_ctor] and [lean_ctor_set] (through [wrapOf] and [wrap]),
  [lean_ctor_get] and [lean_unbox].  (ToneOfWrap's [main] calls no helper; its helpers are
  called only from the module initializer.)
  - [wrapof_h]: the five entries, each with the contract its body meets in HelperBodies.v or
    HelperAlloc.v ([box_uint32_out], [alloc_init_sem ctor_spec], [ctor_set_out],
    [ctor_get_out], [unbox_out]); the table is [SemK.kt_of wrapof_h].
  - [wrapof_table]: [SemK.ext_table E2 wrapof_h] replaces all five, so
    [q := CallsAdmitted.ext_prog (SemK.ext_table E2 wrapof_h) E2] is the export after
    SimplLocals with the five helpers as the externals [EF_external "<name>" sg] at their
    types (and, by [CallsAdmitted.simpl_ext_prog], SimplLocals' output of the export with those
    externals).
  - [wrapof_internalized_K]: [SemK.internalized_K function_entry2 (SemK.kt_of wrapof_h) q E2],
    by [SemK.table_internalized_K]: the bodies' facts are HelperBodies.v's
    [box_uint32_meets], [ctor_set_meets], [ctor_get_meets] and [unbox_meets] (with
    [box_meets], [obj_cptr_meets] and [to_ctor_meets] at their callees) at CheckWrapOfWrap's
    equations, and CtorWrapOfWrap.alloc_ctor_export; the distinct names and that no external
    of [E2] is named in the table by evaluation.  Premise: the helper record
    [LeanRuntimeHelpers.LeanRuntimeHelperContracts] at [external_functions_sem], which
    CtorWrapOfWrap.alloc_ctor_export takes for the true externals [mi_malloc],
    [lean_alloc_small_object_core] and [lean_inc_heartbeat] that [lean_alloc_ctor]'s body
    calls.  No runtime record [LeanRuntimeContracts], no [calls_admitted], no
    [extcall_properties].  [wrapof_internalized_on]: the same under the three
    fields with [mi_malloc] only at the sizes [HelperCtor.mi_malloc_size_ok] accepts
    ([HelperCtor.alloc_ctor_externals_on], K48; CtorWrapOfWrap.alloc_ctor_export_on);
    [wrapof_internalized_ext] under the unrestricted three fields
    [HelperCtor.alloc_ctor_externals] (K38) is its corollary by [alloc_ctor_externals_on_of],
    and [wrapof_internalized_K] is that one's by [alloc_ctor_externals_of].
  - [wrapof_route_K]: [SemK.route_K] there: the assembly of every compilation of the export
    simulates [SemK.sem_K (SemK.kt_of wrapof_h) function_entry2 q].
  - [wrapof_simpl_K]: step (b) of item 3 at the table, [SemKSimpl.simpl_K (SemK.kt_of
    wrapof_h)] (every Clight program), from [SemKSimpl.simpl_K_inject] and [wrapof_inject]:
    each of the five contracts injects ([SemKSimpl.k_inject]); [box_uint32_out] and
    [unbox_out] by [k_inject_pure], [ctor_get_out] and [ctor_set_out] by CompCert's
    [Mem.loadv_inject] and [Mem.storev_mapped_inject], [lean_alloc_ctor]'s field by
    [LeanRuntimeContracts.ctor_alloc_ok] ([ec_mem_inject], proved).
  - [found_defmap]: a function found at its symbol is the program's definition there (every
    program).
  Scope: one program (ccomp's export of WrapOfWrap.c), every compilation of it;
  [wrapof_simpl_K]: one table, every program; [k_inject_pure], [inj_cons], [inj_ptr]: every
  contract and value. *)

From compcert Require Import Coqlib Maps Errors AST Integers Values Memory Globalenvs Events Smallstep Ctypes Clight.
From compcert Require Import Clightdefs.
From compcert Require SimplLocals Asm Compiler.
Require Import Bridge.Internalize Bridge.HelperBodies Bridge.HelperCtor.
Require Bridge.SemK Bridge.SemKSimpl Bridge.CallsAdmitted Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require Import HelperExports.HelperExports HelperExports.ExportWrapOfWrap HelperExports.CheckWrapOfWrap.
Require HelperExports.CtorWrapOfWrap.
Local Open Scope string_scope.

(** A function found at its symbol ([HelperCtor.found]) is the program's definition there.
    Every program. *)
Lemma found_defmap (p: program) id fd :
  found (globalenv p) id fd -> (prog_defmap p) ! id = Some (Gfun fd).
Proof.
  intros (b & S & P). apply Genv.find_def_symbol. exists b. split; [exact S|].
  apply Genv.find_funct_ptr_iff. exact P.
Qed.

(** The five helpers that [main] calls, by identifier and external name, with the contracts
    their bodies meet.  [lean_alloc_ctor]'s field does not depend on the symbol environment
    ([HelperCtor.alloc_init_se]); the table fixes the export's. *)
Definition wrapof_h : list (ident * string * contract) :=
  (_lean_box_uint32, "lean_box_uint32", box_uint32_out) ::
  (_lean_alloc_ctor, "lean_alloc_ctor",
    LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec (Clight.globalenv prog)) ::
  (_lean_ctor_set, "lean_ctor_set", ctor_set_out) ::
  (_lean_ctor_get, "lean_ctor_get", ctor_get_out) ::
  (_lean_unbox, "lean_unbox", unbox_out) :: nil.

(** The table replaces the five helpers of the export after SimplLocals: [q] has five
    externals more than [E2].  One program. *)
Lemma wrapof_table: forall E2, SimplLocals.transf_program prog = OK E2 ->
  map fst (SemK.ext_table E2 wrapof_h) =
    _lean_box_uint32 :: _lean_alloc_ctor :: _lean_ctor_set :: _lean_ctor_get :: _lean_unbox :: nil.
Proof.
  intros E2 T.
  unfold wrapof_h. cbn [SemK.ext_table].
  rewrite (found_defmap _ _ _ (found_simpl _ _ _ _ T export_lean_box_uint32 _lean_box_uint32 ltac:(found_src))),
    (found_defmap _ _ _ (found_simpl _ _ _ _ T export_lean_alloc_ctor _lean_alloc_ctor ltac:(found_src))),
    (found_defmap _ _ _ (found_simpl _ _ _ _ T export_lean_ctor_set _lean_ctor_set ltac:(found_src))),
    (found_defmap _ _ _ (found_simpl _ _ _ _ T export_lean_ctor_get _lean_ctor_get ltac:(found_src))),
    (found_defmap _ _ _ (found_simpl _ _ _ _ T export_lean_unbox _lean_unbox ltac:(found_src))).
  reflexivity.
Qed.

(** THE INSTANCE: ccomp's export of WrapOfWrap.c with the five helpers as externals is
    internalized into the export after SimplLocals at the table [SemK.kt_of wrapof_h], at
    [function_entry2].  Premise: the three true externals of [lean_alloc_ctor]'s body at
    [external_functions_sem] with [mi_malloc] only at the sizes [mi_malloc_size_ok] accepts
    (HelperCtor.v's [alloc_ctor_externals_on], K48; CtorWrapOfWrap's [alloc_ctor_export_on]).
    One program. *)
Theorem wrapof_internalized_on: forall E2, SimplLocals.transf_program prog = OK E2 ->
  alloc_ctor_externals_on external_functions_sem ->
  SemK.internalized_K function_entry2 (SemK.kt_of wrapof_h)
    (CallsAdmitted.ext_prog (SemK.ext_table E2 wrapof_h) E2) E2.
Proof.
  intros E2 T R3.
  assert (C: proj_sumbool (list_norepet_dec ident_eq (prog_defs_names E2)) &&
    SemK.kt_none (SemK.kt_of wrapof_h) (prog_defs E2) = true).
  { clear - T. vm_compute in T. injection T as <-.
    first [vm_compute; reflexivity
      | match goal with |- context [?d tt] => destruct (d tt); vm_compute; reflexivity end]. }
  apply andb_prop in C. destruct C as [NR KN].
  pose proof (found_simpl _ _ _ _ T export_lean_box_uint32 _lean_box_uint32 ltac:(found_src)) as F_bu.
  pose proof (found_simpl _ _ _ _ T export_lean_box _lean_box ltac:(found_src)) as F_b.
  pose proof (found_simpl _ _ _ _ T export_lean_ctor_set _lean_ctor_set ltac:(found_src)) as F_cs.
  pose proof (found_simpl _ _ _ _ T export_lean_ctor_get _lean_ctor_get ltac:(found_src)) as F_cg.
  pose proof (found_simpl _ _ _ _ T export_lean_ctor_obj_cptr _lean_ctor_obj_cptr ltac:(found_src)) as F_oc.
  pose proof (found_simpl _ _ _ _ T export_lean_to_ctor _lean_to_ctor ltac:(found_src)) as F_tc.
  pose proof (found_simpl _ _ _ _ T export_lean_unbox _lean_unbox ltac:(found_src)) as F_ub.
  destruct (CtorWrapOfWrap.alloc_ctor_export_on E2 T R3) as (fa & F_ac & BMa).
  (* [lean_ctor_obj_cptr], the callee of [lean_ctor_set] and [lean_ctor_get]. *)
  assert (OC: body_meets function_entry2 objs_out
    (obj_cptr_fn SimplLocals.add_debug_params _o _t'1 __884 __891 _m_objs _lean_to_ctor) (globalenv E2)).
  { destruct F_tc as (btc & Stc & Ptc).
    apply (obj_cptr_meets _ _ (debug_ok_simpl _) _ _ _ _ _m_header _ _ btc
      (to_ctor_fn SimplLocals.add_debug_params _o __884 __891));
      [discriminate | discriminate | | exact Stc | exact Ptc | reflexivity
      | exact (to_ctor_meets _ _ (debug_ok_simpl _) _ _ _)].
    unfold ctor_layout. rewrite (cenv_simpl _ _ T). exact export_ctor_layout. }
  apply SemK.table_internalized_K; [| | |exact KN].
  - destruct (list_norepet_dec ident_eq (prog_defs_names E2)); [assumption | discriminate NR].
  - unfold wrapof_h. cbn [map fst snd]. repeat constructor; cbn [In]; intuition discriminate.
  - intros id n K f IN DM.
    (* [pair_equal_spec], not [injection]: [injection] runs [simpl] on the contract
       [alloc_init_sem ctor_spec (globalenv prog)], which would compute the export's
       global environment. *)
    destruct IN as [E|[E|[E|[E|[E|[]]]]]];
      apply pair_equal_spec in E; destruct E as [E EK]; apply pair_equal_spec in E;
      destruct E as [Ei En]; subst id n K.
    + rewrite (found_defmap _ _ _ F_bu) in DM. injection DM as <-.
      destruct F_b as (bb & Sb & Pb).
      apply (box_uint32_meets _ _ (debug_ok_simpl _) _ _ _ _ _ _ _ _ _ bb
        (box_fn SimplLocals.add_debug_params _n __884));
        [discriminate | discriminate | discriminate | exact Sb | exact Pb | reflexivity
        | exact (box_meets _ _ (debug_ok_simpl _) _ _)].
    + rewrite (found_defmap _ _ _ F_ac) in DM. injection DM as <-. exact (BMa _).
    + rewrite (found_defmap _ _ _ F_cs) in DM. injection DM as <-.
      destruct F_oc as (boc & Soc & Poc).
      apply (ctor_set_meets _ _ (debug_ok_simpl _) _ _ _ _ _ _ boc
        (obj_cptr_fn SimplLocals.add_debug_params _o _t'1 __884 __891 _m_objs _lean_to_ctor));
        [discriminate | discriminate | discriminate | discriminate | discriminate | discriminate
        | exact Soc | exact Poc | reflexivity | exact OC].
    + rewrite (found_defmap _ _ _ F_cg) in DM. injection DM as <-.
      destruct F_oc as (boc & Soc & Poc).
      apply (ctor_get_meets _ _ (debug_ok_simpl _) _ _ _ _ _ boc
        (obj_cptr_fn SimplLocals.add_debug_params _o _t'1 __884 __891 _m_objs _lean_to_ctor));
        [discriminate | discriminate | discriminate | exact Soc | exact Poc | reflexivity | exact OC].
    + rewrite (found_defmap _ _ _ F_ub) in DM. injection DM as <-.
      exact (unbox_meets _ _ (debug_ok_simpl _) _ _).
Qed.

(** [wrapof_internalized_on] under the three true externals of [lean_alloc_ctor]'s body at
    [external_functions_sem] (HelperCtor.v's [alloc_ctor_externals], K38, three fields of the
    helper record; [alloc_ctor_externals_on_of]).  One program. *)
Theorem wrapof_internalized_ext: forall E2, SimplLocals.transf_program prog = OK E2 ->
  alloc_ctor_externals external_functions_sem ->
  SemK.internalized_K function_entry2 (SemK.kt_of wrapof_h)
    (CallsAdmitted.ext_prog (SemK.ext_table E2 wrapof_h) E2) E2.
Proof. intros E2 T R3. exact (wrapof_internalized_on E2 T (alloc_ctor_externals_on_of _ R3)). Qed.

(** [wrapof_internalized_ext] under the helper record at [external_functions_sem]
    ([alloc_ctor_externals_of]).  One program. *)
Theorem wrapof_internalized_K: forall E2, SimplLocals.transf_program prog = OK E2 ->
  forall init_run mark_run io_error,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  SemK.internalized_K function_entry2 (SemK.kt_of wrapof_h)
    (CallsAdmitted.ext_prog (SemK.ext_table E2 wrapof_h) E2) E2.
Proof.
  intros E2 T init_run mark_run io_error Rh.
  exact (wrapof_internalized_ext E2 T (alloc_ctor_externals_of _ _ _ _ Rh)).
Qed.

(** [route_K] AT THE INSTANCE: the assembly of every compilation of ccomp's export of
    WrapOfWrap.c simulates the export after SimplLocals with the five helpers as externals,
    in the table's contracts at [function_entry2] ([SemK.sem_K]).  Premise: the helper record
    at [external_functions_sem]; no runtime record.  One program.  Not a completed route from
    the Lean run to the assembly until item 3 (the Lean run to [sem_K], compose/SemKLean.v:
    step (b) [SemKSimpl.simpl_K], proved at this table below ([wrapof_simpl_K]), and step (c)
    [SemKLean.lean_ccomp_K], open) is Qed; [SemKLean.wrapof_export_behaves_K] is the
    composition with (c) as a premise. *)
Corollary wrapof_route_K: forall E2, SimplLocals.transf_program prog = OK E2 ->
  forall init_run mark_run io_error,
  LeanRuntimeHelpers.LeanRuntimeHelperContracts init_run mark_run io_error external_functions_sem ->
  forall asm, Compiler.transf_clight_program prog = OK asm ->
  forward_simulation
    (SemK.sem_K (SemK.kt_of wrapof_h) function_entry2
      (CallsAdmitted.ext_prog (SemK.ext_table E2 wrapof_h) E2))
    (Asm.semantics asm).
Proof.
  intros E2 T init_run mark_run io_error Rh asm C.
  exact (SemK.route_K _ prog E2 _ asm T (wrapof_internalized_K E2 T init_run mark_run io_error Rh) C).
Qed.

(** ** Step (b) at the table: the five contracts inject *)

(** The injection of a nonempty list of arguments. *)
Lemma inj_cons f a l l' : Val.inject_list f (a :: l) l' ->
  exists a' l2, l' = a' :: l2 /\ Val.inject f a a' /\ Val.inject_list f l l2.
Proof. intros H. inv H. eauto. Qed.

(** The injection of a pointer. *)
Lemma inj_ptr f b ofs v : Val.inject f (Vptr b ofs) v ->
  exists b2 d, f b = Some (b2, d) /\ v = Vptr b2 (Ptrofs.add ofs (Ptrofs.repr d)).
Proof. intros H. inv H. eauto. Qed.

(** A contract injects ([SemKSimpl.k_inject]) if it changes no memory, its arguments and
    result are numeric and it holds at every memory with the same arguments, trace and
    result.  Every such contract. *)
Lemma k_inject_pure (K: contract) :
  (forall vargs m t v m', K vargs m t v m' ->
    Forall LeanRuntimeContracts.numeric vargs /\ LeanRuntimeContracts.numeric v /\ m' = m /\
    forall m1, K vargs m1 t v m1) ->
  SemKSimpl.k_inject K.
Proof.
  intros H vargs m1 t vres m2 f m1' vargs' KS MI VI.
  destruct (H _ _ _ _ _ KS) as (NA & NV & -> & ANY).
  rewrite (LeanRuntimeContracts.numeric_inject_list f _ _ NA VI).
  exists f, vres, m1'. split; [exact (ANY m1')|].
  split; [exact (LeanRuntimeContracts.numeric_inject_self f _ NV)|]. split; [exact MI|].
  split; [apply Mem.unchanged_on_refl|]. split; [apply Mem.unchanged_on_refl|].
  split; [apply inject_incr_refl | intros b1 b2 d E1 E2; congruence].
Qed.

Lemma box_uint32_inject: SemKSimpl.k_inject box_uint32_out.
Proof.
  apply k_inject_pure. intros vargs m t v m' (n & -> & -> & -> & ->).
  split; [constructor; [exact I | constructor]|]. split; [exact I|]. split; [reflexivity|].
  intros m1. exists n. repeat split.
Qed.

Lemma unbox_inject: SemKSimpl.k_inject unbox_out.
Proof.
  apply k_inject_pure. intros vargs m t v m' (n & -> & -> & -> & ->).
  split; [constructor; [exact I | constructor]|]. split; [exact I|]. split; [reflexivity|].
  intros m1. exists n. repeat split.
Qed.

(** [ctor_get_out] injects: the load through the injected pointer ([Mem.loadv_inject]). *)
Lemma ctor_get_inject: SemKSimpl.k_inject ctor_get_out.
Proof.
  intros vargs m1 t vres m2 f m1' vargs' (b & ofs & i & -> & L & PV & -> & ->) MI VI.
  destruct (inj_cons _ _ _ _ VI) as (p2 & l2 & -> & IP & V2).
  destruct (inj_cons _ _ _ _ V2) as (i2 & l3 & -> & II & V3).
  inv V3. inv II. destruct (inj_ptr _ _ _ _ IP) as (b2 & d & FB & ->).
  set (o := LeanRuntimeContracts.field_offset i) in *.
  assert (A: Val.inject f (Vptr b (Ptrofs.add ofs o)) (Vptr b2 (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr d)) o))).
  { econstructor; [exact FB|]. rewrite !Ptrofs.add_assoc. f_equal. apply Ptrofs.add_commut. }
  destruct (Mem.loadv_inject _ _ _ _ _ _ _ MI L A) as (v2 & L2 & VJ).
  exists f, v2, m1'. split.
  - exists b2, (Ptrofs.add ofs (Ptrofs.repr d)), i. split; [reflexivity|]. split; [exact L2|].
    split; [|split; reflexivity].
    destruct vres; cbn in PV; try contradiction; inv VJ; exact I.
  - split; [exact VJ|]. split; [exact MI|].
    split; [apply Mem.unchanged_on_refl|]. split; [apply Mem.unchanged_on_refl|].
    split; [apply inject_incr_refl | intros b1 b3 d1 E1 E3; congruence].
Qed.

(** [ctor_set_out] injects: the store through the injected pointer
    ([Mem.storev_mapped_inject]); the source's unmapped and the target's out-of-reach
    locations are not written. *)
Lemma ctor_set_inject: SemKSimpl.k_inject ctor_set_out.
Proof.
  intros vargs m1 t vres m2 f m1' vargs' (b & ofs & i & x & -> & PX & ST & -> & ->) MI VI.
  destruct (inj_cons _ _ _ _ VI) as (p2 & l2 & -> & IP & V2).
  destruct (inj_cons _ _ _ _ V2) as (i2 & l3 & -> & II & V3).
  destruct (inj_cons _ _ _ _ V3) as (x2 & l4 & -> & IX & V4).
  inv V4. inv II. destruct (inj_ptr _ _ _ _ IP) as (b2 & d & FB & ->).
  set (o := LeanRuntimeContracts.field_offset i) in *.
  assert (E: Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr d)) o = Ptrofs.add (Ptrofs.add ofs o) (Ptrofs.repr d)).
  { rewrite !Ptrofs.add_assoc. f_equal. apply Ptrofs.add_commut. }
  assert (A: Val.inject f (Vptr b (Ptrofs.add ofs o)) (Vptr b2 (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr d)) o))).
  { econstructor; [exact FB | exact E]. }
  destruct (Mem.storev_mapped_inject _ _ _ _ _ _ _ _ _ MI ST A IX) as (m2' & ST2 & MI2).
  destruct (Mem.store_valid_access_3 _ _ _ _ _ _ (Mem.storev_store _ _ _ _ _ _ ST)) as [RP _].
  assert (R0: Ptrofs.unsigned (Ptrofs.add ofs o) <= Ptrofs.unsigned (Ptrofs.add ofs o) <
      Ptrofs.unsigned (Ptrofs.add ofs o) + size_chunk Mptr) by (generalize (size_chunk_pos Mptr); lia).
  pose proof (Mem.address_inject _ _ _ _ _ _ _ _ MI (RP _ R0) FB) as EQ.
  exists f, Vundef, m2'. split.
  - exists b2, (Ptrofs.add ofs (Ptrofs.repr d)), i, x2. split; [reflexivity|].
    split; [destruct x; cbn in PX; try contradiction; inv IX; exact I|].
    split; [exact ST2 | split; reflexivity].
  - split; [constructor|]. split; [exact MI2|]. split.
    + eapply Mem.storev_unchanged_on; [exact ST|]. intros k _ U. unfold loc_unmapped in U. congruence.
    + split; [|split; [apply inject_incr_refl | intros b1 b3 d1 E1 E3; congruence]].
      eapply Mem.storev_unchanged_on; [exact ST2|]. intros k RK OR. rewrite E, EQ in RK.
      apply (OR b d FB). apply Mem.perm_cur_max. apply Mem.perm_implies with Writable; [|constructor].
      apply RP. lia.
Qed.

(** [lean_alloc_ctor]'s field injects: [ec_mem_inject] of [LeanRuntimeContracts.ctor_alloc_ok]
    (proved, at [sig_alloc_ctor]), whose semantics does not depend on the symbol environment
    ([HelperCtor.alloc_init_se]). *)
Lemma alloc_ctor_inject: SemKSimpl.k_inject
  (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec (Clight.globalenv prog)).
Proof.
  exact (SemKSimpl.k_inject_of (LeanRuntimeContracts.alloc_init_sem LeanRuntimeContracts.ctor_spec)
    LeanRuntimeContracts.sig_alloc_ctor (Clight.globalenv prog)
    (LeanRuntimeContracts.ctor_alloc_ok LeanRuntimeContracts.sig_alloc_ctor eq_refl)
    (alloc_init_se LeanRuntimeContracts.ctor_spec)).
Qed.

(** Every contract of [KT] injects ([SemKSimpl.k_inject]): the table property behind
    [wrapof_inject].  A definition. *)
Definition kt_inject (KT: SemK.ktable) : Prop :=
  forall ef K, KT ef = Some K -> SemKSimpl.k_inject K.

(** A property [P] of every contract of the list [h] holds at every contract [SemK.kt_of h]
    gives.  Every property and every list. *)
Lemma kt_of_forall (P: contract -> Prop) (h: list (ident * string * contract)) :
  Forall (fun e => P (snd e)) h -> forall ef K, SemK.kt_of h ef = Some K -> P K.
Proof.
  intros F ef K. unfold SemK.kt_of. destruct ef; cbn [SemK.kt_find]; try (intros E; discriminate E).
  induction F as [| x h' PK _ IH]; cbn [SemK.kt_find]; [intros E; discriminate E |].
  destruct x as [[i n'] K']. cbn [SemK.kt_find].
  destruct (String.string_dec _ _); [intros E; injection E as E'; rewrite <- E'; exact PK | exact IH].
Qed.

(** A list whose contracts all inject gives a table whose contracts all inject.  Every
    list. *)
Corollary kt_of_inject (h: list (ident * string * contract)) :
  Forall (fun e => SemKSimpl.k_inject (snd e)) h -> kt_inject (SemK.kt_of h).
Proof. intros F. exact (kt_of_forall SemKSimpl.k_inject h F). Qed.

(** A contract [SemK.kt_of h] gives stays the one [SemK.kt_of (h ++ h')] gives: the first
    entry of a name wins.  Every two lists. *)
Lemma kt_of_app_some (h h': list (ident * string * contract)) ef K :
  SemK.kt_of h ef = Some K -> SemK.kt_of (h ++ h') ef = Some K.
Proof.
  unfold SemK.kt_of. destruct ef; cbn [SemK.kt_find]; try (intros E; discriminate E).
  induction h as [| [[i n'] K'] h IH]; cbn [SemK.kt_find app]; [intros E; discriminate E |].
  destruct (String.string_dec _ _); [exact (fun E => E) | exact IH].
Qed.

(** The five contracts of [wrapof_h] inject.  One list. *)
Lemma wrapof_inject_entries : Forall (fun e => SemKSimpl.k_inject (snd e)) wrapof_h.
Proof.
  unfold wrapof_h.
  apply Forall_cons; [exact box_uint32_inject |]. apply Forall_cons; [exact alloc_ctor_inject |].
  apply Forall_cons; [exact ctor_set_inject |]. apply Forall_cons; [exact ctor_get_inject |].
  apply Forall_cons; [exact unbox_inject |]. apply Forall_nil.
Qed.

(** Every contract of the table injects.  One table: [kt_of_inject] at
    [wrapof_inject_entries].  ([kt_of_forall] reads [K] off [Some _ = Some K] at variables:
    [injection] at the table's own equation would run [simpl] on
    [alloc_init_sem ctor_spec (globalenv prog)] and compute the export's global environment.) *)
Lemma wrapof_inject: forall ef K, SemK.kt_of wrapof_h ef = Some K -> SemKSimpl.k_inject K.
Proof. exact (kt_of_inject wrapof_h wrapof_inject_entries). Qed.

(** A SECOND TABLE: [wrapof_h] and [lean_box] with [box_out], the contract its body meets
    ([HelperBodies.box_meets]).  Its domain has six names, so it is not [wrapof_h]'s table;
    [SemKExport.field_export_runs_hb_nv] is the field-entry result at it. *)
Definition wrapof_hb : list (ident * string * contract) :=
  wrapof_h ++ (ExportWrapOfWrap._lean_box, "lean_box", HelperBodies.box_out) :: nil.

Lemma box_inject: SemKSimpl.k_inject HelperBodies.box_out.
Proof.
  apply k_inject_pure. intros vargs m t v m' (n & -> & -> & -> & ->).
  split; [constructor; [exact I | constructor]|]. split; [exact I|]. split; [reflexivity|].
  intros m1. exists n. repeat split.
Qed.

(** Every contract of the second table injects.  One table. *)
Lemma wrapof_hb_inject: kt_inject (SemK.kt_of wrapof_hb).
Proof.
  apply kt_of_inject. unfold wrapof_hb. apply Forall_app. split; [exact wrapof_inject_entries |].
  apply Forall_cons; [exact box_inject | apply Forall_nil].
Qed.

(** STEP (b) AT THE TABLE: SimplLocals in the five contracts ([SemKSimpl.simpl_K] at
    [SemK.kt_of wrapof_h]), from [SemKSimpl.simpl_K_inject].  Every Clight program and every
    SimplLocals output of it; one table. *)
Corollary wrapof_simpl_K: SemKSimpl.simpl_K (SemK.kt_of wrapof_h).
Proof. exact (SemKSimpl.simpl_K_inject _ wrapof_inject). Qed.

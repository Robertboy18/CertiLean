(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The initial injection at a link of the allocator model

  AllocLink.v's global injection [link_inj tp p] (each global block of a program [tp] to the
  block of its name in [unlinked p], the link [p] with the model's three functions as externals
  of their names) is Transport.v's [j0] at the set of every name ([link_inj_j0]).  This file
  proves the initial memories related by it, through Transport.v's [init_inject]:
  - [link_init_inject]: at every program [tp] and every program [p] whose [unlinked p] has each
    definition of [tp] at its name, the initial memories of [tp] and [unlinked p] are related
    by [Mem.inject (link_inj tp p)];
  - [simpl_defs_agree] (computed, [simpl_defs_check]): that premise at every link [p] of the
    model with [export_simpl], so [simpl_init_inject]: both initial memories exist and are
    related by [link_inj export_simpl p];
  - [simpl_init_public]: LinkPublic.v's public-symbol case at the same two environments:
    [link_inj export_simpl p] relates the initial memories and meets
    [AllocLink.symbols_inject_pub], and no injection meets CompCert's [Events.symbols_inject]
    ([AllocLink.simpl_inject_pub]: [_malloc] is public in [unlinked p] only).  [init_inject]'s
    premises are [S_def] (each definition of [tp] named in the set is the same in
    [unlinked p]), [S_fun] ([Transport.fun_ok]: the names a function body uses are in the
    set), [S_ext] (the flag [XOK] at each external) and [S_var] (the [Init_addrof] targets are
    in the set); at the set of every name and the flags [fun _ => True], [S_fun], [S_ext] and
    [S_var] hold at every program, [S_def] is the premise above, and none of the four names a
    public symbol, so [Events.symbols_inject] is not used;
  - [E2_init_inject]: the same injection from the initial memory of the route's [E2]
    (SimplLocals of ccomp's export, SemKWrapOf.v) at [Compopts.debug tt = false] (PREMISES
    K44's value): [AllocLink.simpl_E2_rn] gives [E2] retagged and renamed as [export_simpl],
    renaming keeps the initial memory ([Globals.init_mem_g]) and so does retagging
    ([Tags.match_retag], [Genv.init_mem_match], [init_mem_defs]).  [E2] itself, at ccomp's
    identifiers, is not linked with the model (clightgen's identifiers): the link is that of
    [export_simpl].
  One program for the instances; [link_init_inject] and [init_mem_defs] at every program. *)
From Stdlib Require Import String List ZArith.
From compcert Require Import Coqlib Maps Errors AST Linking Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight.
From compcert Require SimplLocals SimplLocalsproof Compopts.
Require Bridge.AllocModelC Bridge.CallsAdmitted Bridge.ClightEq.
Require Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers Bridge.AllocModel Bridge.SemK.
Require HelperExports.ExportWrapOfWrap.
Require Frontend.Temps Frontend.Tags Frontend.Globals Frontend.Transport Frontend.TransportCheck.
Require Import Bridge.AllocLink.

Local Transparent Linker_program Linker_prog Linker_def Linker_fundef.

(** [link_inj] is Transport.v's [j0] of [tp] and [unlinked p] at the set of every name. *)
Lemma link_inj_j0: forall tp p, link_inj tp p = Frontend.Transport.j0 tp (unlinked p) (fun _ => true).
Proof. intros tp p. reflexivity. Qed.

(** THE INITIAL INJECTION: at every program [tp] and every [p] such that each definition of
    [tp] is the definition of its name in [unlinked p], [link_inj tp p] relates the initial
    memories of [tp] and [unlinked p] ([Transport.init_inject] at the set of every name, both
    flags [fun _ => True]; [S_fun] by SetterStart.v's proof of [fun_ok_all], whose file is not
    in this build). *)
Theorem link_init_inject: forall (tp p: Clight.program),
  (forall id g, (prog_defmap tp) ! id = Some g -> (prog_defmap (unlinked p)) ! id = Some g) ->
  forall m0 tm0, Genv.init_mem tp = Some m0 -> Genv.init_mem (unlinked p) = Some tm0 ->
  Mem.inject (link_inj tp p) m0 tm0.
Proof.
  intros tp p DEF m0 tm0 IM TM.
  assert (FUN: forall f, Frontend.Transport.fun_ok (fun _ => True) (fun _ => true) f).
  { intros f. unfold Frontend.Transport.fun_ok.
    refine (proj1 (proj1 (Frontend.TransportCheck.stmt_refs_ok (fun _ => True) _ (fun _ => Logic.I))
      (fn_body f) nil _)).
    intros x _. left. reflexivity. }
  rewrite link_inj_j0.
  exact (Frontend.Transport.init_inject (fun _ => True) (fun _ => True) tp (unlinked p) (fun _ => true)
    (fun id g _ D => DEF id g D) (fun _ f _ _ => FUN f) (fun _ _ _ _ _ _ _ => Logic.I)
    (fun _ _ _ _ _ _ _ => eq_refl) m0 tm0 IM TM).
Qed.

(** A program's definition map agrees with a list's at every name of the program when the
    two maps agree at the list of its names (every program, every list). *)
Lemma defmap_of_check: forall (tp: Clight.program) (defs: list (ident * globdef Clight.fundef type)),
  map (fun id => (prog_defmap tp) ! id) (map fst (AST.prog_defs (program_of_program tp))) =
  map (fun id => (PTree_Properties.of_list defs) ! id) (map fst (AST.prog_defs (program_of_program tp))) ->
  forall id g, (prog_defmap tp) ! id = Some g -> (PTree_Properties.of_list defs) ! id = Some g.
Proof.
  intros tp defs C id g D.
  assert (IN: In id (map fst (AST.prog_defs (program_of_program tp)))).
  { change id with (fst (id, g)). apply in_map. apply in_prog_defmap. exact D. }
  rewrite <- D. symmetry. exact (ext_in_map C id IN).
Qed.

(** The definitions of the link of the model with [export_simpl] (computed). *)
Definition simpl_ast_defs : list (ident * globdef Clight.fundef type) :=
  match link (program_of_program Bridge.AllocModelC.prog) (program_of_program export_simpl) with
  | Some q => AST.prog_defs q
  | None => nil
  end.

Lemma simpl_unl_defs: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  prog_defs (unlinked p) = map (Bridge.CallsAdmitted.ext_def model_ext) simpl_ast_defs.
Proof. intros p L. exact (unl_defs_of export_simpl p simpl_ast_defs L (link_defs_of export_simpl p L)). Qed.

(** Each definition of [export_simpl] is the definition of its name in the definitions of
    [unlinked p] at the link (computed at every name of [export_simpl]). *)
Lemma simpl_defs_check:
  map (fun id => (prog_defmap export_simpl) ! id) (map fst (AST.prog_defs (program_of_program export_simpl))) =
  map (fun id => (PTree_Properties.of_list (map (Bridge.CallsAdmitted.ext_def model_ext) simpl_ast_defs)) ! id)
    (map fst (AST.prog_defs (program_of_program export_simpl))).
Proof. vm_compute. reflexivity. Qed.

(** [link_init_inject]'s premise at every link of the model with [export_simpl]. *)
Lemma simpl_defs_agree: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  forall id g, (prog_defmap export_simpl) ! id = Some g -> (prog_defmap (unlinked p)) ! id = Some g.
Proof.
  intros p L id g D. unfold prog_defmap.
  change (AST.prog_defs (program_of_program (unlinked p))) with (prog_defs (unlinked p)).
  rewrite (simpl_unl_defs p L).
  exact (defmap_of_check export_simpl _ simpl_defs_check id g D).
Qed.

(** THE INITIAL INJECTION AT [export_simpl]: at every link [p] of the model with
    [export_simpl], the initial memories of [export_simpl] and [unlinked p] exist and are
    related by [link_inj export_simpl p]. *)
Theorem simpl_init_inject: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  exists m0 tm0, Genv.init_mem export_simpl = Some m0 /\ Genv.init_mem (unlinked p) = Some tm0 /\
    Mem.inject (link_inj export_simpl p) m0 tm0.
Proof.
  intros p L.
  destruct (Bridge.ClightEq.init_mem_of_globals_init_b (program_of_program export_simpl)) as [m0 IM].
  { vm_compute. reflexivity. }
  destruct (Bridge.ClightEq.init_mem_of_globals_init_b (program_of_program (unlinked p))) as [tm0 TM].
  { change (AST.prog_defs (program_of_program (unlinked p))) with (prog_defs (unlinked p)).
    rewrite (simpl_unl_defs p L). vm_compute. reflexivity. }
  exists m0, tm0. split; [exact IM|]. split; [exact TM|].
  exact (link_init_inject export_simpl p (simpl_defs_agree p L) m0 tm0 IM TM).
Qed.

(** LINKPUBLIC.V'S CASE AT THE INITIAL INJECTION: at every link [p] of the model with
    [export_simpl], [link_inj export_simpl p] relates the initial memories and meets
    [symbols_inject_pub], and no injection meets CompCert's [Events.symbols_inject] at the two
    environments. *)
Theorem simpl_init_public: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  (exists m0 tm0, Genv.init_mem export_simpl = Some m0 /\ Genv.init_mem (unlinked p) = Some tm0 /\
     Mem.inject (link_inj export_simpl p) m0 tm0) /\
  symbols_inject_pub (link_inj export_simpl p) (Clight.globalenv export_simpl) (Clight.globalenv (unlinked p)) /\
  forall j, ~ Events.symbols_inject j (Clight.globalenv export_simpl) (Clight.globalenv (unlinked p)).
Proof.
  intros p L. destruct (simpl_inject_pub p L) as (P & _ & _ & N).
  split; [exact (simpl_init_inject p L)|]. split; [exact P | exact N].
Qed.

(** Two Clight programs with the same definitions and public names have the same initial
    memory (every two programs). *)
Lemma init_mem_defs: forall (p q: Clight.program), prog_defs p = prog_defs q -> prog_public p = prog_public q ->
  Genv.init_mem p = Genv.init_mem q.
Proof.
  intros p q D P.
  first [ unfold Genv.init_mem, Genv.globalenv; cbn [AST.prog_defs AST.prog_public program_of_program];
          rewrite D, P; reflexivity
        | destruct p, q; cbn in D, P; subst; reflexivity ].
Qed.

(** THE INITIAL INJECTION FROM THE ROUTE'S [E2]: at [Compopts.debug tt = false], the initial
    memory of [E2] exists and [link_inj export_simpl p] relates it to the initial memory of
    [unlinked p], at every link [p] of the model with [export_simpl]. *)
Theorem E2_init_inject: forall E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2 ->
  Compopts.debug tt = false -> forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  exists m0 tm0, Genv.init_mem E2 = Some m0 /\ Genv.init_mem (unlinked p) = Some tm0 /\
    Mem.inject (link_inj export_simpl p) m0 tm0.
Proof.
  intros E2 T D p L.
  destruct (simpl_E2_rn E2 T D) as (_ & _ & MR).
  destruct (simpl_init_inject p L) as (m0 & tm0 & IM & TM & INJ).
  pose proof (Frontend.Globals.init_mem_g (Frontend.Temps.sw_app (Frontend.Temps.sw_build export_fwd_pairs nil))
    (Frontend.Temps.sw_inv (Frontend.Temps.sw_build export_fwd_pairs nil))
    (Frontend.Temps.sw_inv_app (Frontend.Temps.sw_build export_fwd_pairs nil))
    (retag_prog export_tag E2) export_simpl MR) as G.
  destruct (Bridge.ClightEq.init_mem_of_globals_init_b (program_of_program E2)) as [m IE].
  { vm_compute in T. injection T as E. subst E2. try rewrite D. vm_compute. reflexivity. }
  assert (RD: Genv.init_mem (retag_prog export_tag E2) = Genv.init_mem (Frontend.Tags.retag export_tag E2 E2)).
  { apply init_mem_defs; vm_compute in T; injection T as E; subst E2; try rewrite D; vm_compute; reflexivity. }
  assert (IR: Genv.init_mem (Frontend.Tags.retag export_tag E2 E2) = Some m).
  { apply (Genv.init_mem_match (Frontend.Tags.match_retag export_tag E2 E2)). exact IE. }
  assert (E3: Some m0 = Some m) by exact (eq_trans (eq_sym IM) (eq_trans G (eq_trans RD IR))).
  injection E3 as E4. subst m.
  exists m0, tm0. split; [exact IE | split; [exact TM | exact INJ]].
Qed.

(** * The model's contracts along an injection

  [model_kt p] gives each of the model's three externals the contract [model_K (globalenv p)]
  at its name: the outcomes of the body's runs in the link [p] at every caller continuation.
  Each such contract has the outcomes of the body's specification in [AllocModel.spec_sem]
  ([model_K_core], [model_K_hb], [model_K_mi]: back by [AllocModel.core_back_at],
  [AllocModel.hb_back_at] and [AllocModel.mi_back_at] at [Kstop], forth by
  [AllocModel.core_run], [AllocModel.hb_run] and [AllocModel.mi_run] at every caller
  continuation, at every [ge] with [AllocModel.malloc_at ge]), so it meets Transport.v's
  [kind_inj] by [Transport.alloc_init_inj] and [Transport.readonly_inj] ([model_kt_inj], at
  every two programs, with no premise on public symbols).  [model_kt_step]: at every link [p]
  of the model, every [Transport.match_states] pair (every two programs, flags and set) at a
  call of an external with a contract in [model_kt p] steps by the contract in
  [SemK.stepK (model_kt p)] of the target to a matching return state.
  [simpl_initial_match]: the initial states of [export_simpl] and of [unlinked p] match
  ([Transport.initial_match] at the set of every name, at every link [p] of the model with
  [export_simpl]).
  The steps of [export_simpl_layout_sim]'s semantics: [entry2_match] (CompCert's
  [function_entry2], which [Transport.step_match] does not cover, as it steps at
  [function_entry1]: the injection extended through the fresh allocations of the locals by
  [Transport.alloc_variables_inject], the parameters by [bind_parameter_temps_inject]);
  [model_step_match]: at every link [p] of the model and every two programs with one composite
  environment, each [SemK.stepK (model_kt p) function_entry2] step from a matching state that is
  not an external call ([Transport.no_ext]) or calls an external with a contract in
  [model_kt p] is matched by one target step ([Transport.step_match], [entry2_match],
  [model_kt_step]); [model_star_match]: its runs.  The composite environments
  agree at every link of the model with [export_simpl] ([simpl_comp_env], computed through
  [link_program_types]).  What this proof route leaves of K52 ([simpl_layout_of_cover], one
  premise at every link [p] of the model with [export_simpl], sufficient for K52 and not
  equivalent to it): [simpl_cover p]: no state that [export_simpl] reaches is a builtin or a
  call of an external with no contract in [model_kt p] (at those Transport.v asks [ext_sim],
  [Transport.ext_sim], whose external-call transport needs [AllocLink.ext_inject_pub] at
  [AllocLink.symbols_inject_pub], which [Transport.gmatch] does not give).  With
  [Compopts.debug tt = true], SimplLocals' [EF_debug] builtins are such states (see
  [simpl_cover]).  The last sections: Clight's step is deterministic at
  builtin-free states ([step_det], [stepK_exec_det]), so [simpl_cover p] holds at
  [Compopts.debug tt = false] ([simpl_cover_nodebug], one computed run, [det_ok_nodebug]) and
  K52 holds there ([export_simpl_layout_sim_nodebug]); at [Compopts.debug tt = true] too, with no
  premise, by the last section ([ext_sim_debug], [export_simpl_layout_sim_holds]). *)

(** [void_result n] commutes with every injection (every arity). *)
Lemma void_result_inject: forall n j args m v m' args',
  Bridge.LeanRuntimeHelpers.void_result n args m = Some v -> Mem.inject j m m' -> Val.inject_list j args args' ->
  exists v', Bridge.LeanRuntimeHelpers.void_result n args' m' = Some v' /\ Val.inject j v v'.
Proof.
  intros n j args m v m' args' F _ L. unfold Bridge.LeanRuntimeHelpers.void_result in *.
  assert (N: length args' = length args) by (clear F; induction L; simpl; congruence).
  rewrite N. destruct (Nat.eqb (length args) n); inv F. eexists; split; [reflexivity | constructor].
Qed.

(** The stores of a [store_list] at a list of three or fewer entries, one hypothesis each. *)
Ltac ai_stores ST :=
  repeat match type of ST with
  | context [Mem.store ?c ?mm ?bb ?o ?vv] =>
      let S := fresh "S" in
      destruct (Mem.store c mm bb o vv) as [?|] eqn:S; cbv beta iota in ST; [|discriminate ST]
  end.

(** The core's contract in the link is its specification: at every [ge] with [malloc_at ge],
    [model_K ge] at [lean_alloc_small_object_core] has the outcomes of
    [alloc_init_sem core_model_spec] (every symbol environment). *)
Lemma model_K_core: forall (ge: genv), Bridge.AllocModel.malloc_at ge -> forall se vargs m t v m',
  Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.AllocModel.core_model_spec se vargs m t v m' <->
  model_K ge "lean_alloc_small_object_core"%string Bridge.LeanRuntimeHelpers.sig_alloc_small_object_core
    vargs m t v m'.
Proof.
  intros ge MA se vargs m t v m'. split.
  - intros A k K. destruct A as [args sz l m0 m1 b m2 SP AL ST].
    unfold Bridge.AllocModel.core_model_spec in SP.
    destruct args as [|[|n| | | |] [|? ?]]; inv SP.
    unfold Bridge.LeanRuntimeContracts.object_stores in ST. cbn [Bridge.LeanRuntimeContracts.store_list] in ST.
    ai_stores ST. injection ST as E. subst m2.
    unfold Bridge.AllocModel.model_sem_at. rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit.
    unfold Bridge.AllocModel.run_at.
    match goal with
    | S1: Mem.store Mptr _ _ _ _ = Some _, S2: Mem.store Mint64 _ _ _ _ = Some _,
      S3: Mem.store Mint16unsigned _ _ _ _ = Some _ |- _ =>
      exact (Bridge.AllocModel.core_run _ _ _ _ _ _ _ _ _ MA K AL S1 S2 S3)
    end.
  - intros H. specialize (H Kstop Logic.I). unfold Bridge.AllocModel.model_sem_at in H.
    rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit in H.
    exact (Bridge.AllocModel.core_back_at ge se vargs m t v m' MA H).
Qed.

(** The heartbeat's contract in the link is its specification ([readonly_sem (void_result 0)],
    every [ge], every symbol environment). *)
Lemma model_K_hb: forall (ge: genv) se vargs m t v m',
  Bridge.LeanRuntimeContracts.readonly_sem (Bridge.LeanRuntimeHelpers.void_result 0) se vargs m t v m' <->
  model_K ge "lean_inc_heartbeat"%string Bridge.LeanRuntimeContracts.sig_void vargs m t v m'.
Proof.
  intros ge se vargs m t v m'. split.
  - intros A k K. destruct A as [args m0 v0 E].
    unfold Bridge.LeanRuntimeHelpers.void_result in E.
    destruct args as [|a args]; cbn in E; [|discriminate E].
    injection E as EV. subst v0.
    unfold Bridge.AllocModel.model_sem_at.
    rewrite Bridge.LeanRuntimeContracts.runtime_entry_miss by reflexivity.
    rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit. unfold Bridge.AllocModel.run_at.
    exact (Bridge.AllocModel.hb_run ge k m0 K).
  - intros H. specialize (H Kstop Logic.I). unfold Bridge.AllocModel.model_sem_at in H.
    rewrite Bridge.LeanRuntimeContracts.runtime_entry_miss in H by reflexivity.
    rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit in H.
    exact (Bridge.AllocModel.hb_back_at ge se vargs m t v m' H).
Qed.

(** [mi_malloc]'s contract in the link is its specification
    ([alloc_init_sem alloc_object_spec], every [ge] with [malloc_at ge], every symbol
    environment). *)
Lemma model_K_mi: forall (ge: genv), Bridge.AllocModel.malloc_at ge -> forall se vargs m t v m',
  Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.LeanRuntimeHelpers.alloc_object_spec se vargs m t v m' <->
  model_K ge "mi_malloc"%string Bridge.LeanRuntimeHelpers.sig_alloc_object vargs m t v m'.
Proof.
  intros ge MA se vargs m t v m'. split.
  - intros A k K. destruct A as [args sz l m0 m1 b m2 SP AL ST].
    unfold Bridge.LeanRuntimeHelpers.alloc_object_spec in SP.
    destruct args as [|[| |n| | |] [|? ?]]; inv SP.
    unfold Bridge.LeanRuntimeContracts.object_stores in ST. cbn [Bridge.LeanRuntimeContracts.store_list] in ST.
    ai_stores ST. injection ST as E. subst m2.
    unfold Bridge.AllocModel.model_sem_at.
    rewrite !Bridge.LeanRuntimeContracts.runtime_entry_miss by reflexivity.
    rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit. unfold Bridge.AllocModel.run_at.
    match goal with
    | S1: Mem.store Mptr _ _ _ _ = Some _, S2: Mem.store Mint32 _ _ _ _ = Some _ |- _ =>
      exact (Bridge.AllocModel.mi_run _ _ _ _ _ _ _ _ MA K AL S1 S2)
    end.
  - intros H. specialize (H Kstop Logic.I). unfold Bridge.AllocModel.model_sem_at in H.
    rewrite !Bridge.LeanRuntimeContracts.runtime_entry_miss in H by reflexivity.
    rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit in H.
    exact (Bridge.AllocModel.mi_back_at ge se vargs m t v m' MA H).
Qed.

(** THE MODEL'S CONTRACTS ALONG AN INJECTION: at every link [p] of the model, each contract of
    [model_kt p] meets Transport.v's [kind_inj] between every two programs (no premise on
    public symbols). *)
Theorem model_kt_inj: forall tp p ef K, link Bridge.AllocModelC.prog tp = Some p -> model_kt p ef = Some K ->
  forall q r, Frontend.Transport.kind_inj q r (fun _ => K).
Proof.
  intros tp p ef K L E q r. pose proof (malloc_at_link tp p L) as MA.
  unfold model_kt, Bridge.SemK.kt_of in E.
  destruct ef as [name sg | | | | | | | | | | | ]; cbv beta iota in E; try discriminate E.
  unfold model_table in E. cbn [Bridge.SemK.kt_find] in E.
  destruct (String.string_dec name "lean_alloc_small_object_core"%string) as [_|_]; cbv beta iota in E.
  { injection E as E'. subst K.
    apply (Frontend.Transport.kind_inj_iff q r
      (Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.AllocModel.core_model_spec)).
    - exact (model_K_core (Clight.globalenv p) MA).
    - exact (Frontend.Transport.alloc_init_inj q r Bridge.AllocModel.core_model_spec Bridge.AllocModel.core_model_spec_args
        Bridge.AllocModel.core_model_spec_stores). }
  destruct (String.string_dec name "lean_inc_heartbeat"%string) as [_|_]; cbv beta iota in E.
  { injection E as E'. subst K.
    apply (Frontend.Transport.kind_inj_iff q r
      (Bridge.LeanRuntimeContracts.readonly_sem (Bridge.LeanRuntimeHelpers.void_result 0))).
    - exact (model_K_hb (Clight.globalenv p)).
    - exact (Frontend.Transport.readonly_inj q r (Bridge.LeanRuntimeHelpers.void_result 0) (void_result_inject 0)). }
  destruct (String.string_dec name "mi_malloc"%string) as [_|_]; cbv beta iota in E.
  { injection E as E'. subst K.
    apply (Frontend.Transport.kind_inj_iff q r
      (Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.LeanRuntimeHelpers.alloc_object_spec)).
    - exact (model_K_mi (Clight.globalenv p) MA).
    - exact (Frontend.Transport.alloc_init_inj q r Bridge.LeanRuntimeHelpers.alloc_object_spec
        Bridge.LeanRuntimeHelpers.alloc_object_spec_args
        Bridge.LeanRuntimeHelpers.alloc_object_spec_stores). }
  discriminate E.
Qed.

(** THE CONTRACT STEP ALONG [Transport.match_states]: at every link [p] of the model, every two
    programs, flags and set, a matching pair at a call of an external with a contract [K] in
    [model_kt p] whose source outcome is [K]'s steps in the target's [SemK.stepK (model_kt p)]
    (every entry [fe]) by [K] to a return state that matches the source's. *)
Theorem model_kt_step: forall tp p (src tgt: Clight.program) BOK XOK S fe ef targs tres cc vargs k m ts K t v m',
  link Bridge.AllocModelC.prog tp = Some p ->
  Frontend.Transport.match_states BOK XOK src tgt S (Callstate (External ef targs tres cc) vargs k m) ts ->
  model_kt p ef = Some K -> K vargs m t v m' ->
  exists ts', Bridge.SemK.stepK (model_kt p) fe (Clight.globalenv tgt) ts t ts' /\
    Frontend.Transport.match_states BOK XOK src tgt S (Returnstate v k m') ts'.
Proof.
  intros tp p src tgt BOK XOK S fe ef targs tres cc vargs k m ts K t v m' L MS KT KV.
  remember (Callstate (External ef targs tres cc) vargs k m) as s eqn:ES. revert ES.
  destruct MS as [ | j fd vargs0 k0 m0 tvargs tk tm e GM MI NB FD VL MC CC | ]; intros ES;
    try discriminate ES.
  injection ES as E1 E2 E3 E4. subst fd vargs0 k0 m0.
  pose proof (model_kt_inj tp p _ K L KT src tgt) as KI.
  destruct (KI j vargs m t v m' tvargs tm KV MI VL) as (j' & tv & tm' & A & MI' & VI & INC & SEP & NB').
  exists (Returnstate tv tk tm'). split.
  - eapply Bridge.SemK.stepK_contract; [exact KT | exact A].
  - apply Frontend.Transport.ms_return with (j := j') (e := e).
    + eapply Frontend.Transport.gmatch_new with (j := j) (m := m); [exact GM | exact NB | exact INC |].
      intros b b' d N J. exact (proj1 (SEP b b' d N J)).
    + exact MI'.
    + exact (Ple_trans _ _ _ NB NB').
    + exact VI.
    + eapply Frontend.Transport.match_cont_incr with (j := j); [exact MC | exact INC].
Qed.

(** THE INITIAL STATES AT [export_simpl]: at every link [p] of the model with [export_simpl],
    each initial state of [export_simpl] matches an initial state of [unlinked p] by
    [Transport.match_states] at the set of every name and the flags [fun _ => True]. *)
Theorem simpl_initial_match: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  forall s0, Clight.initial_state export_simpl s0 ->
  exists ts0, Clight.initial_state (unlinked p) ts0 /\
    Frontend.Transport.match_states (fun _ => True) (fun _ => True) export_simpl (unlinked p) (fun _ => true) s0 ts0.
Proof.
  intros p L s0 I0.
  destruct (simpl_init_inject p L) as (m0 & tm0 & _ & TM & _).
  assert (FUN: forall f, Frontend.Transport.fun_ok (fun _ => True) (fun _ => true) f).
  { intros f. unfold Frontend.Transport.fun_ok.
    refine (proj1 (proj1 (Frontend.TransportCheck.stmt_refs_ok (fun _ => True) _ (fun _ => Logic.I))
      (fn_body f) nil _)).
    intros x _. left. reflexivity. }
  assert (MN: prog_main (unlinked p) = prog_main export_simpl).
  { rewrite (unl_main export_simpl p L). vm_compute. reflexivity. }
  eapply (Frontend.Transport.initial_match (fun _ => True) (fun _ => True) export_simpl (unlinked p) (fun _ => true)).
  all: first [ exact TM | exact I0 | exact MN
             | exact (fun id g _ D => simpl_defs_agree p L id g D) | exact (fun _ f _ _ => FUN f)
             | exact (fun _ _ _ _ _ _ _ => Logic.I) | exact (fun _ _ _ _ _ _ _ => eq_refl) | reflexivity ].
Qed.

(** PARAMETERS AS TEMPORARIES ALONG AN INJECTION: [bind_parameter_temps] of injected arguments
    into related temporaries succeeds and relates the results (every [j]). *)
Lemma bind_parameter_temps_inject: forall params vargs le0 le,
  bind_parameter_temps params vargs le0 = Some le ->
  forall j tvargs tle0, Val.inject_list j vargs tvargs -> Frontend.Transport.temps_match j le0 tle0 ->
  exists tle, bind_parameter_temps params tvargs tle0 = Some tle /\ Frontend.Transport.temps_match j le tle.
Proof.
  induction params as [|[id ty] params IH]; intros vargs le0 le B j tvargs tle0 VL TM;
    destruct vargs as [|v vargs]; simpl in B; try discriminate B; inv VL.
  - inv B. exists tle0. split; [reflexivity | exact TM].
  - simpl. eapply IH; [exact B | eassumption | apply Frontend.Transport.temps_match_set; assumption].
Qed.

(** A state related by [Transport.match_states] to a call of an external with no contract in a
    table is itself such a call (the two call the same function). *)
Lemma match_kfree: forall BOK XOK src tgt Sx KT s ts, Frontend.Transport.match_states BOK XOK src tgt Sx s ts ->
  Bridge.SemK.kfree KT s -> Bridge.SemK.kfree KT ts.
Proof.
  intros BOK XOK src tgt Sx KT s ts MS KF ef targs tres cc vargs k m E. subst ts.
  inversion MS; subst. eapply KF. reflexivity.
Qed.

(** THE FUNCTION ENTRY ALONG [Transport.match_states] (CompCert's [function_entry2], the entry
    of [export_simpl_layout_sim]'s semantics, which Transport.v's [step_match] does not cover:
    it steps at [function_entry1]): at every two programs with the same composite environment,
    the set of every name and the flags [fun _ => True], a matching call of an internal function
    whose source enters it by [function_entry2] steps in the target by [function_entry2] to a
    state that matches the entered one (the injection extended through the fresh allocations of
    the locals, [Transport.alloc_variables_inject]). *)
Lemma entry2_match: forall (src tgt: Clight.program), prog_comp_env tgt = prog_comp_env src ->
  forall f vargs k m ts e le m1,
  Frontend.Transport.match_states (fun _ => True) (fun _ => True) src tgt (fun _ => true) (Callstate (Internal f) vargs k m) ts ->
  function_entry2 (Clight.globalenv src) f vargs m e le m1 ->
  exists ts', Clight.step (Clight.globalenv tgt) (function_entry2 (Clight.globalenv tgt)) ts E0 ts' /\
    Frontend.Transport.match_states (fun _ => True) (fun _ => True) src tgt (fun _ => true) (State f (fn_body f) k e le m1) ts'.
Proof.
  intros src tgt CE f vargs k m ts e le m1 MS FE.
  remember (Callstate (Internal f) vargs k m) as s eqn:ES. revert ES.
  destruct MS as [ | j fd vargs0 k0 m0 tvargs tk tm e0 GM MI NB FD VL MC CC | ]; intros ES;
    try discriminate ES.
  injection ES as E1 E2 E3 E4. subst fd vargs0 k0 m0.
  destruct FE as [NR1 NR2 DJ AV BP].
  assert (EM0: Frontend.Transport.env_match j empty_env empty_env).
  { intros x. unfold empty_env. rewrite !PTree.gempty. constructor. }
  destruct (Frontend.Transport.alloc_variables_inject (fun _ => True) (fun _ => True) src tgt (fun _ => true) CE
      _ _ _ _ _ AV j empty_env tm MI EM0 GM NB) as (j' & te & tm1 & A & B & C & D & G).
  destruct (bind_parameter_temps_inject (fn_params f) vargs _ le BP j' tvargs (create_undef_temps (fn_temps f))
      (val_inject_list_incr _ _ _ _ D VL) (Frontend.Transport.temps_match_undef j' (fn_temps f))) as (tle & BT & TMl).
  assert (OKB: Frontend.Transport.stmt_ok (fun _ => True) (Frontend.Transport.P_e (fun _ => true) e) (fn_body f)).
  { refine (proj1 (Frontend.Transport.stmt_ok_mono (fun _ => True)
      (fun x => (fun _ : ident => true) x = true \/ In x (var_names (fn_params f ++ fn_vars f))) _ _) (fn_body f) FD).
    intros x _. unfold Frontend.Transport.P_e. left. reflexivity. }
  exists (State f (fn_body f) tk te tle tm1). split.
  - apply step_internal_function. econstructor; [exact NR1 | exact NR2 | exact DJ | exact A | exact BT].
  - apply Frontend.Transport.ms_state with (j := j').
    + exact G.
    + exact B.
    + exact (Ple_trans _ _ _ NB (SimplLocalsproof.alloc_variables_nextblock _ _ _ _ _ _ AV)).
    + exact C.
    + exact TMl.
    + exact OKB.
    + exact OKB.
    + eapply Frontend.Transport.match_cont_incr; [eapply Frontend.Transport.match_cont_call_env; [exact MC | exact CC] | exact D].
Qed.

(** STEP (4), ONE STEP: at every link [p] of the model, every two programs with the same
    composite environment, the set of every name and the flags [fun _ => True], each step of
    [SemK.stepK (model_kt p) function_entry2] (the semantics of [export_simpl_layout_sim]) from
    a source state that is not an external call ([Transport.no_ext]) or that calls an external
    with a contract in [model_kt p] is matched by one target step to a matching state: Clight
    steps by [Transport.step_match] (entry irrelevant, [step_entry_other]), entries by
    [entry2_match], contract calls by [model_kt_step] (back to the contract, across by
    [kind_inj], forth by the target's contract step).  The steps it leaves out are those at
    an external with no contract in [model_kt p] and at a builtin, where Transport.v asks
    [Transport.ext_sim]. *)
Theorem model_step_match: forall tp p (src tgt: Clight.program),
  link Bridge.AllocModelC.prog tp = Some p -> prog_comp_env tgt = prog_comp_env src ->
  forall s ts t s',
  Frontend.Transport.match_states (fun _ => True) (fun _ => True) src tgt (fun _ => true) s ts ->
  Bridge.SemK.stepK (model_kt p) function_entry2 (Clight.globalenv src) s t s' ->
  Frontend.Transport.no_ext s \/ ~ Bridge.SemK.kfree (model_kt p) s ->
  exists ts', Bridge.SemK.stepK (model_kt p) function_entry2 (Clight.globalenv tgt) ts t ts' /\
    Frontend.Transport.match_states (fun _ => True) (fun _ => True) src tgt (fun _ => true) s' ts'.
Proof.
  intros tp p src tgt L CE s ts t s' MS ST NE. revert MS NE.
  destruct ST as [s t s' KF ST | ef targs tres cc vargs k m K t v m' KT KV]; intros MS NE.
  - assert (NX: Frontend.Transport.no_ext s)
      by (destruct NE as [NX | NK]; [exact NX | exact (False_ind _ (NK KF))]).
    change (Clight.step (Clight.globalenv src) (function_entry2 (Clight.globalenv src)) s t s') in ST.
    assert (OTHER: (forall f vargs k m, s <> Callstate (Internal f) vargs k m) ->
      exists ts', Bridge.SemK.stepK (model_kt p) function_entry2 (Clight.globalenv tgt) ts t ts' /\
        Frontend.Transport.match_states (fun _ => True) (fun _ => True) src tgt (fun _ => true) s' ts').
    { intros N.
      destruct (Frontend.Transport.step_match (fun _ => True) (fun _ => True) src tgt (fun _ => true) CE s ts MS t s'
        (step_entry_other _ _ _ _ _ _ N ST) NX) as (ts' & A & B).
      exists ts'. split; [| exact B].
      apply Bridge.SemK.stepK_clight; [exact (match_kfree _ _ _ _ _ _ s ts MS KF) |].
      change (Clight.step (Clight.globalenv tgt) (function_entry2 (Clight.globalenv tgt)) ts t ts').
      eapply step_entry_other; [| exact A].
      intros f1 vargs1 k1 m1 E. subst ts. revert N. inversion MS; subst; intros N; eapply N; reflexivity. }
    destruct s as [f0 s0 k0 e0 le0 m0 | fd vargs k m | v k m].
    + apply OTHER. intros f1 vargs1 k1 m1 E. discriminate E.
    + destruct fd as [f | ef targs tres cc].
      * inversion ST; subst.
        match goal with FE: function_entry2 _ _ _ _ _ _ _ |- _ =>
          destruct (entry2_match src tgt CE _ _ _ _ ts _ _ _ MS FE) as (ts' & A & B) end.
        exists ts'. split; [| exact B].
        apply Bridge.SemK.stepK_clight; [exact (match_kfree _ _ _ _ _ _ _ ts MS KF) | exact A].
      * exact (False_ind _ NX).
    + apply OTHER. intros f1 vargs1 k1 m1 E. discriminate E.
  - exact (model_kt_step tp p src tgt (fun _ => True) (fun _ => True) (fun _ => true) function_entry2
      ef targs tres cc vargs k m ts K t v m' L MS KT KV).
Qed.

(** STEP (4), RUNS: the same along every run of [SemK.stepK (model_kt p) function_entry2] whose
    states (each one reached from its first) are not external calls or call externals with a
    contract in [model_kt p]: the target runs with the same trace to a matching state. *)
Theorem model_star_match: forall tp p (src tgt: Clight.program),
  link Bridge.AllocModelC.prog tp = Some p -> prog_comp_env tgt = prog_comp_env src ->
  forall s t s', Smallstep.star (Bridge.SemK.stepK (model_kt p) function_entry2) (Clight.globalenv src) s t s' ->
  (forall x tx, Smallstep.star (Bridge.SemK.stepK (model_kt p) function_entry2) (Clight.globalenv src) s tx x ->
     Frontend.Transport.no_ext x \/ ~ Bridge.SemK.kfree (model_kt p) x) ->
  forall ts, Frontend.Transport.match_states (fun _ => True) (fun _ => True) src tgt (fun _ => true) s ts ->
  exists ts', Smallstep.star (Bridge.SemK.stepK (model_kt p) function_entry2) (Clight.globalenv tgt) ts t ts' /\
    Frontend.Transport.match_states (fun _ => True) (fun _ => True) src tgt (fun _ => true) s' ts'.
Proof.
  intros tp p src tgt L CE s t s' R. induction R as [s | s t1 s2 t2 s3 t ST R IH TR]; intros C ts MS.
  - exists ts. split; [apply star_refl | exact MS].
  - assert (C0: Frontend.Transport.no_ext s \/ ~ Bridge.SemK.kfree (model_kt p) s).
    { apply (C s E0). apply star_refl. }
    destruct (model_step_match tp p src tgt L CE s ts t1 s2 MS ST C0) as (ts2 & A & B).
    assert (C2: forall x tx, Smallstep.star (Bridge.SemK.stepK (model_kt p) function_entry2) (Clight.globalenv src) s2 tx x ->
      Frontend.Transport.no_ext x \/ ~ Bridge.SemK.kfree (model_kt p) x).
    { intros x tx R2. apply (C x (t1 ** tx)). eapply star_step; [exact ST | exact R2 | reflexivity]. }
    destruct (IH C2 ts2 B) as (ts3 & A2 & B2).
    exists ts3. split; [eapply star_step; [exact A | exact A2 | exact TR] | exact B2].
Qed.

(** The composite types of a Clight link are the link of its two programs' composite types
    ([Ctypes.link_program]). *)
Lemma link_program_types: forall (F: Type) (p1 p2 p: Ctypes.program F), link p1 p2 = Some p ->
  link (prog_types p1) (prog_types p2) = Some (prog_types p).
Proof.
  intros F p1 p2 p.
  change (link p1 p2) with (link_program p1 p2). unfold link_program.
  destruct (link (program_of_program p1) (program_of_program p2)) as [q|] eqn:L1;
    [|intros N; discriminate N].
  destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[typs EQ]|N];
    [|intros X; discriminate X].
  cbv beta iota.
  match goal with |- context [link_build_composite_env ?a ?b ?c ?d ?e ?f ?g ?h] =>
    destruct (link_build_composite_env a b c d e f g h) as (env & P & Q) end.
  cbv beta iota. intros X. injection X as <-. exact EQ.
Qed.

(** A Clight link whose composite types are its second program's has that program's composite
    environment (both are [build_composite_env] of the same list). *)
Lemma link_program_comp_env: forall (F: Type) (p1 p2 p: Ctypes.program F), link p1 p2 = Some p ->
  link (prog_types p1) (prog_types p2) = Some (prog_types p2) -> prog_comp_env p = prog_comp_env p2.
Proof.
  intros F p1 p2 p L T.
  pose proof (link_program_types F p1 p2 p L) as E. rewrite T in E. injection E as E'.
  pose proof (prog_comp_env_eq p) as A1. pose proof (prog_comp_env_eq p2) as A2.
  rewrite <- E' in A1. congruence.
Qed.

(** The model's one composite (lean.h's [lean_object] at the model's tag) is [export_simpl]'s
    first, the same definition: the link of the two composite lists is [export_simpl]'s
    (computed). *)
Lemma simpl_types_link:
  link (prog_types Bridge.AllocModelC.prog) (prog_types export_simpl) = Some (prog_types export_simpl).
Proof. vm_compute. reflexivity. Qed.

(** K52's composite environment, computed: at every link [p] of the model with [export_simpl],
    [unlinked p] has [export_simpl]'s composite environment (the premise [CENV] of
    [model_step_match] and of Transport.v's [step_match]). *)
Theorem simpl_comp_env: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  prog_comp_env (unlinked p) = prog_comp_env export_simpl.
Proof.
  intros p L. change (prog_comp_env p = prog_comp_env export_simpl).
  exact (link_program_comp_env _ Bridge.AllocModelC.prog export_simpl p L simpl_types_link).
Qed.

(** [simpl_cover p]: every state that [SemK.stepK (model_kt p) function_entry2] reaches from
    an initial state of [export_simpl] is not an external call ([Transport.no_ext]) or calls an
    external with a contract in [model_kt p].  It is the remaining obligation of THIS PROOF
    ROUTE to K52 ([simpl_layout_of_cover]): sufficient for [export_simpl_layout_sim], not
    equivalent to it.  At the states it excludes (a builtin, or a call of an external with no
    contract in [model_kt p]) [Transport.step_match] does not apply, as it
    asks [no_ext], and the external case asks [Transport.ext_sim], which this route
    does not prove; K52 may hold where [simpl_cover p] fails.  THE DEBUG-BUILTIN OBSTRUCTION:
    where [Compopts.debug tt = true], SimplLocals puts [EF_debug] builtins into the code
    (CompCert's cfrontend/SimplLocals.v, under [if Compopts.debug tt]: one per parameter and
    one per local kept in memory at each function's entry, put into each body, and one after
    each assignment of a local that it turns into a temporary, [Sset_debug]).  A state at one is
    [State _ (Sbuiltin _ _ _ _) _ _ _ _]: [Transport.no_ext] is [False]
    there and [SemK.kfree] holds there (it is not a [Callstate]), so
    [simpl_cover p] is false at every link whose runs reach one.  Proved at [Compopts.debug
    tt = false] ([simpl_cover_nodebug]); false at [Compopts.debug tt = true]
    ([simpl_cover_debug_false]); [simpl_cover_dbg] admits the [EF_debug] builtins. *)
Definition simpl_cover (p: Clight.program) : Prop :=
  forall s0 t x, Clight.initial_state export_simpl s0 ->
    Smallstep.star (Bridge.SemK.stepK (model_kt p) function_entry2) (Clight.globalenv export_simpl) s0 t x ->
    Frontend.Transport.no_ext x \/ ~ Bridge.SemK.kfree (model_kt p) x.

(** K52 FROM THE SECTIONS ABOVE: [export_simpl_layout_sim] at every link [p] of the model with
    [export_simpl] at which [simpl_cover p] holds: the composite environments by
    [simpl_comp_env], initial states by [simpl_initial_match], steps by [model_step_match] (one
    target step each), final states by [Transport.match_states] (an injected integer is itself,
    [Kstop] matches [Kstop]).  Its premise is what this proof route leaves of K52: sufficient,
    not equivalent (K52 may hold where it fails, through [ext_sim] at a builtin or external).
    It holds at [Compopts.debug tt = false] ([simpl_cover_nodebug], hence
    [export_simpl_layout_sim_nodebug]) and fails at [Compopts.debug tt = true]
    ([simpl_cover_debug_false]); [simpl_layout_of_cover_dbg] takes [simpl_cover_dbg]. *)
Theorem simpl_layout_of_cover:
  (forall p, link Bridge.AllocModelC.prog export_simpl = Some p -> simpl_cover p) ->
  export_simpl_layout_sim.
Proof.
  intros H p L. pose proof (simpl_comp_env p L) as CE. pose proof (H p L) as CV.
  apply (@Bridge.BackendCertificateSemantics.Lean_forward_simulation
    (Bridge.SemK.sem_K (model_kt p) function_entry2 export_simpl)
    (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p)) unit (fun _ _ => False)
    (fun _ s ts => Frontend.Transport.match_states (fun _ => True) (fun _ => True) export_simpl (unlinked p) (fun _ => true) s ts /\
       exists s0 t, Clight.initial_state export_simpl s0 /\
         Smallstep.star (Bridge.SemK.stepK (model_kt p) function_entry2) (Clight.globalenv export_simpl) s0 t s)).
  - intros a. constructor. intros b F. destruct F.
  - intros s0 I0. destruct (simpl_initial_match p L s0 I0) as (ts0 & A & B).
    exists tt, ts0. split; [exact A | split; [exact B | exists s0, E0; split; [exact I0 | apply star_refl]]].
  - intros _ s ts r [MS _] F. change (Clight.final_state s r) in F. revert MS. destruct F as [r0 m0]. intros MS.
    remember (Returnstate (Vint r0) Kstop m0) as s1 eqn:ES. revert ES.
    destruct MS as [ | | j v k m tv tk tm e GM MI NB VI MC]; intros ES; try discriminate ES.
    injection ES as E1 E2 E3. subst v k m.
    inv VI. inv MC. exact (final_state_intro r0 tm).
  - intros _ s s' ts t ST [MS (s0 & t0 & I0 & R)].
    destruct (model_step_match export_simpl p export_simpl (unlinked p) L CE s ts t s' MS ST (CV s0 t0 s I0 R))
      as (ts' & A & B).
    exists tt, ts', 1%nat. split.
    + eapply starN_step; [exact A | apply starN_refl | rewrite E0_right; reflexivity].
    + split; [left; exact (le_n 1) | split; [exact B | exists s0, (t0 ** t); split; [exact I0 |]]].
      eapply star_right; [exact R | exact ST | reflexivity].
Qed.

(** * Determinacy of Clight's step at builtin-free states (K52's coverage)

  CompCert 3.18 proves [semantics_determinate] for Cminor (backend/Cminor.v) and Asm
  (x86/Asm.v) only, not for Clight.  For [simpl_cover] (one computed run, and
  every run of [export_simpl] equal to it), this section proves Clight's own step
  deterministic where it reads no external semantics, at every program, every entry with one
  outcome, every table and every oracle; no Asm determinacy and no premise beyond the stated
  ones:
  - [eval_det], [eval_exprlist_det] (with [deref_loc_det], [load_bitfield_det]): an
    expression has one value and an lvalue one location;
  - [assign_loc_det] (with [store_bitfield_det]), [alloc_variables_det],
    [function_entry2_det]: one memory, one environment;
  - [initial_state_det]: one initial state per program;
  - [step_det]: at a state that is not an [Sbuiltin] and not a [Callstate] of an
    [External], two [Clight.step]s at an entry with one outcome have one trace and one
    result;
  - [stepK_clight_inv], [stepK_ext_inv], [stuck_no_step]: [SemK.stepK]'s two cases, and no
    step from [Returnstate _ Kstop _];
  - [core_exec_alloc], [core_oracle_exact]: the core's contract in [model_kt p] has one
    outcome, [core_oracle]'s ([oc_exact]);
  - [stepK_exec_det]: at a builtin-free state ([state_ok]), every [SemK.stepK] step at
    [function_entry2] is [stepK_exec]'s answer, given an oracle [oc] whose answers have
    contracts in the table ([oc_sound]) with one outcome each ([oc_exact]). *)

(** A bitfield load has one value. *)
Lemma load_bitfield_det: forall ty sz sg pos width m addr v1 v2,
  Cop.load_bitfield ty sz sg pos width m addr v1 -> Cop.load_bitfield ty sz sg pos width m addr v2 -> v1 = v2.
Proof. intros ty sz sg pos width m addr v1 v2 A B. inversion A; subst; inversion B; subst; congruence. Qed.

(** A bitfield store has one memory and one value. *)
Lemma store_bitfield_det: forall ty sz sg pos width m addr v m1 v1 m2 v2,
  Cop.store_bitfield ty sz sg pos width m addr v m1 v1 -> Cop.store_bitfield ty sz sg pos width m addr v m2 v2 ->
  m1 = m2 /\ v1 = v2.
Proof. intros ty sz sg pos width m addr v m1 v1 m2 v2 A B. inversion A; subst; inversion B; subst; split; congruence. Qed.

(** [deref_loc] has one value. *)
Lemma deref_loc_det: forall ty m b ofs bf v1 v2,
  Clight.deref_loc ty m b ofs bf v1 -> Clight.deref_loc ty m b ofs bf v2 -> v1 = v2.
Proof.
  intros ty m b ofs bf v1 v2 A B. inversion A; subst; inversion B; subst;
    first [reflexivity | congruence | eapply load_bitfield_det; eassumption].
Qed.

(** [assign_loc] has one memory. *)
Lemma assign_loc_det: forall ce ty m b ofs bf v m1 m2,
  Clight.assign_loc ce ty m b ofs bf v m1 -> Clight.assign_loc ce ty m b ofs bf v m2 -> m1 = m2.
Proof.
  intros ce ty m b ofs bf v m1 m2 A B. inversion A; subst; inversion B; subst;
    first [congruence
          | match goal with X: Cop.store_bitfield _ _ _ _ _ _ _ _ _ _, Y: Cop.store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ =>
              exact (proj1 (store_bitfield_det _ _ _ _ _ _ _ _ _ _ _ _ X Y)) end].
Qed.

(** [alloc_variables] has one environment and one memory. *)
Lemma alloc_variables_det: forall (ge: genv) e0 m0 vs ea ma, Clight.alloc_variables ge e0 m0 vs ea ma ->
  forall e2 m2, Clight.alloc_variables ge e0 m0 vs e2 m2 -> ea = e2 /\ ma = m2.
Proof.
  intros ge e0 m0 vs ea ma H.
  induction H as [e m | e m id ty vars m1 b1 m2 e2 A AV IH]; intros e3 m3 H3; inversion H3; subst.
  - split; reflexivity.
  - match goal with A': Mem.alloc _ _ _ = _, AV': Clight.alloc_variables _ _ _ _ _ _ |- _ =>
      rewrite A in A'; injection A' as E1 E2; subst; exact (IH _ _ AV') end.
Qed.

(** [function_entry2] has one outcome. *)
Lemma function_entry2_det: forall (ge: genv) f vargs m e1 le1 m1 e2 le2 m2,
  Clight.function_entry2 ge f vargs m e1 le1 m1 -> Clight.function_entry2 ge f vargs m e2 le2 m2 ->
  e1 = e2 /\ le1 = le2 /\ m1 = m2.
Proof.
  intros ge f vargs m e1 le1 m1 e2 le2 m2 H1 H2.
  destruct H1 as [N1 N2 D1 A1 B1]. destruct H2 as [N1' N2' D2 A2 B2].
  destruct (alloc_variables_det ge _ _ _ _ _ A1 _ _ A2) as [E1 E2].
  split; [exact E1 | split; [congruence | exact E2]].
Qed.

(** An expression has one value, an lvalue one location (every [ge], [e], [le], [m]). *)
Lemma eval_det: forall (ge: genv) e le m,
  (forall a v1, Clight.eval_expr ge e le m a v1 -> forall v2, Clight.eval_expr ge e le m a v2 -> v1 = v2) /\
  (forall a b1 o1 bf1, Clight.eval_lvalue ge e le m a b1 o1 bf1 ->
     forall b2 o2 bf2, Clight.eval_lvalue ge e le m a b2 o2 bf2 -> b1 = b2 /\ o1 = o2 /\ bf1 = bf2).
Proof.
  intros ge e le m.
  apply (Clight.eval_expr_lvalue_ind ge e le m
    (fun a v1 => forall v2, Clight.eval_expr ge e le m a v2 -> v1 = v2)
    (fun a b1 o1 bf1 => forall b2 o2 bf2, Clight.eval_lvalue ge e le m a b2 o2 bf2 -> b1 = b2 /\ o1 = o2 /\ bf1 = bf2));
  cbv beta; intros; match goal with HZ: _ |- _ => inversion HZ; subst end;
  try (match goal with H: Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => solve [inversion H] end);
  repeat match goal with
  | IH: forall w, Clight.eval_expr ?g ?e ?le ?m ?a w -> ?v = w, H: Clight.eval_expr ?g ?e ?le ?m ?a ?w0 |- _ =>
      pose proof (IH w0 H); clear H; subst
  | IH: forall b o f, Clight.eval_lvalue ?g ?e ?le ?m ?a b o f -> ?b1 = b /\ ?o1 = o /\ ?f1 = f,
    H: Clight.eval_lvalue ?g ?e ?le ?m ?a ?b0 ?o0 ?f0 |- _ =>
      let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
      destruct (IH b0 o0 f0 H) as (E1 & E2 & E3); clear H; subst
  | A: Clight.deref_loc ?ty ?m ?b ?o ?bf ?v1, B: Clight.deref_loc ?ty ?m ?b ?o ?bf ?v2 |- _ =>
      pose proof (deref_loc_det ty m b o bf v1 v2 A B); clear B; subst
  end;
  first [reflexivity | congruence | (split; [|split]); congruence].
Qed.

(** An expression list has one list of values. *)
Lemma eval_exprlist_det: forall (ge: genv) e le m al tyl vl1, Clight.eval_exprlist ge e le m al tyl vl1 ->
  forall vl2, Clight.eval_exprlist ge e le m al tyl vl2 -> vl1 = vl2.
Proof.
  intros ge e le m al tyl vl1 H.
  induction H as [| a bl ty tyl v1 v2 vl A S L IH]; intros vl2 H2; inversion H2; subst; [reflexivity|].
  match goal with A': Clight.eval_expr _ _ _ _ _ ?w, L': Clight.eval_exprlist _ _ _ _ _ _ ?wl |- _ =>
    pose proof (proj1 (eval_det ge e le m) _ _ A w A') as E1; subst w; rewrite (IH wl L'); congruence end.
Qed.

(** A Clight program has one initial state. *)
Lemma initial_state_det: forall (p: Clight.program) s1 s2,
  Clight.initial_state p s1 -> Clight.initial_state p s2 -> s1 = s2.
Proof.
  intros p s1 s2 I1 I2. inversion I1; inversion I2; subst.
  repeat match goal with x := _ |- _ => first [unfold x in *; clear x | subst x] end.
  congruence.
Qed.

(** CLIGHT'S STEP IS DETERMINISTIC at every state that is not an [Sbuiltin] and not a
    [Callstate] of an [External] (the two steps that read [external_call]), at every [ge] and
    every entry [fe] with one outcome. *)
Lemma step_det: forall (ge: genv) (fe: function -> list val -> mem -> env -> temp_env -> mem -> Prop) s t1 s1 t2 s2,
  (forall f optid ef tyargs al k e le m, s <> State f (Sbuiltin optid ef tyargs al) k e le m) ->
  (forall ef targs tres cc vargs k m, s <> Callstate (External ef targs tres cc) vargs k m) ->
  (forall f vargs m e1 le1 m1 e2 le2 m2, fe f vargs m e1 le1 m1 -> fe f vargs m e2 le2 m2 ->
     e1 = e2 /\ le1 = le2 /\ m1 = m2) ->
  Clight.step ge fe s t1 s1 -> Clight.step ge fe s t2 s2 -> t1 = t2 /\ s1 = s2.
Proof.
  intros ge fe s t1 s1 t2 s2 NB NE FD HS1 HS2. revert NB NE HS2.
  destruct HS1; intros NB NE HS2;
  repeat match goal with Hx: ?x = _ \/ ?x = _ |- _ => destruct Hx as [Hx|Hx]; subst x end;
  try solve [exfalso; eapply NB; reflexivity];
  try solve [exfalso; eapply NE; reflexivity];
  inversion HS2; subst;
  repeat match goal with Hx: _ = _ \/ _ = _ |- _ => destruct Hx as [Hx|Hx]; try discriminate Hx end;
  try (match goal with Hc: is_call_cont _ |- _ => solve [contradiction Hc | simpl in Hc; contradiction] end);
  repeat match goal with
  | A: Clight.eval_expr ?g ?e ?le ?m ?a ?v1, B: Clight.eval_expr ?g ?e ?le ?m ?a ?v2 |- _ =>
      pose proof (proj1 (eval_det g e le m) a v1 A v2 B); clear B; subst
  | A: Clight.eval_lvalue ?g ?e ?le ?m ?a ?b1 ?o1 ?f1, B: Clight.eval_lvalue ?g ?e ?le ?m ?a ?b2 ?o2 ?f2 |- _ =>
      let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
      destruct (proj2 (eval_det g e le m) a b1 o1 f1 A b2 o2 f2 B) as (E1 & E2 & E3); clear B; subst
  | A: Clight.eval_exprlist ?g ?e ?le ?m ?al ?tl ?v1, B: Clight.eval_exprlist ?g ?e ?le ?m ?al ?tl ?v2 |- _ =>
      pose proof (eval_exprlist_det g e le m al tl v1 A v2 B); clear B; subst
  | A: Clight.assign_loc ?ce ?ty ?m ?b ?o ?bf ?v ?m1, B: Clight.assign_loc ?ce ?ty ?m ?b ?o ?bf ?v ?m2 |- _ =>
      pose proof (assign_loc_det ce ty m b o bf v m1 m2 A B); clear B; subst
  | A: classify_fun ?t = fun_case_f ?a1 ?b1 ?c1, B: classify_fun ?t = fun_case_f ?a2 ?b2 ?c2 |- _ =>
      let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
      assert (E1: a1 = a2) by congruence; assert (E2: b1 = b2) by congruence;
      assert (E3: c1 = c2) by congruence; clear B; subst
  | A: fe ?f ?va ?m ?e1 ?le1 ?m1, B: fe ?f ?va ?m ?e2 ?le2 ?m2 |- _ =>
      let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
      destruct (FD f va m e1 le1 m1 e2 le2 m2 A B) as (E1 & E2 & E3); clear B; subst
  | A: ?x = Some ?a, B: ?x = Some ?b |- _ =>
      let E := fresh "E" in assert (E: a = b) by congruence; clear B; subst
  end;
  first [split; reflexivity | split; congruence].
Qed.

(** A [SemK.stepK] step from a state that is not an [External] call is Clight's step. *)
Lemma stepK_clight_inv: forall (KT: Bridge.SemK.ktable) (fe: Bridge.Internalize.entry) (ge: genv) s t s',
  (forall ef targs tres cc vargs k m, s <> Callstate (External ef targs tres cc) vargs k m) ->
  Bridge.SemK.stepK KT fe ge s t s' -> Clight.step ge (fe ge) s t s'.
Proof.
  intros KT fe ge s t s' NE H. revert NE.
  destruct H as [s1 t1 s1' KF ST | ef targs tres cc vargs k m K t1 v m' KE KH]; intros NE;
    [exact ST | exfalso; exact (NE ef targs tres cc vargs k m eq_refl)].
Qed.

(** A [SemK.stepK] step from an [External] call: the external has no contract in the table,
    or the step returns by its contract. *)
Lemma stepK_ext_inv: forall (KT: Bridge.SemK.ktable) (fe: Bridge.Internalize.entry) (ge: genv)
    ef targs tres cc vargs k m t s',
  Bridge.SemK.stepK KT fe ge (Callstate (External ef targs tres cc) vargs k m) t s' ->
  KT ef = None \/ exists K v m', KT ef = Some K /\ K vargs m t v m' /\ s' = Returnstate v k m'.
Proof.
  intros KT fe ge ef targs tres cc vargs k m t s' H. inversion H; subst.
  - left. match goal with KF: Bridge.SemK.kfree _ _ |- _ => exact (KF _ _ _ _ _ _ _ eq_refl) end.
  - right. do 3 eexists. split; [eassumption | split; [eassumption | reflexivity]].
Qed.

(** No [SemK.stepK] step from a final state [Returnstate _ Kstop _]. *)
Lemma stuck_no_step: forall (KT: Bridge.SemK.ktable) (fe: Bridge.Internalize.entry) (ge: genv) v m t s',
  ~ Bridge.SemK.stepK KT fe ge (Returnstate v Kstop m) t s'.
Proof.
  intros KT fe ge v m t s' H.
  assert (ST0: Clight.step ge (fe ge) (Returnstate v Kstop m) t s')
    by (apply (stepK_clight_inv KT fe ge); [intros ? ? ? ? ? ? ? E; discriminate E | exact H]).
  inversion ST0.
Qed.

(** [s] is not an [Sbuiltin] state. *)
Definition state_ok (s: state) : bool :=
  match s with State _ (Sbuiltin _ _ _ _) _ _ _ _ => false | _ => true end.

Lemma state_ok_nb: forall s, state_ok s = true ->
  forall f optid ef tyargs al k e le m, s <> State f (Sbuiltin optid ef tyargs al) k e le m.
Proof. intros s SO f optid ef tyargs al k e le m E. subst s. cbn [state_ok] in SO. discriminate SO. Qed.

(** Every contract that [KT] gives an external that [oc] answers has [oc]'s answer as its one
    outcome. *)
Definition oc_exact (KT: Bridge.SemK.ktable) (oc: Bridge.ClightExec.oracle) : Prop :=
  forall ef vargs m t0 v0 m0 K t v m', oc ef vargs m = Some (t0, v0, m0) -> KT ef = Some K -> K vargs m t v m' ->
  t = t0 /\ v = v0 /\ m' = m0.

(** The core's specification has one outcome, [core_exec]'s (every symbol environment). *)
Lemma core_exec_alloc: forall (se: Senv.t) vargs m t v m',
  Bridge.LeanRuntimeContracts.alloc_init_sem Bridge.AllocModel.core_model_spec se vargs m t v m' ->
  forall n t0 v0 m0, vargs = Vint n :: nil -> core_exec n m = Some (t0, v0, m0) -> t = t0 /\ v = v0 /\ m' = m0.
Proof.
  intros se vargs m t v m' A. destruct A as [args sz l mm m1 b m2 SP AL ST].
  intros n t0 v0 m0 EV C. subst args.
  unfold Bridge.AllocModel.core_model_spec in SP. cbv beta iota in SP. injection SP as E1 E2. subst sz l.
  unfold Bridge.LeanRuntimeContracts.object_stores in ST. cbn [Bridge.LeanRuntimeContracts.store_list] in ST.
  ai_stores ST. injection ST as E. subst m2.
  unfold core_exec in C. rewrite AL in C. cbv beta iota in C.
  destruct (Bridge.ClightExec.store_x Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu n))) as [x1|] eqn:T1;
    cbv beta iota in C; [|discriminate C].
  destruct (Bridge.ClightExec.store_x Mint64 x1 b 0 (Vlong Int64.zero)) as [x2|] eqn:T2;
    cbv beta iota in C; [|discriminate C].
  destruct (Bridge.ClightExec.store_x Mint16unsigned x2 b 4 (Vint n)) as [x3|] eqn:T3;
    cbv beta iota in C; [|discriminate C].
  injection C as E1 E2 E3. subst t0 v0 m0.
  rewrite Bridge.ClightExec.store_x_eq in T1, T2, T3.
  change (Vlong Int64.zero) with (Vlong (Int64.repr 0)) in T2.
  split; [reflexivity | split; [reflexivity | congruence]].
Qed.

(** [core_oracle]'s answers are the one outcome of the core's contract in the model's table
    (every [ge] with [malloc_at ge]). *)
Lemma core_oracle_exact: forall (ge: genv), Bridge.AllocModel.malloc_at ge ->
  oc_exact (Bridge.SemK.kt_of (model_table ge)) core_oracle.
Proof.
  intros ge MA ef vargs m t0 v0 m0 K t v m' H KE KH. unfold core_oracle in H.
  destruct ef as [name sg | | | | | | | | | | | ]; cbv beta iota in H; try discriminate H.
  destruct vargs as [|w vargs]; cbv beta iota in H; [discriminate H|].
  destruct w as [| n | | | | ]; cbv beta iota in H; try discriminate H.
  destruct vargs; cbv beta iota in H; [|discriminate H].
  destruct (String.string_dec name "lean_alloc_small_object_core"%string) as [E|E]; cbv beta iota in H;
    [|discriminate H].
  subst name. rewrite (kt_core_sg ge sg) in KE. injection KE as EK. subst K.
  pose proof (proj2 (model_K_core ge MA (Genv.to_senv ge) _ _ _ _ _) KH) as A.
  exact (core_exec_alloc _ _ _ _ _ _ A n t0 v0 m0 eq_refl H).
Qed.

(** At a builtin-free state, every [SemK.stepK] step at [function_entry2] is [stepK_exec]'s
    answer: the same trace and the same state (every table [KT], every [ge], every sound
    oracle [ob], every [oc] that is sound and exact for [KT]). *)
Lemma stepK_exec_det: forall (KT: Bridge.SemK.ktable) (ge: genv) (ob oc: Bridge.ClightExec.oracle),
  Bridge.ClightExec.OracleSound ge ob -> oc_sound KT oc -> oc_exact KT oc ->
  forall s t0 s0 t s', state_ok s = true -> stepK_exec ge ob oc s = Some (t0, s0) ->
  Bridge.SemK.stepK KT function_entry2 ge s t s' -> t = t0 /\ s' = s0.
Proof.
  intros KT ge ob oc OB OC OX s t0 s0 t s' SO H ST.
  assert (NB: forall f optid ef tyargs al k e le m, s <> State f (Sbuiltin optid ef tyargs al) k e le m)
    by exact (state_ok_nb s SO).
  destruct s as [f st k e le m | [f|ef targs tres cc] vargs k m | v k m]; cbn [stepK_exec] in H.
  - assert (NE: forall ef targs tres cc vargs k1 m1, State f st k e le m <> Callstate (External ef targs tres cc) vargs k1 m1)
      by (intros ? ? ? ? ? ? ? E; discriminate E).
    assert (S1: Clight.step ge (function_entry2 ge) (State f st k e le m) t0 s0).
    { apply (step_entry_other ge (function_entry1 ge)); [intros ? ? ? ? E; discriminate E|].
      exact (Bridge.ClightExec.step1_exec_sound ge ob OB _ _ _ H). }
    pose proof (stepK_clight_inv KT function_entry2 ge _ t s' NE ST) as S2.
    exact (step_det ge (function_entry2 ge) _ _ _ _ _ NB NE (function_entry2_det ge) S2 S1).
  - destruct (entry2_exec ge f vargs m) as [[[e le] m1]|] eqn:EN; cbv beta iota in H; [|discriminate H].
    injection H as E1 E2. subst t0 s0.
    assert (NE: forall ef targs tres cc vargs1 k1 m2, Callstate (Internal f) vargs k m <> Callstate (External ef targs tres cc) vargs1 k1 m2)
      by (intros ? ? ? ? ? ? ? E; discriminate E).
    assert (S1: Clight.step ge (function_entry2 ge) (Callstate (Internal f) vargs k m) E0 (State f (fn_body f) k e le m1)).
    { apply step_internal_function. exact (entry2_exec_sound ge f vargs m e le m1 EN). }
    pose proof (stepK_clight_inv KT function_entry2 ge _ t s' NE ST) as S2.
    exact (step_det ge (function_entry2 ge) _ _ _ _ _ NB NE (function_entry2_det ge) S2 S1).
  - destruct (oc ef vargs m) as [[[t1 v1] m1]|] eqn:O; cbv beta iota in H; [|discriminate H].
    injection H as E1 E2. subst t0 s0.
    destruct (OC ef vargs m t1 v1 m1 O) as (K1 & KE1 & KH1).
    destruct (stepK_ext_inv KT function_entry2 ge ef targs tres cc vargs k m t s' ST) as [KN | (K & v & m' & KE & KH & ES)].
    + rewrite KN in KE1. discriminate KE1.
    + subst s'. destruct (OX ef vargs m t1 v1 m1 K t v m' O KE KH) as (Et & Ev & Em). subst. split; reflexivity.
  - assert (NE: forall ef targs tres cc vargs k1 m1, Returnstate v k m <> Callstate (External ef targs tres cc) vargs k1 m1)
      by (intros ? ? ? ? ? ? ? E; discriminate E).
    assert (S1: Clight.step ge (function_entry2 ge) (Returnstate v k m) t0 s0).
    { apply (step_entry_other ge (function_entry1 ge)); [intros ? ? ? ? E; discriminate E|].
      exact (Bridge.ClightExec.step1_exec_sound ge ob OB _ _ _ H). }
    pose proof (stepK_clight_inv KT function_entry2 ge _ t s' NE ST) as S2.
    exact (step_det ge (function_entry2 ge) _ _ _ _ _ NB NE (function_entry2_det ge) S2 S1).
Qed.

(** * K52's coverage at [Compopts.debug tt = false]

  [det_run] follows [stepK_exec]'s run from a state and checks that each state on it is
  builtin-free ([state_ok]), that each [External] call on it is answered (by [core_oracle]
  in [det_ok]: a call with no answer fails the check), and that the run ends at
  [Returnstate _ Kstop _].  [det_run_cover]: where the check holds, every state that
  [SemK.stepK KT function_entry2] reaches from the start (every run, every outcome of every
  contract in [KT]: [stepK_exec_det] makes each step the computed one) is not an external
  call or calls an external with a contract in [KT] (every [KT], [ge] and sound, exact
  oracles).  [det_ok_nodebug] computes the check on [export_simpl] at
  [Compopts.debug tt = false]; [simpl_cover_nodebug] is [simpl_cover p] there at every link
  [p] of the model with [export_simpl] ([initial_state_det]: its one initial state), and
  [export_simpl_layout_sim_nodebug] is K52 there.  At [Compopts.debug tt = true] the premise
  fails ([simpl_cover_debug_false]: a run reaches an [EF_debug] builtin, [reach_builtin]);
  K52 holds there by the last section's wider coverage ([ext_sim] at [EF_debug],
  [export_simpl_layout_sim_holds]). *)

(** [s] is a final state of Clight ([Returnstate _ Kstop _]). *)
Definition stuck_b (s: state) : bool :=
  match s with Returnstate _ Kstop _ => true | _ => false end.

(** At most [fuel] steps of [stepK_exec] from [s], each from a builtin-free state, ending at a
    final state. *)
Fixpoint det_run (ge: genv) (ob oc: Bridge.ClightExec.oracle) (fuel: nat) (s: state) : bool :=
  match fuel with
  | O => false
  | S n =>
      if state_ok s then
        match stepK_exec ge ob oc s with
        | Some (_, s1) => det_run ge ob oc n s1
        | None => stuck_b s
        end
      else false
  end.

(** Where [det_run] holds from [s], every state that [SemK.stepK KT function_entry2] reaches
    from [s] is not an external call or calls an external with a contract in [KT]. *)
Lemma det_run_cover: forall (KT: Bridge.SemK.ktable) (ge: genv) (ob oc: Bridge.ClightExec.oracle),
  Bridge.ClightExec.OracleSound ge ob -> oc_sound KT oc -> oc_exact KT oc ->
  forall s t x, Smallstep.star (Bridge.SemK.stepK KT function_entry2) ge s t x ->
  forall fuel, det_run ge ob oc fuel s = true -> Frontend.Transport.no_ext x \/ ~ Bridge.SemK.kfree KT x.
Proof.
  intros KT ge ob oc OB OC OX s t x R.
  induction R as [s2 | s2 t1 s3 t2 x2 t3 ST R IH TE]; intros fuel D;
    (destruct fuel as [|n]; cbn [det_run] in D; [discriminate D|]);
    (destruct (state_ok s2) eqn:SO; cbv beta iota in D; [|discriminate D]).
  - destruct s2 as [f st k e le m | [f|ef targs tres cc] vargs k m | v k m].
    + left. destruct st; try exact I; cbn [state_ok] in SO; discriminate SO.
    + left. exact I.
    + right. cbn [stepK_exec] in D.
      destruct (oc ef vargs m) as [[[t1 v1] m1]|] eqn:O; cbv beta iota in D;
        [|cbn [stuck_b] in D; discriminate D].
      intros KF. destruct (OC ef vargs m t1 v1 m1 O) as (K & KE & KH).
      rewrite (KF ef targs tres cc vargs k m eq_refl) in KE. discriminate KE.
    + left. exact I.
  - destruct (stepK_exec ge ob oc s2) as [[t0 s0]|] eqn:SE; cbv beta iota in D.
    + destruct (stepK_exec_det KT ge ob oc OB OC OX s2 t0 s0 t1 s3 SO SE ST) as [_ E].
      subst s0. exact (IH n D).
    + exfalso. destruct s2 as [f st k e le m | fd vargs k m | v k m]; cbn [stuck_b] in D; try discriminate D.
      destruct k; cbn [stuck_b] in D; try discriminate D.
      exact (stuck_no_step KT function_entry2 ge v m t1 s3 ST).
Qed.

(** The check from Clight's initial state of [q]. *)
Definition det_ok (q: Clight.program) (fuel: nat) : bool :=
  match Bridge.ClightExec.init_mem_exec q with
  | Some m0 =>
      match Bridge.ClightExec.initial_state_exec q m0 with
      | Some s0 => det_run (Clight.globalenv q) debug_oracle core_oracle fuel s0
      | None => false
      end
  | None => false
  end.

(** The check holds at [export_simpl] where [Compopts.debug tt = false] (computed). *)
Lemma det_ok_nodebug: Compopts.debug tt = false -> det_ok export_simpl 5000 = true.
Proof.
  intros D. pose proof export_simpl_ok as T. revert D T. generalize export_simpl as Q. intros Q D T.
  vm_compute in T. injection T as E. subst Q.
  revert D. destruct (Compopts.debug tt); intros D; [discriminate D | vm_compute; reflexivity].
Qed.

(** K52'S COVERAGE AT [Compopts.debug tt = false]: [simpl_cover p] at every link [p] of the
    model with [export_simpl] (every run of [SemK.stepK (model_kt p) function_entry2] from
    every initial state of [export_simpl], every outcome of the model's contracts). *)
Theorem simpl_cover_nodebug: Compopts.debug tt = false ->
  forall p, link Bridge.AllocModelC.prog export_simpl = Some p -> simpl_cover p.
Proof.
  intros D p L s0 t x I R.
  pose proof (det_ok_nodebug D) as C. unfold det_ok in C.
  destruct (Bridge.ClightExec.init_mem_exec export_simpl) as [m0|] eqn:M; cbv beta iota in C; [|discriminate C].
  destruct (Bridge.ClightExec.initial_state_exec export_simpl m0) as [s1|] eqn:S1; cbv beta iota in C;
    [|discriminate C].
  assert (M0: Genv.init_mem export_simpl = Some m0) by (rewrite <- Bridge.ClightExec.init_mem_exec_eq; exact M).
  pose proof (Bridge.ClightExec.initial_state_exec_sound export_simpl m0 s1 M0 S1) as I1.
  rewrite (initial_state_det export_simpl s0 s1 I I1) in R.
  exact (det_run_cover (model_kt p) (Clight.globalenv export_simpl) debug_oracle core_oracle
    (debug_oracle_sound _) (core_oracle_K (Clight.globalenv p) (malloc_at_link export_simpl p L))
    (core_oracle_exact (Clight.globalenv p) (malloc_at_link export_simpl p L)) s1 t x R 5000 C).
Qed.

(** K52 AT [Compopts.debug tt = false]: [export_simpl_layout_sim] there ([simpl_layout_of_cover]
    at [simpl_cover_nodebug]). *)
Theorem export_simpl_layout_sim_nodebug: Compopts.debug tt = false -> export_simpl_layout_sim.
Proof. intros D. apply simpl_layout_of_cover. exact (simpl_cover_nodebug D). Qed.

(** At most [fuel] steps of [stepK_exec] from [s], to a state that is an [Sbuiltin]. *)
Fixpoint reach_builtin (ge: genv) (ob oc: Bridge.ClightExec.oracle) (fuel: nat) (s: state) : bool :=
  match fuel with
  | O => false
  | S n =>
      if state_ok s then
        match stepK_exec ge ob oc s with
        | Some (_, s1) => reach_builtin ge ob oc n s1
        | None => false
        end
      else true
  end.

Lemma reach_builtin_sound: forall (KT: Bridge.SemK.ktable) (ge: genv) (ob oc: Bridge.ClightExec.oracle),
  Bridge.ClightExec.OracleSound ge ob -> oc_sound KT oc ->
  forall fuel s, reach_builtin ge ob oc fuel s = true ->
  exists t x, Smallstep.star (Bridge.SemK.stepK KT function_entry2) ge s t x /\ state_ok x = false.
Proof.
  intros KT ge ob oc OB OC fuel. induction fuel as [|n IH]; intros s D; cbn [reach_builtin] in D; [discriminate D|].
  destruct (state_ok s) eqn:SO; cbv beta iota in D.
  - destruct (stepK_exec ge ob oc s) as [[t1 s1]|] eqn:SE; cbv beta iota in D; [|discriminate D].
    destruct (IH s1 D) as (t2 & x & R & X).
    exists (t1 ** t2), x. split; [|exact X].
    eapply star_step; [exact (stepK_exec_sound KT ge ob oc OB OC s t1 s1 SE) | exact R | reflexivity].
  - exists E0, s. split; [apply star_refl | exact SO].
Qed.

(** At an [Sbuiltin] state, [simpl_cover]'s disjunction is false (every table). *)
Lemma state_ok_false: forall (KT: Bridge.SemK.ktable) x, state_ok x = false ->
  ~ (Frontend.Transport.no_ext x \/ ~ Bridge.SemK.kfree KT x).
Proof.
  intros KT x SO [NX | NK].
  - destruct x as [f st k e le m | fd vargs k m | v k m]; cbn [state_ok] in SO; try discriminate SO.
    destruct st; cbn [state_ok] in SO; try discriminate SO. exact NX.
  - apply NK. intros ef targs tres cc vargs k m E. subst x. cbn [state_ok] in SO. discriminate SO.
Qed.

(** The run from Clight's initial state of [q] reaches a builtin. *)
Definition builtin_ok (q: Clight.program) (fuel: nat) : bool :=
  match Bridge.ClightExec.init_mem_exec q with
  | Some m0 =>
      match Bridge.ClightExec.initial_state_exec q m0 with
      | Some s0 => reach_builtin (Clight.globalenv q) debug_oracle core_oracle fuel s0
      | None => false
      end
  | None => false
  end.

Lemma builtin_ok_debug: Compopts.debug tt = true -> builtin_ok export_simpl 5000 = true.
Proof.
  intros D. pose proof export_simpl_ok as T. revert D T. generalize export_simpl as Q. intros Q D T.
  vm_compute in T. injection T as E. subst Q.
  revert D. destruct (Compopts.debug tt); intros D; [vm_compute; reflexivity | discriminate D].
Qed.

(** THE DEBUG-ENABLED CASE: at [Compopts.debug tt = true], [simpl_cover p] is false at every
    link [p] of the model with [export_simpl]: its run reaches one of SimplLocals' [EF_debug]
    builtins (CompCert's cfrontend/SimplLocals.v).  [simpl_layout_of_cover] does not give K52
    there; [export_simpl_layout_sim_holds] does (the next section). *)
Theorem simpl_cover_debug_false: Compopts.debug tt = true ->
  forall p, link Bridge.AllocModelC.prog export_simpl = Some p -> ~ simpl_cover p.
Proof.
  intros D p L CV. pose proof (builtin_ok_debug D) as C. unfold builtin_ok in C.
  destruct (Bridge.ClightExec.init_mem_exec export_simpl) as [m0|] eqn:M; cbv beta iota in C; [|discriminate C].
  destruct (Bridge.ClightExec.initial_state_exec export_simpl m0) as [s0|] eqn:S0; cbv beta iota in C;
    [|discriminate C].
  assert (M0: Genv.init_mem export_simpl = Some m0) by (rewrite <- Bridge.ClightExec.init_mem_exec_eq; exact M).
  pose proof (Bridge.ClightExec.initial_state_exec_sound export_simpl m0 s0 M0 S0) as I0.
  destruct (reach_builtin_sound (model_kt p) (Clight.globalenv export_simpl) debug_oracle core_oracle
    (debug_oracle_sound _) (core_oracle_K (Clight.globalenv p) (malloc_at_link export_simpl p L)) 5000 s0 C)
    as (t & x & R & X).
  exact (state_ok_false (model_kt p) x X (CV s0 t x I0 R)).
Qed.

(** * K52 at both values of [Compopts.debug]

  At [Compopts.debug tt = true] SimplLocals' [EF_debug] builtins are in [export_simpl]'s code
  and [simpl_cover] fails ([simpl_cover_debug_false]).  This section steps over them in place
  of excluding them.  CompCert's [external_call (EF_debug _ _ _)] is [extcall_debug_sem]
  (CompCert's common/Events.v), whose one rule gives the trace [E0], the result [Vundef] and
  the same memory at every argument list and memory of every environment, so:
  - [ext_sim_debug]: every [EF_debug] meets Transport.v's [ext_sim] at the injection itself
    (every two programs, every set of names and every flags); [Transport.step_adm] steps such a
    builtin along [Transport.match_states], and [model_step_match_dbg] is [model_step_match]
    with those states added ([cover_dbg]: a state that is not an external call, or calls an
    external with a contract in the table, or is at an [EF_debug] builtin, [is_debug]);
  - [step_debug_inv]: Clight's step at an [EF_debug] builtin has one outcome (trace [E0], the
    statement [Sskip], the optional temporary set to [Vundef], the memory unchanged; every [ge]
    and every entry), so [stepK_exec_det_dbg] extends [stepK_exec_det] to those states
    ([state_ok_dbg]);
  - [det_run_dbg] is [det_run] at [state_ok_dbg]; [det_run_dbg_cover]: where it holds from a
    state, [cover_dbg] holds at every state that [SemK.stepK KT function_entry2] reaches from it
    (every table [KT], every [ge], every sound oracle for the builtins and every sound, exact
    oracle for the externals); [det_ok_dbg_simpl] computes the check at [export_simpl] at both
    values of [Compopts.debug] ([export_simpl_ok]'s output, then each value, as
    [export_simpl_run_ok] does);
  - [simpl_cover_dbg_all]: [simpl_cover_dbg p] at every link [p] of the model with
    [export_simpl]; [simpl_layout_of_cover_dbg]: K52 from it, as [simpl_layout_of_cover] from
    [simpl_cover]; [export_simpl_layout_sim_holds]: K52 with no premise (its proof names the
    Parameter [Compopts.debug] only in that case split, so it holds at each value, without
    K54); [export_simpl_runs_as_link]: [export_simpl_runs_as_link_of_layout]'s conclusion with
    no premise.
  No new premise.  Scope: K52 is about one program, [export_simpl] (every run of it under the
  model's contracts, at every link of the model with it); [ext_sim_debug], [step_debug_inv],
  [stepK_exec_det_dbg], [det_run_dbg_cover] and [model_step_match_dbg] hold at every program. *)

(** [s] is at one of SimplLocals' debug builtins: an [Sbuiltin] of an [EF_debug]. *)
Definition is_debug (s: state) : bool :=
  match s with State _ (Sbuiltin _ (EF_debug _ _ _) _ _) _ _ _ _ => true | _ => false end.

Lemma is_debug_inv: forall s, is_debug s = true ->
  exists f optid kind txt targs tyargs al k e le m,
    s = State f (Sbuiltin optid (EF_debug kind txt targs) tyargs al) k e le m.
Proof.
  intros s D.
  destruct s as [f st k e le m | fd vargs k m | v k m]; try discriminate D.
  destruct st; try discriminate D.
  match goal with D: context [Sbuiltin _ ?ef _ _] |- _ => destruct ef; try discriminate D end.
  do 11 eexists. reflexivity.
Qed.

(** EVERY [EF_debug] MEETS [Transport.ext_sim] (every flags [BOK] and [XOK], every two programs,
    every set [S]): its one outcome is the target's at the related arguments and memory, with
    the injection unchanged. *)
Lemma ext_sim_debug: forall (BOK XOK: external_function -> Prop) (src tgt: Clight.program) (S: ident -> bool)
    kind txt targs,
  Frontend.Transport.ext_sim BOK XOK src tgt S (EF_debug kind txt targs).
Proof.
  intros BOK XOK src tgt S kind txt targs j vargs m t vres m' tvargs tm GM NB MI VL EC.
  cbn [external_call] in EC. inversion EC; subst.
  exists j, Vundef, tm. split; [cbn [external_call]; apply extcall_debug_sem_intro|].
  split; [exact GM|]. split; [exact MI|]. split; [constructor|].
  split; [apply inject_incr_refl | apply Ple_refl].
Qed.

(** [model_step_match]'s states, and the states at an [EF_debug] builtin. *)
Definition cover_dbg (KT: Bridge.SemK.ktable) (s: state) : Prop :=
  Frontend.Transport.no_ext s \/ ~ Bridge.SemK.kfree KT s \/ is_debug s = true.

(** ONE STEP, WITH THE DEBUG BUILTINS: [model_step_match] at every state of [cover_dbg] (every
    link [p] of the model, every two programs with the same composite environment, the set of
    every name and the flags [fun _ => True]); at an [EF_debug] builtin by [Transport.step_adm]
    at [ext_sim_debug] (the builtin's step does not read the entry, [step_entry_other]). *)
Theorem model_step_match_dbg: forall tp p (src tgt: Clight.program),
  link Bridge.AllocModelC.prog tp = Some p -> prog_comp_env tgt = prog_comp_env src ->
  forall s ts t s',
  Frontend.Transport.match_states (fun _ => True) (fun _ => True) src tgt (fun _ => true) s ts ->
  Bridge.SemK.stepK (model_kt p) function_entry2 (Clight.globalenv src) s t s' ->
  cover_dbg (model_kt p) s ->
  exists ts', Bridge.SemK.stepK (model_kt p) function_entry2 (Clight.globalenv tgt) ts t ts' /\
    Frontend.Transport.match_states (fun _ => True) (fun _ => True) src tgt (fun _ => true) s' ts'.
Proof.
  intros tp p src tgt L CE s ts t s' MS ST CV. unfold cover_dbg in CV.
  destruct CV as [NX | [NK | D]].
  - exact (model_step_match tp p src tgt L CE s ts t s' MS ST (or_introl NX)).
  - exact (model_step_match tp p src tgt L CE s ts t s' MS ST (or_intror NK)).
  - destruct (is_debug_inv s D) as (f & optid & kind & txt & targs & tyargs & al & k & e & le & m & ES).
    subst s.
    assert (NE: forall ef targs1 tres cc vargs k1 m1,
      State f (Sbuiltin optid (EF_debug kind txt targs) tyargs al) k e le m <>
      Callstate (External ef targs1 tres cc) vargs k1 m1)
      by (intros ? ? ? ? ? ? ? E; discriminate E).
    assert (NI: forall f1 vargs1 k1 m1,
      State f (Sbuiltin optid (EF_debug kind txt targs) tyargs al) k e le m <> Callstate (Internal f1) vargs1 k1 m1)
      by (intros ? ? ? ? E; discriminate E).
    pose proof (stepK_clight_inv (model_kt p) function_entry2 (Clight.globalenv src) _ t s' NE ST) as S2.
    destruct (Frontend.Transport.step_adm (fun _ => True) (fun _ => True) src tgt (fun _ => true) CE _ ts MS t s'
        (step_entry_other _ _ _ _ _ _ NI S2)
        (ext_sim_debug (fun _ => True) (fun _ => True) src tgt (fun _ => true) kind txt targs))
      as (ts' & A & B).
    exists ts'. split; [|exact B].
    apply Bridge.SemK.stepK_clight.
    + refine (match_kfree _ _ _ _ _ _ _ ts MS _). intros ? ? ? ? ? ? ? E. discriminate E.
    + change (Clight.step (Clight.globalenv tgt) (function_entry2 (Clight.globalenv tgt)) ts t ts').
      eapply step_entry_other; [| exact A].
      intros f1 vargs1 k1 m1 E. subst ts. inversion MS.
Qed.

(** [simpl_cover] with the debug builtins: every state that [SemK.stepK (model_kt p)
    function_entry2] reaches from an initial state of [export_simpl] is in [cover_dbg]. *)
Definition simpl_cover_dbg (p: Clight.program) : Prop :=
  forall s0 t x, Clight.initial_state export_simpl s0 ->
    Smallstep.star (Bridge.SemK.stepK (model_kt p) function_entry2) (Clight.globalenv export_simpl) s0 t x ->
    cover_dbg (model_kt p) x.

(** K52 FROM [simpl_cover_dbg]: [simpl_layout_of_cover]'s proof at [model_step_match_dbg]. *)
Theorem simpl_layout_of_cover_dbg:
  (forall p, link Bridge.AllocModelC.prog export_simpl = Some p -> simpl_cover_dbg p) ->
  export_simpl_layout_sim.
Proof.
  intros H p L. pose proof (simpl_comp_env p L) as CE. pose proof (H p L) as CV.
  apply (@Bridge.BackendCertificateSemantics.Lean_forward_simulation
    (Bridge.SemK.sem_K (model_kt p) function_entry2 export_simpl)
    (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p)) unit (fun _ _ => False)
    (fun _ s ts => Frontend.Transport.match_states (fun _ => True) (fun _ => True) export_simpl (unlinked p) (fun _ => true) s ts /\
       exists s0 t, Clight.initial_state export_simpl s0 /\
         Smallstep.star (Bridge.SemK.stepK (model_kt p) function_entry2) (Clight.globalenv export_simpl) s0 t s)).
  - intros a. constructor. intros b F. destruct F.
  - intros s0 I0. destruct (simpl_initial_match p L s0 I0) as (ts0 & A & B).
    exists tt, ts0. split; [exact A | split; [exact B | exists s0, E0; split; [exact I0 | apply star_refl]]].
  - intros _ s ts r [MS _] F. change (Clight.final_state s r) in F. revert MS. destruct F as [r0 m0]. intros MS.
    remember (Returnstate (Vint r0) Kstop m0) as s1 eqn:ES. revert ES.
    destruct MS as [ | | j v k m tv tk tm e GM MI NB VI MC]; intros ES; try discriminate ES.
    injection ES as E1 E2 E3. subst v k m.
    inv VI. inv MC. exact (final_state_intro r0 tm).
  - intros _ s s' ts t ST [MS (s0 & t0 & I0 & R)].
    destruct (model_step_match_dbg export_simpl p export_simpl (unlinked p) L CE s ts t s' MS ST (CV s0 t0 s I0 R))
      as (ts' & A & B).
    exists tt, ts', 1%nat. split.
    + eapply starN_step; [exact A | apply starN_refl | rewrite E0_right; reflexivity].
    + split; [left; exact (le_n 1) | split; [exact B | exists s0, (t0 ** t); split; [exact I0 |]]].
      eapply star_right; [exact R | exact ST | reflexivity].
Qed.

(** CLIGHT'S STEP AT AN [EF_debug] BUILTIN has one outcome (every [ge], every entry [fe]): the
    trace [E0] and [Sskip] with the optional temporary set to [Vundef], in the same memory. *)
Lemma step_debug_inv: forall (ge: genv) (fe: function -> list val -> mem -> env -> temp_env -> mem -> Prop)
    f optid kind txt targs tyargs al k e le m t s',
  Clight.step ge fe (State f (Sbuiltin optid (EF_debug kind txt targs) tyargs al) k e le m) t s' ->
  t = E0 /\ s' = State f Sskip k e (set_opttemp optid Vundef le) m.
Proof.
  intros ge fe f optid kind txt targs tyargs al k e le m t s' H.
  inversion H; subst; repeat match goal with Hx: _ = _ \/ _ = _ |- _ => destruct Hx as [Hx|Hx]; discriminate Hx end.
  match goal with EC: external_call _ _ _ _ _ _ _ |- _ => cbn [external_call] in EC; inversion EC; subst end.
  split; reflexivity.
Qed.

(** [s] is builtin-free ([state_ok]) or at an [EF_debug] builtin. *)
Definition state_ok_dbg (s: state) : bool := state_ok s || is_debug s.

(** [stepK_exec_det] at the states of [state_ok_dbg] (every table [KT], every [ge], every sound
    oracle [ob], every [oc] that is sound and exact for [KT]). *)
Lemma stepK_exec_det_dbg: forall (KT: Bridge.SemK.ktable) (ge: genv) (ob oc: Bridge.ClightExec.oracle),
  Bridge.ClightExec.OracleSound ge ob -> oc_sound KT oc -> oc_exact KT oc ->
  forall s t0 s0 t s', state_ok_dbg s = true -> stepK_exec ge ob oc s = Some (t0, s0) ->
  Bridge.SemK.stepK KT function_entry2 ge s t s' -> t = t0 /\ s' = s0.
Proof.
  intros KT ge ob oc OB OC OX s t0 s0 t s' SO H ST. unfold state_ok_dbg in SO.
  destruct (state_ok s) eqn:SK; cbn [orb] in SO.
  - exact (stepK_exec_det KT ge ob oc OB OC OX s t0 s0 t s' SK H ST).
  - destruct (is_debug_inv s SO) as (f & optid & kind & txt & targs & tyargs & al & k & e & le & m & ES).
    subst s.
    assert (NE: forall ef targs1 tres cc vargs k1 m1,
      State f (Sbuiltin optid (EF_debug kind txt targs) tyargs al) k e le m <>
      Callstate (External ef targs1 tres cc) vargs k1 m1)
      by (intros ? ? ? ? ? ? ? E; discriminate E).
    pose proof (stepK_exec_sound KT ge ob oc OB OC _ _ _ H) as S1.
    destruct (step_debug_inv ge (function_entry2 ge) f optid kind txt targs tyargs al k e le m t0 s0
      (stepK_clight_inv KT function_entry2 ge _ _ _ NE S1)) as [E1 E2].
    destruct (step_debug_inv ge (function_entry2 ge) f optid kind txt targs tyargs al k e le m t s'
      (stepK_clight_inv KT function_entry2 ge _ _ _ NE ST)) as [E3 E4].
    split; congruence.
Qed.

(** [det_run] at [state_ok_dbg]: at most [fuel] steps of [stepK_exec] from [s], each from a
    state that is builtin-free or at an [EF_debug] builtin, ending at a final state. *)
Fixpoint det_run_dbg (ge: genv) (ob oc: Bridge.ClightExec.oracle) (fuel: nat) (s: state) : bool :=
  match fuel with
  | O => false
  | S n =>
      if state_ok_dbg s then
        match stepK_exec ge ob oc s with
        | Some (_, s1) => det_run_dbg ge ob oc n s1
        | None => stuck_b s
        end
      else false
  end.

(** Where [det_run_dbg] holds from [s], every state that [SemK.stepK KT function_entry2]
    reaches from [s] is in [cover_dbg KT]. *)
Lemma det_run_dbg_cover: forall (KT: Bridge.SemK.ktable) (ge: genv) (ob oc: Bridge.ClightExec.oracle),
  Bridge.ClightExec.OracleSound ge ob -> oc_sound KT oc -> oc_exact KT oc ->
  forall s t x, Smallstep.star (Bridge.SemK.stepK KT function_entry2) ge s t x ->
  forall fuel, det_run_dbg ge ob oc fuel s = true -> cover_dbg KT x.
Proof.
  intros KT ge ob oc OB OC OX s t x R.
  induction R as [s2 | s2 t1 s3 t2 x2 t3 ST R IH TE]; intros fuel D;
    (destruct fuel as [|n]; cbn [det_run_dbg] in D; [discriminate D|]);
    (destruct (state_ok_dbg s2) eqn:SO; cbv beta iota in D; [|discriminate D]).
  - unfold cover_dbg. unfold state_ok_dbg in SO.
    destruct (state_ok s2) eqn:SK; cbn [orb] in SO; [|right; right; exact SO].
    destruct s2 as [f st k e le m | [f|ef targs tres cc] vargs k m | v k m].
    + left. destruct st; try exact I; cbn [state_ok] in SK; discriminate SK.
    + left. exact I.
    + right. left. cbn [stepK_exec] in D.
      destruct (oc ef vargs m) as [[[t1 v1] m1]|] eqn:O; cbv beta iota in D;
        [|cbn [stuck_b] in D; discriminate D].
      intros KF. destruct (OC ef vargs m t1 v1 m1 O) as (K & KE & KH).
      rewrite (KF ef targs tres cc vargs k m eq_refl) in KE. discriminate KE.
    + left. exact I.
  - destruct (stepK_exec ge ob oc s2) as [[t0 s0]|] eqn:SE; cbv beta iota in D.
    + destruct (stepK_exec_det_dbg KT ge ob oc OB OC OX s2 t0 s0 t1 s3 SO SE ST) as [_ E].
      subst s0. exact (IH n D).
    + exfalso. destruct s2 as [f st k e le m | fd vargs k m | v k m]; cbn [stuck_b] in D; try discriminate D.
      destruct k; cbn [stuck_b] in D; try discriminate D.
      exact (stuck_no_step KT function_entry2 ge v m t1 s3 ST).
Qed.

(** The check from Clight's initial state of [q]. *)
Definition det_ok_dbg (q: Clight.program) (fuel: nat) : bool :=
  match Bridge.ClightExec.init_mem_exec q with
  | Some m0 =>
      match Bridge.ClightExec.initial_state_exec q m0 with
      | Some s0 => det_run_dbg (Clight.globalenv q) debug_oracle core_oracle fuel s0
      | None => false
      end
  | None => false
  end.

(** The check holds at [export_simpl] at both values of [Compopts.debug] (computed). *)
Lemma det_ok_dbg_simpl: det_ok_dbg export_simpl 5000 = true.
Proof.
  pose proof export_simpl_ok as T. revert T. generalize export_simpl as Q. intros Q T.
  vm_compute in T. injection T as E. subst Q.
  destruct (Compopts.debug tt); vm_compute; reflexivity.
Qed.

(** K52'S COVERAGE WITH THE DEBUG BUILTINS: [simpl_cover_dbg p] at every link [p] of the model
    with [export_simpl] (every run of [SemK.stepK (model_kt p) function_entry2] from every
    initial state of [export_simpl], every outcome of the model's contracts), with no premise. *)
Theorem simpl_cover_dbg_all: forall p, link Bridge.AllocModelC.prog export_simpl = Some p -> simpl_cover_dbg p.
Proof.
  intros p L s0 t x I R.
  pose proof det_ok_dbg_simpl as C. unfold det_ok_dbg in C.
  destruct (Bridge.ClightExec.init_mem_exec export_simpl) as [m0|] eqn:M; cbv beta iota in C; [|discriminate C].
  destruct (Bridge.ClightExec.initial_state_exec export_simpl m0) as [s1|] eqn:S1; cbv beta iota in C;
    [|discriminate C].
  assert (M0: Genv.init_mem export_simpl = Some m0) by (rewrite <- Bridge.ClightExec.init_mem_exec_eq; exact M).
  pose proof (Bridge.ClightExec.initial_state_exec_sound export_simpl m0 s1 M0 S1) as I1.
  rewrite (initial_state_det export_simpl s0 s1 I I1) in R.
  exact (det_run_dbg_cover (model_kt p) (Clight.globalenv export_simpl) debug_oracle core_oracle
    (debug_oracle_sound _) (core_oracle_K (Clight.globalenv p) (malloc_at_link export_simpl p L))
    (core_oracle_exact (Clight.globalenv p) (malloc_at_link export_simpl p L)) s1 t x R 5000 C).
Qed.

(** K52 HOLDS: [export_simpl_layout_sim], with no premise ([simpl_layout_of_cover_dbg] at
    [simpl_cover_dbg_all]); at both values of [Compopts.debug]. *)
Theorem export_simpl_layout_sim_holds: export_simpl_layout_sim.
Proof. exact (simpl_layout_of_cover_dbg simpl_cover_dbg_all). Qed.

(** K52'S CONSUMER WITH NO PREMISE: [export_simpl_runs_as_link_of_layout] at
    [export_simpl_layout_sim_holds]: SimplLocals' output [export_simpl] of [export_named], run
    with the model's contracts in the step, is simulated by its link with the model
    ([Clight.semantics2 p]) as a [lean_forward_simulation]. *)
Theorem export_simpl_runs_as_link:
  SimplLocals.transf_program export_named = OK export_simpl /\
  exists p, link Bridge.AllocModelC.prog export_simpl = Some p /\
  Bridge.BackendCertificateSemantics.lean_forward_simulation
    (Bridge.SemK.sem_K (model_kt p) function_entry2 export_simpl) (Clight.semantics2 p).
Proof. exact (export_simpl_runs_as_link_of_layout export_simpl_layout_sim_holds). Qed.

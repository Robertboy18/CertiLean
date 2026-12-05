(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** FIXED COPY of the first form of audit/compcert/AllocLink.v, with its code unchanged below this header
  (compose/alloc-link.sh checks the SHA-256 of the text after the header).  It is kept to show
  why K52 does not take CompCert's [forward_simulation]: in this form K52 is false.
  compose/alloc-link.sh compiles it in its own directory (logical name Bridge) over the fixed
  copies of the first form of the model, frozen/AllocModel.v and the clightgen output of
  frozen/alloc_model.c (clightgen without lean.h), so each name here has its meaning in that
  form: [export_named] is the export renamed to clightgen's identifiers with the export's own
  tag of lean.h's [lean_object] (audit/compcert/AllocLink.v's [export_ids]), and
  [Bridge.AllocModelC] is the model whose [lean_alloc_small_object_core] is
  [unsigned -> void *].  The other files it requires are the ones of audit/compcert.  The
  comments below this header describe that form.  Its
  [export_layout_sim] (K52 at CompCert's [forward_simulation]) is false: [export_layout_false],
  frozen/AllocLinkFalse.v.
  (end of the frozen-copy header) *)
(** * The C model of the allocator linked with ccomp's export of a Lean program

  AllocModel.v proves K38 ([HelperCtor.alloc_ctor_externals]) at [model_sem_at ge k], the runs of
  the three Clight functions of audit/runtime/alloc-model/alloc_model.c in a Clight global
  environment [ge], at every [ge] with [malloc_at ge] (its symbol [malloc] is CompCert's own
  [EF_malloc]).  This file builds such a [ge] with CompCert's linker ([Linking.link] at
  [Ctypes.Linker_program], the link of ccomp's separate compilation):
  - [linkorder_keeps], [link_keeps]: in every link [p] of [AllocModelC.prog] with a program [tp],
    a function of [AllocModelC.prog] that [linkorder] leaves as it is (an internal function, or
    an external other than [EF_external]) is the function at its symbol in [p]'s global
    environment;
  - [malloc_at_link], [model_found_link]: hence at every link [p] with every [tp],
    [malloc_at (globalenv p)] and the model's three functions at their symbols;
    [alloc_ctor_externals_link]: K38 at [model_sem_at (globalenv p) k], for every [tp], [p] and
    caller continuation [k] ([AllocModel.alloc_ctor_externals_at]);
  - [export_named]: ccomp's export of WrapOfWrap.c ([HelperExports.ExportWrapOfWrap.prog], the
    program of FrontendTable and SemKWrapOf: WrapOf.c's [wrap] and [wrapOf], lean.h's helpers and
    [main]) with each identifier renamed by the export's own name table
    ([Bridge.NamesWrapOfWrap.names]) to clightgen's identifier of the same name
    ([ident_of_string], the [$"..."] of AllocModelC.v) by [Globals.rename_prog];
    [export_named_idents]: the renaming is the one of the table at every global (computed); the
    export declares [lean_alloc_small_object_core], [lean_inc_heartbeat] and [mi_malloc] as
    [EF_external] and has no [malloc];
  - [link_program_some]: [Ctypes.link_program] of two programs whose definitions and composite
    types link; [alloc_link_exists] (computed): the link of [AllocModelC.prog] with
    [export_named] exists;
    [alloc_link_wrapof]: at it, [malloc_at], the model's three functions at the export's names of
    its three externals, every internal function of the export at its symbol
    ([export_found_link]) and K38 at the linked runs.
  The last four sections: [export_named] runs as [ExportWrapOfWrap.prog]
  ([export_named_runs_as]: [check_rn_runs_as] at computed checks); K49 at the link
  ([alloc_link_null_branch]); at every link [p] of the model in which no other external has one
  of the model's three names, [p] simulates [unlinked p] (the three functions as externals of
  their names) run with [model_sem_at] of the link in the step ([link_runs_at_model], from
  [SemK.internalize_K]; [export_link_runs_at_model] at [export_named]).  Not proved here
  (CompCert proves no linking theorem for Clight): [export_layout_sim], that [export_named] run
  with the same contracts is simulated by [unlinked p], which differs from it in the layout
  only (the link's definition order and the model's [malloc]); [export_runs_as_link_of_layout]
  is the link's simulation of the export given it.  The other direction (every run of the link
  is a run of the export) also needs Clight's determinacy, which CompCert does not prove. *)
From Stdlib Require Import String List ZArith.
From compcert Require Import Coqlib Maps Errors AST Linking Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight Clightdefs.
Require Bridge.AllocModelC Bridge.AllocModel Bridge.HelperCtor Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require HelperExports.ExportWrapOfWrap Bridge.NamesWrapOfWrap Bridge.Internalize Bridge.LeanHeaderConstants.
Require Frontend.FrontendCompare Frontend.Temps Frontend.Globals.
Require Bridge.SemK Bridge.CallsAdmitted.

Local Transparent Linker_program Linker_prog Linker_def Linker_fundef.

(** ** Every link of the model keeps its functions *)

Lemma linkorder_gfun: forall (fd: Clight.fundef) (gd: globdef Clight.fundef type),
  linkorder (Gfun fd) gd -> exists fd', gd = Gfun fd' /\ linkorder fd fd'.
Proof.
  intros fd gd L.
  first [inversion L; subst; eexists; split; [reflexivity | eassumption] |
         change (linkorder_def (Gfun fd) gd) in L; inversion L; subst; eexists;
           split; [reflexivity | eassumption]].
Qed.

Lemma linkorder_internal: forall (f: function) (fd': Clight.fundef),
  linkorder (Internal f) fd' -> fd' = Internal f.
Proof.
  intros f fd' L.
  first [inversion L; subst; reflexivity |
         change (linkorder_fundef (Internal f) fd') in L; inversion L; subst; reflexivity].
Qed.

Lemma linkorder_malloc: forall targs tres cc (fd': Clight.fundef),
  linkorder (External EF_malloc targs tres cc) fd' -> fd' = External EF_malloc targs tres cc.
Proof.
  intros targs tres cc fd' L.
  first [inversion L; subst; reflexivity |
         change (linkorder_fundef (External EF_malloc targs tres cc) fd') in L; inversion L; subst;
           reflexivity].
Qed.

(** A function of [p1] that [linkorder] leaves as it is, is at its symbol in every program
    [p] above [p1] ([linkorder p1 p]). *)
Lemma linkorder_keeps: forall (p1 p: Clight.program) id fd,
  linkorder p1 p ->
  (prog_defmap (program_of_program p1)) ! id = Some (Gfun fd) ->
  (forall fd', linkorder fd fd' -> fd' = fd) ->
  Bridge.HelperCtor.found (Clight.globalenv p) id fd.
Proof.
  intros p1 p id fd [LO _] D U.
  destruct (prog_defmap_linkorder _ _ _ _ LO D) as (gd & D2 & LD).
  destruct (linkorder_gfun _ _ LD) as (fd' & -> & LF).
  rewrite (U fd' LF) in D2.
  destruct (proj1 (Genv.find_def_symbol _ _ _) D2) as (b & S & F).
  exists b. split; [exact S | exact (proj2 (Genv.find_funct_ptr_iff _ _ _) F)].
Qed.

Lemma link_keeps: forall (tp p: Clight.program) id fd,
  link Bridge.AllocModelC.prog tp = Some p ->
  (prog_defmap (program_of_program Bridge.AllocModelC.prog)) ! id = Some (Gfun fd) ->
  (forall fd', linkorder fd fd' -> fd' = fd) ->
  Bridge.HelperCtor.found (Clight.globalenv p) id fd.
Proof.
  intros tp p id fd L. exact (linkorder_keeps _ _ id fd (proj1 (link_linkorder _ _ _ L))).
Qed.

(** [malloc] stays CompCert's [EF_malloc] in every link of the model. *)
Theorem malloc_at_link: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  Bridge.AllocModel.malloc_at (Clight.globalenv p).
Proof.
  intros tp p L. unfold Bridge.AllocModel.malloc_at.
  eapply link_keeps; [exact L | vm_compute; reflexivity | apply linkorder_malloc].
Qed.

(** The model's three functions are at their symbols in every link of the model. *)
Theorem model_found_link: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  Bridge.HelperCtor.found (Clight.globalenv p) Bridge.AllocModelC._lean_alloc_small_object_core
    (Internal Bridge.AllocModelC.f_lean_alloc_small_object_core) /\
  Bridge.HelperCtor.found (Clight.globalenv p) Bridge.AllocModelC._lean_inc_heartbeat
    (Internal Bridge.AllocModelC.f_lean_inc_heartbeat) /\
  Bridge.HelperCtor.found (Clight.globalenv p) Bridge.AllocModelC._mi_malloc
    (Internal Bridge.AllocModelC.f_mi_malloc).
Proof.
  intros tp p L.
  split; [|split];
    (eapply link_keeps; [exact L | vm_compute; reflexivity | apply linkorder_internal]).
Qed.

(** K38 at the model's runs in every link of the model, back to every caller continuation. *)
Theorem alloc_ctor_externals_link: forall tp p k, link Bridge.AllocModelC.prog tp = Some p ->
  is_call_cont k ->
  Bridge.HelperCtor.alloc_ctor_externals (Bridge.AllocModel.model_sem_at (Clight.globalenv p) k).
Proof.
  intros tp p k L K. exact (Bridge.AllocModel.alloc_ctor_externals_at _ k (malloc_at_link tp p L) K).
Qed.

(** ** ccomp's export of WrapOfWrap.c at clightgen's identifiers *)

(** Each identifier of the export's name table to [ident_of_string] of its name; an identifier
    not in the table is kept (the table names all 127 identifiers of the export). *)
Definition c_renaming : ident -> ident :=
  Frontend.FrontendCompare.rename_with (Frontend.FrontendCompare.table_map
    (map (fun x => (fst x, ident_of_string (snd x))) Bridge.NamesWrapOfWrap.names)).

Definition export_named : Clight.program :=
  Frontend.Globals.rename_prog c_renaming HelperExports.ExportWrapOfWrap.prog.

(** The globals of [export_named] are those of the export, each at [c_renaming] of its
    identifier, and its [main] is clightgen's [main] (computed: the [make_program] of
    [rename_prog] succeeded). *)
Lemma export_named_idents:
  map fst (prog_defs export_named) =
    map (fun x => c_renaming (fst x)) (prog_defs HelperExports.ExportWrapOfWrap.prog) /\
  prog_main export_named = prog_main Bridge.AllocModelC.prog.
Proof. split; vm_compute; reflexivity. Qed.

(** ** The link of the model with the export *)

Definition link_defs_ok : bool :=
  match link (program_of_program Bridge.AllocModelC.prog) (program_of_program export_named) with
  | Some _ => true
  | None => false
  end.

Lemma link_defs_ok_true: link_defs_ok = true.
Proof. vm_compute; reflexivity. Qed.

Definition link_types_ok : bool :=
  match link (prog_types Bridge.AllocModelC.prog) (prog_types export_named) with
  | Some _ => true
  | None => false
  end.

Lemma link_types_ok_true: link_types_ok = true.
Proof. vm_compute; reflexivity. Qed.

(** CompCert's linker on Clight programs ([Ctypes.link_program]) links two programs whose global
    definitions link ([Linking.link] at [AST.program]) and whose composite types link; the
    composite environment of the link is [link_build_composite_env]'s. *)
Lemma link_program_some: forall (F: Type) (p1 p2: Ctypes.program F) q t,
  link (program_of_program p1) (program_of_program p2) = Some q ->
  link (prog_types p1) (prog_types p2) = Some t ->
  exists p, link p1 p2 = Some p.
Proof.
  intros F p1 p2 q t L1 L2.
  change (link p1 p2) with (link_program p1 p2). unfold link_program. rewrite L1.
  destruct (lift_option (link (prog_types p1) (prog_types p2))) as [[typs EQ]|N];
    [| rewrite L2 in N; discriminate N].
  cbv beta iota.
  match goal with |- context [link_build_composite_env ?a ?b ?c ?d ?e ?f ?g ?h] =>
    destruct (link_build_composite_env a b c d e f g h) as (env & P & Q) end.
  eexists. reflexivity.
Qed.

(** CompCert's linker links alloc_model.c's Clight with the export (its two checks computed). *)
Theorem alloc_link_exists: exists p, link Bridge.AllocModelC.prog export_named = Some p.
Proof.
  destruct (link (program_of_program Bridge.AllocModelC.prog) (program_of_program export_named))
    as [q|] eqn:L1.
  2: { pose proof link_defs_ok_true as T. unfold link_defs_ok in T. rewrite L1 in T.
       cbv iota in T. discriminate T. }
  destruct (link (prog_types Bridge.AllocModelC.prog) (prog_types export_named)) as [t|] eqn:L2.
  2: { pose proof link_types_ok_true as T. unfold link_types_ok in T. rewrite L2 in T.
       cbv iota in T. discriminate T. }
  exact (link_program_some _ _ _ q t L1 L2).
Qed.

(** Every internal function of the export is at its symbol in the link. *)
Theorem export_found_link: forall p id f, link Bridge.AllocModelC.prog export_named = Some p ->
  (prog_defmap (program_of_program export_named)) ! id = Some (Gfun (Internal f)) ->
  Bridge.HelperCtor.found (Clight.globalenv p) id (Internal f).
Proof.
  intros p id f L D.
  exact (linkorder_keeps _ _ id _ (proj2 (link_linkorder _ _ _ L)) D (linkorder_internal f)).
Qed.

(** THE LINK OF ALLOC_MODEL.C WITH THE EXPORT: it exists; [malloc] is [EF_malloc] in it; the
    export's names of its three externals ([lean_alloc_small_object_core], [lean_inc_heartbeat],
    [mi_malloc]) hold the model's functions; the export's internal functions are kept; and K38
    holds at the model's runs in the linked global environment, back to every caller
    continuation.  One program, every continuation. *)
Theorem alloc_link_wrapof: exists p, link Bridge.AllocModelC.prog export_named = Some p /\
  Bridge.AllocModel.malloc_at (Clight.globalenv p) /\
  Bridge.HelperCtor.found (Clight.globalenv p) Bridge.AllocModelC._lean_alloc_small_object_core
    (Internal Bridge.AllocModelC.f_lean_alloc_small_object_core) /\
  Bridge.HelperCtor.found (Clight.globalenv p) Bridge.AllocModelC._lean_inc_heartbeat
    (Internal Bridge.AllocModelC.f_lean_inc_heartbeat) /\
  Bridge.HelperCtor.found (Clight.globalenv p) Bridge.AllocModelC._mi_malloc
    (Internal Bridge.AllocModelC.f_mi_malloc) /\
  (forall id f, (prog_defmap (program_of_program export_named)) ! id = Some (Gfun (Internal f)) ->
     Bridge.HelperCtor.found (Clight.globalenv p) id (Internal f)) /\
  (forall k, is_call_cont k ->
     Bridge.HelperCtor.alloc_ctor_externals (Bridge.AllocModel.model_sem_at (Clight.globalenv p) k)).
Proof.
  destruct alloc_link_exists as [p L]. exists p.
  destruct (model_found_link _ _ L) as (C & H & M).
  split; [exact L|]. split; [exact (malloc_at_link _ _ L)|].
  split; [exact C|]. split; [exact H|]. split; [exact M|].
  split; [intros id f D; exact (export_found_link p id f L D)|].
  intros k K. exact (alloc_ctor_externals_link _ _ k L K).
Qed.

(** ** [export_named] runs as [ExportWrapOfWrap.prog]

  [Globals.check_rn m p tp] decides that [tp] is [p] with every identifier but the composite
  tags renamed by the bijection built from the pairs [m] ([Temps.sw_build]), and
  [Globals.check_rn_sim] turns it into a forward simulation, for all programs and pairs.  The
  pairs of the export are its name table's: each identifier of the export to clightgen's
  identifier of its name ([export_fwd_pairs], the pairs of [c_renaming]), and back
  ([export_back_pairs]). *)
Definition export_fwd_pairs : list (ident * ident) :=
  map (fun x => (fst x, ident_of_string (snd x))) Bridge.NamesWrapOfWrap.names.

Definition export_back_pairs : list (ident * ident) :=
  map (fun x => (ident_of_string (snd x), fst x)) Bridge.NamesWrapOfWrap.names.

(** A RENAMING ACCEPTED BOTH WAYS RUNS AS ITS SOURCE: for all programs [p], [tp] and pairs [m],
    [m'] with [check_rn m p tp] and [check_rn m' tp p], [p] is simulated by [tp] and [tp] by
    [p], each seen through the bijection of its check ([Globals.rn_sem]: the same states,
    steps and final states, each trace renamed), under CompCert's two parameters not
    depending on the numbering of identifiers at both bijections ([Globals.ext_rename]). *)
Theorem check_rn_runs_as: forall (m m': list (ident * ident)) (p tp: Clight.program),
  Frontend.Globals.check_rn m p tp = true -> Frontend.Globals.check_rn m' tp p = true ->
  Frontend.Globals.ext_rename (Frontend.Temps.sw_app (Frontend.Temps.sw_build m nil)) ->
  Frontend.Globals.ext_rename (Frontend.Temps.sw_app (Frontend.Temps.sw_build m' nil)) ->
  forward_simulation (Clight.semantics1 p)
    (Frontend.Globals.rn_sem (Frontend.Globals.sw_bij (Frontend.Temps.sw_build m nil))
       (Clight.semantics1 tp)) /\
  forward_simulation (Clight.semantics1 tp)
    (Frontend.Globals.rn_sem (Frontend.Globals.sw_bij (Frontend.Temps.sw_build m' nil))
       (Clight.semantics1 p)).
Proof.
  intros m m' p tp C C' X X'.
  exact (conj (Frontend.Globals.check_rn_sim m p tp C X) (Frontend.Globals.check_rn_sim m' tp p C' X')).
Qed.

(** The two checks at the export (computed). *)
Lemma export_named_check:
  Frontend.Globals.check_rn export_fwd_pairs HelperExports.ExportWrapOfWrap.prog export_named = true.
Proof. vm_compute. reflexivity. Qed.

Lemma export_named_back_check:
  Frontend.Globals.check_rn export_back_pairs export_named HelperExports.ExportWrapOfWrap.prog = true.
Proof. vm_compute. reflexivity. Qed.

(** [EXPORT_NAMED] RUNS AS [EXPORTWRAPOFWRAP.PROG]: the instance of [check_rn_runs_as] at the
    export and its name table. *)
Theorem export_named_runs_as:
  Frontend.Globals.ext_rename (Frontend.Temps.sw_app (Frontend.Temps.sw_build export_fwd_pairs nil)) ->
  Frontend.Globals.ext_rename (Frontend.Temps.sw_app (Frontend.Temps.sw_build export_back_pairs nil)) ->
  forward_simulation (Clight.semantics1 HelperExports.ExportWrapOfWrap.prog)
    (Frontend.Globals.rn_sem (Frontend.Globals.sw_bij (Frontend.Temps.sw_build export_fwd_pairs nil))
       (Clight.semantics1 export_named)) /\
  forward_simulation (Clight.semantics1 export_named)
    (Frontend.Globals.rn_sem (Frontend.Globals.sw_bij (Frontend.Temps.sw_build export_back_pairs nil))
       (Clight.semantics1 HelperExports.ExportWrapOfWrap.prog)).
Proof. exact (check_rn_runs_as _ _ _ _ export_named_check export_named_back_check). Qed.

(** [Globals.ext_rename g] in the text of two semantics [ES] (external functions) and [IA]
    (inline assembly): it is [Globals.ext_rename g] at CompCert's two parameters
    ([ext_rename_over_use]). *)
Definition ext_rename_over (ES IA: string -> signature -> extcall_sem) (g: ident -> ident) : Prop :=
  forall se se', Frontend.Globals.senv_rn g se se' ->
  (forall name sg vargs m t vres m', ES name sg se vargs m t vres m' ->
     ES name sg se' vargs m (Frontend.Globals.rtr g t) vres m') /\
  (forall txt sg vargs m t vres m', IA txt sg se vargs m t vres m' ->
     IA txt sg se' vargs m (Frontend.Globals.rtr g t) vres m').

Lemma ext_rename_over_use: forall g,
  ext_rename_over external_functions_sem inline_assembly_sem g <-> Frontend.Globals.ext_rename g.
Proof. intros g. apply iff_refl. Qed.

(** Silent semantics ([AllocModel.silent]: the empty trace, the same outcomes at every symbol
    environment) meet it at every bijection. *)
Lemma ext_rename_over_silent: forall ES IA g,
  Bridge.AllocModel.silent ES -> Bridge.AllocModel.silent IA -> ext_rename_over ES IA g.
Proof.
  intros ES IA g SE SI se se' _. split.
  - intros name sg vargs m t vres m' H. destruct (SE name sg se se' vargs m t vres m' H) as [T H'].
    subst t. exact H'.
  - intros txt sg vargs m t vres m' H. destruct (SI txt sg se se' vargs m t vres m' H) as [T H'].
    subst t. exact H'.
Qed.

Lemma silent_empty_family: Bridge.AllocModel.silent (fun _ _ => Bridge.LeanRuntimeContracts.empty_sem).
Proof. intros name sg. exact Bridge.AllocModel.silent_empty. Qed.

(** NON-VACUITY of [Globals.ext_rename]: [AllocModel.spec_sem] and the empty inline assembly meet
    [extcall_properties] at every name and signature and the premise at every bijection, and
    [spec_sem] meets K47, K49 and [noreturn] at the panic. *)
Theorem ext_rename_satisfiable: exists ES IA: string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\
  (forall txt sg, extcall_properties (IA txt sg) sg) /\
  (forall g, ext_rename_over ES IA g) /\
  Bridge.AllocModel.model_linked_on ES /\ Bridge.AllocModel.model_linked_oom ES /\
  Bridge.LeanRuntimeHelpers.noreturn ES "lean_internal_panic_out_of_memory"%string.
Proof.
  destruct Bridge.AllocModel.null_branch_satisfiable as [_ (ES & P & L & O & N & S)].
  exists ES, (fun _ _ => Bridge.LeanRuntimeContracts.empty_sem).
  split; [exact P|]. split; [intros txt sg; exact (Bridge.LeanRuntimeContracts.empty_sem_ok sg)|].
  split; [intros g; exact (ext_rename_over_silent _ _ g S silent_empty_family)|].
  split; [exact L|]. split; [exact O | exact N].
Qed.

(** ** K49 at the link: lean.h:518 at the linked program's runs *)

(** At the link of the model with [export_named], on K38's domain, the model's [mi_malloc] at
    [model_sem_at] of the linked global environment (every caller continuation) returns a fresh
    block at offset 0, at which lean.h:518's test steps to [Sskip], at every global environment,
    function entry, function, continuation and environments. *)
Theorem alloc_link_null_branch: exists p, link Bridge.AllocModelC.prog export_named = Some p /\
  forall k se n m, is_call_cont k ->
    Bridge.LeanHeaderConstants.lean_object_size <= Ptrofs.unsigned (Ptrofs.of_int64 n) ->
    exists b m', Bridge.AllocModel.model_sem_at (Clight.globalenv p) k "mi_malloc"%string
        Bridge.LeanRuntimeHelpers.sig_alloc_object se (Vlong n :: nil) m E0 (Vptr b Ptrofs.zero) m' /\
      forall (fe: Bridge.Internalize.entry) (ge: genv) f mem oom k' e le,
        le ! mem = Some (Vptr b Ptrofs.zero) ->
        Bridge.Internalize.stepf fe ge (State f (Bridge.AllocModel.null_test mem oom) k' e le m') E0
          (State f Sskip k' e le m').
Proof.
  destruct alloc_link_exists as [p L]. exists p. split; [exact L|].
  intros k se n m K SZ.
  exact (Bridge.AllocModel.model_at_null_branch _ k se n m (malloc_at_link _ _ L) K SZ).
Qed.

(** ** A run of the export at the model's contracts is a run of the link

  At a link [p] of the model, the model's three functions are [p]'s own internal functions.
  [model_K ge name sg] is the contract of the outcomes of [model_sem_at ge k name sg] at every
  caller continuation [k]; [model_table ge] lists the three functions by identifier, C name and
  contract; [unlinked p] is [p] with the three functions replaced by externals of their names at
  their types ([SemK.ext_table], [CallsAdmitted.ext_prog]).  [link_runs_at_model]: at every link
  of the model in which no other external has one of the three names, [p] simulates
  [unlinked p] run with the model's contracts in the step ([SemK.sem_K]: a call of one of the
  three externals returns by [model_sem_at] of the link), at [function_entry2]
  ([SemK.internalize_K]).  [export_link_runs_at_model] is its instance at [export_named]. *)
Definition model_K (ge: genv) (name: string) (sg: signature) : Bridge.Internalize.contract :=
  fun vargs m t v m' => forall k, is_call_cont k ->
    Bridge.AllocModel.model_sem_at ge k name sg (Genv.to_senv ge) vargs m t v m'.

Definition model_table (ge: genv) : list (ident * string * Bridge.Internalize.contract) :=
  (Bridge.AllocModelC._lean_alloc_small_object_core, "lean_alloc_small_object_core"%string,
     model_K ge "lean_alloc_small_object_core"%string
       Bridge.LeanRuntimeHelpers.sig_alloc_small_object_core) ::
  (Bridge.AllocModelC._lean_inc_heartbeat, "lean_inc_heartbeat"%string,
     model_K ge "lean_inc_heartbeat"%string Bridge.LeanRuntimeContracts.sig_void) ::
  (Bridge.AllocModelC._mi_malloc, "mi_malloc"%string,
     model_K ge "mi_malloc"%string Bridge.LeanRuntimeHelpers.sig_alloc_object) :: nil.

Definition model_kt (p: Clight.program) : Bridge.SemK.ktable :=
  Bridge.SemK.kt_of (model_table (Clight.globalenv p)).

Definition unlinked (p: Clight.program) : Clight.program :=
  Bridge.CallsAdmitted.ext_prog (Bridge.SemK.ext_table p (model_table (Clight.globalenv p))) p.

(** The definitions of a Clight link are those of the link of its global definitions. *)
Lemma link_program_defs: forall (F: Type) (p1 p2 p: Ctypes.program F), link p1 p2 = Some p ->
  exists q, link (program_of_program p1) (program_of_program p2) = Some q /\
    Ctypes.prog_defs p = AST.prog_defs q.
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
  cbv beta iota. intros X. injection X as <-. exists q. split; reflexivity.
Qed.

(** Every Clight link has distinct definition names. *)
Lemma link_norepet: forall (p1 p2 p: Clight.program), link p1 p2 = Some p ->
  list_norepet (prog_defs_names p).
Proof.
  intros p1 p2 p L. destruct (link_program_defs _ p1 p2 p L) as (q & LQ & D).
  change (link (program_of_program p1) (program_of_program p2)) with
    (link_prog (program_of_program p1) (program_of_program p2)) in LQ.
  destruct (link_prog_inv _ _ _ LQ) as (_ & _ & E).
  unfold prog_defs_names. change (AST.prog_defs (program_of_program p)) with (Ctypes.prog_defs p).
  rewrite D, E. cbn [AST.prog_defs]. apply PTree.elements_keys_norepet.
Qed.

(** The model's internal functions are at their identifiers in every link of the model. *)
Lemma model_defmap_link: forall tp p id f, link Bridge.AllocModelC.prog tp = Some p ->
  (prog_defmap (program_of_program Bridge.AllocModelC.prog)) ! id = Some (Gfun (Internal f)) ->
  (prog_defmap (program_of_program p)) ! id = Some (Gfun (Internal f)).
Proof.
  intros tp p id f L D.
  destruct (proj1 (link_linkorder _ _ _ L)) as [LO _].
  destruct (prog_defmap_linkorder _ _ _ _ LO D) as (gd & D2 & LD).
  destruct (linkorder_gfun _ _ LD) as (fd' & -> & LF).
  rewrite (linkorder_internal _ _ LF) in D2. exact D2.
Qed.

(** At every link of the model, each function of the table meets its contract
    ([Internalize.body_meets] at [function_entry2]): [model_sem_at] of the link is the
    function's run there ([LeanRuntimeContracts.runtime_entry_hit] and [_miss]). *)
Lemma model_bodies_meet: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  forall id n K f, In (id, n, K) (model_table (Clight.globalenv p)) ->
  (prog_defmap p) ! id = Some (Gfun (Internal f)) ->
  Bridge.Internalize.body_meets function_entry2 K f (Clight.globalenv p).
Proof.
  intros tp p L id n K f IN D.
  unfold model_table in IN. cbn [In] in IN.
  destruct IN as [E|[E|[E|[]]]]; injection E as <- <- <-.
  - assert (D2 := model_defmap_link tp p
      Bridge.AllocModelC._lean_alloc_small_object_core Bridge.AllocModelC.f_lean_alloc_small_object_core L
      ltac:(vm_compute; reflexivity)).
    rewrite D2 in D. injection D as <-.
    intros vargs m t v m' k H KC. specialize (H k KC).
    unfold Bridge.AllocModel.model_sem_at in H.
    rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit in H. exact H.
  - assert (D2 := model_defmap_link tp p
      Bridge.AllocModelC._lean_inc_heartbeat Bridge.AllocModelC.f_lean_inc_heartbeat L
      ltac:(vm_compute; reflexivity)).
    rewrite D2 in D. injection D as <-.
    intros vargs m t v m' k H KC. specialize (H k KC).
    unfold Bridge.AllocModel.model_sem_at in H.
    rewrite (Bridge.LeanRuntimeContracts.runtime_entry_miss "lean_inc_heartbeat"%string
      "lean_alloc_small_object_core"%string) in H by reflexivity.
    rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit in H. exact H.
  - assert (D2 := model_defmap_link tp p
      Bridge.AllocModelC._mi_malloc Bridge.AllocModelC.f_mi_malloc L
      ltac:(vm_compute; reflexivity)).
    rewrite D2 in D. injection D as <-.
    intros vargs m t v m' k H KC. specialize (H k KC).
    unfold Bridge.AllocModel.model_sem_at in H.
    rewrite (Bridge.LeanRuntimeContracts.runtime_entry_miss "mi_malloc"%string
      "lean_alloc_small_object_core"%string) in H by reflexivity.
    rewrite (Bridge.LeanRuntimeContracts.runtime_entry_miss "mi_malloc"%string
      "lean_inc_heartbeat"%string) in H by reflexivity.
    rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit in H. exact H.
Qed.

(** EVERY LINK OF THE MODEL IS ITS UNLINKED PROGRAM INTERNALIZED: at every link [p] of the model
    in which no external has a contract of the table ([SemK.kt_none]), [unlinked p] is
    internalized into [p] at the model's table ([SemK.table_internalized_K]). *)
Theorem link_internalized: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  Bridge.SemK.kt_none (model_kt p) (prog_defs p) = true ->
  Bridge.SemK.internalized_K function_entry2 (model_kt p) (unlinked p) p.
Proof.
  intros tp p L KN. unfold model_kt, unlinked.
  apply Bridge.SemK.table_internalized_K.
  - exact (link_norepet _ _ _ L).
  - unfold model_table. cbn [map fst snd].
    constructor; [intros [E|[E|[]]]; discriminate E|].
    constructor; [intros [E|[]]; discriminate E|].
    constructor; [intros []|]. constructor.
  - exact (model_bodies_meet tp p L).
  - exact KN.
Qed.

(** A RUN OF THE EXPORT AT THE MODEL'S CONTRACTS IS A RUN OF THE LINK: at every link [p] of the
    model as in [link_internalized], [p] simulates [unlinked p] with the model's contracts in
    the step ([SemK.internalize_K] at [function_entry2]).  Every link of the model. *)
Theorem link_runs_at_model: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  Bridge.SemK.kt_none (model_kt p) (prog_defs p) = true ->
  forward_simulation (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p)) (Clight.semantics2 p).
Proof.
  intros tp p L KN.
  exact (Bridge.SemK.internalize_K function_entry2 Bridge.Internalize.entry2_cenv (model_kt p)
    (unlinked p) p (link_internalized tp p L KN)).
Qed.

(** The definitions of the link of the model with [export_named] (computed). *)
Definition link_ast_defs : list (ident * globdef Clight.fundef type) :=
  match link (program_of_program Bridge.AllocModelC.prog) (program_of_program export_named) with
  | Some q => AST.prog_defs q
  | None => nil
  end.

Lemma link_defs_eq: forall p, link Bridge.AllocModelC.prog export_named = Some p ->
  prog_defs p = link_ast_defs.
Proof.
  intros p L. destruct (link_program_defs _ _ _ _ L) as (q & LQ & D).
  rewrite D. unfold link_ast_defs. rewrite LQ. reflexivity.
Qed.

(** No external of the link has one of the three names (computed). *)
Lemma link_kt_none: forall ge, Bridge.SemK.kt_none (Bridge.SemK.kt_of (model_table ge)) link_ast_defs = true.
Proof. intros ge. vm_compute. reflexivity. Qed.

(** At the link of the model with [export_named], [p] simulates [unlinked p] run with the
    model's contracts in the step ([link_runs_at_model] at [link_kt_none]). *)
Lemma export_link_sim: forall p, link Bridge.AllocModelC.prog export_named = Some p ->
  forward_simulation (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p)) (Clight.semantics2 p).
Proof.
  intros p L. apply (link_runs_at_model export_named p L).
  unfold model_kt. rewrite (link_defs_eq p L). exact (link_kt_none (Clight.globalenv p)).
Qed.

(** THE INSTANCE: the link of the model with [export_named] simulates the link with the model's
    three functions as externals, run with [model_sem_at] of the link in the step. *)
Theorem export_link_runs_at_model: exists p, link Bridge.AllocModelC.prog export_named = Some p /\
  forward_simulation (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p)) (Clight.semantics2 p).
Proof.
  destruct alloc_link_exists as [p L]. exists p. split; [exact L|]. exact (export_link_sim p L).
Qed.

(** ** The lemma that is left: the layout of the link (OPEN: stated, not proved, no axiom)

  [unlinked p] at the link [p] of the model with [export_named] is [export_named] up to the
  layout: its definitions are those of the link, in [PTree.elements] order (not the export's
  order, so [Genv.globalenv] numbers the blocks differently), with the model's [malloc]
  ([EF_malloc]) as one more definition and one more public name.  [export_layout_sim] is the
  simulation of [export_named] by [unlinked p], both run with the model's contracts in the
  step.  It is stated, not proved: a proof needs a memory injection [j] from the export's
  blocks to the link's blocks (the permutation of the global blocks, then the fresh blocks in
  allocation order), a Clight simulation under [Mem.inject] (as [SimplLocalsproof] does it,
  for [function_entry2]), every other external call through [ec_mem_inject] of
  [external_functions_properties] (whose [symbols_inject] needs the public names to agree:
  [malloc] is public in the link only), and the model's three contracts transported along
  [j] (their bodies call [malloc] and store into the fresh block only).
  [export_runs_as_link_of_layout]: given it, the link simulates [export_named] run with
  [model_sem_at] of the link in the step. *)
Definition export_layout_sim : Prop :=
  forall p, link Bridge.AllocModelC.prog export_named = Some p ->
  forward_simulation (Bridge.SemK.sem_K (model_kt p) function_entry2 export_named)
    (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p)).

Theorem export_runs_as_link_of_layout: export_layout_sim ->
  exists p, link Bridge.AllocModelC.prog export_named = Some p /\
  forward_simulation (Bridge.SemK.sem_K (model_kt p) function_entry2 export_named) (Clight.semantics2 p).
Proof.
  intros LS. destruct alloc_link_exists as [p L]. exists p. split; [exact L|].
  exact (compose_forward_simulations (LS p L) (export_link_sim p L)).
Qed.

(** ** What the layout lemma meets first: the model's type of the allocator (computed)

  At the link [p] of the model with [export_named], the definition at
  [lean_alloc_small_object_core] is the model's, of type [unsigned -> void *]
  (audit/runtime/alloc-model/alloc_model.c:38), while the export declares it
  [unsigned -> lean_object *] (lean.h of Lean v4.35.0:502, also the callee's type at the
  export's call of it).  Clight's [step_call] (cfrontend/Clight.v:579) needs [type_of_fundef]
  of the called function to be the callee's type.  So the export's call of
  [lean_alloc_small_object_core] steps in [export_named] and does not step in [p] or in
  [unlinked p] (whose external has the model's type, [CallsAdmitted.ext_fd]).  Before
  [export_layout_sim] can hold for a run that allocates through it, the model must define the
  function at the export's type (C11 6.2.7: the two declarations are not compatible).  One
  program. *)
Lemma link_core_type_differs: forall p, link Bridge.AllocModelC.prog export_named = Some p ->
  match (prog_defmap p) ! Bridge.AllocModelC._lean_alloc_small_object_core,
        (prog_defmap export_named) ! Bridge.AllocModelC._lean_alloc_small_object_core with
  | Some (Gfun fd), Some (Gfun fd') => type_of_fundef fd <> type_of_fundef fd'
  | _, _ => False
  end.
Proof.
  intros p L. unfold prog_defmap.
  change (AST.prog_defs (program_of_program p)) with (prog_defs p).
  rewrite (link_defs_eq p L).
  first [ (vm_compute; intros E; discriminate E) | (vm_compute; intros E; congruence) ].
Qed.

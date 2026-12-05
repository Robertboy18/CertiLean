(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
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
    [main]) with its own tag of lean.h's anonymous [lean_object] ([export_object_tag]) renamed
    to the model's ([model_object_tag]; [export_tagged], decided by [Tags.check_tags]) and then
    each identifier renamed by the export's own name table ([Bridge.NamesWrapOfWrap.names]) to
    clightgen's identifier of the same name ([ident_of_string], the [$"..."] of AllocModelC.v)
    by [Globals.rename_prog];
    [export_named_idents]: the renaming is the one of the table at every global (computed); the
    export declares [lean_alloc_small_object_core], [lean_inc_heartbeat] and [mi_malloc] as
    [EF_external] and has no [malloc];
  - [link_program_some]: [Ctypes.link_program] of two programs whose definitions and composite
    types link; [alloc_link_exists] (computed): the link of [AllocModelC.prog] with
    [export_named] exists;
    [alloc_link_wrapof]: at it, [malloc_at], the model's three functions at the export's names of
    its three externals, every internal function of the export at its symbol
    ([export_found_link]) and K38 at the linked runs.
  - alloc_model.c includes the pinned lean.h, so the model's [lean_alloc_small_object_core]
    returns lean.h's [lean_object *], a pointer to the model's tag of [lean_object].
    [link_model_types_agree] (computed): at the link, each of the model's three functions has
    the type of the export's declaration at its name.
  - [export_named] runs as [ExportWrapOfWrap.prog] ([export_named_runs_as],
    [Globals.tags_globals_sim]); K49 at the link ([alloc_link_null_branch]).
  - At every link [p] of the model in which no other external has one of the model's three
    names, [p] simulates [unlinked p] (the three functions as externals of their names) run with
    [model_sem_at] of the link in the step ([link_runs_at_model], from [SemK.internalize_K];
    [export_link_runs_at_model] at [export_named]); [unlinked p] is not [export_named].
  - K52 at CompCert's [forward_simulation] is false ([layout_no_fsim], every link of the model
    with a program that does not define a public [malloc]: [fsim_public_preserved] fails at
    [_malloc]).  The obstruction is LinkPublic.v's [link_no_fsim] (every link of every program
    with every program); [layout_no_fsim] is its instance at the model.  frozen/ holds the
    first form of the layout premise over the first form of the model, which is false
    (frozen/AllocLinkFalse.v); it is kept to show why K52 drops public symbols.
  - K52 is [layout_lsim export_named], the same simulation as a
    [BackendCertificateSemantics.lean_forward_simulation] (no public-symbol field), OPEN;
    [export_runs_as_link_of_layout] concludes a [lean_forward_simulation] from it.  The other
    direction (every run of the link is a run of the export) also needs Clight's determinacy,
    which CompCert does not prove.  [layout_lsim] is an explicit weakening of the
    [forward_simulation] form: [layout_lsim tp] drops the preservation of public symbols and
    asks only for the initial, final and step parts; the weakening is strict
    ([layout_lsim_of_fsim]: the [forward_simulation] form gives it at every program;
    [layout_weakening_strict]: at [alloc_caller] it holds and the [forward_simulation] form is
    false).  [Untagged] keeps the first form of [export_named] ([export_ids_untagged]: it is
    [export_ids]) and its two checks.
  - K52's premise holds at one program: [caller_layout] ([alloc_caller]: [main] calls
    [lean_alloc_small_object_core(16)] and returns 0, at every link with the model;
    [lsim_of_ends]), [caller_runs_as_link].  [ends] asks of each state that is not final a step
    ([ends_step]'s progress premise), so no run from an [ends] state gets stuck before its final
    state; [WeakEnds] keeps a weaker [ends] without the progress premise, under which a stuck
    state that is not final ends vacuously ([ends_old]: every [ends] state is a [WeakEnds.ends]
    state); [caller_layout] holds at [ends] (each state of [alloc_caller]'s run steps; the call
    by [core_K16], the core's contract at every memory).
  - [layout_no_inject] (every link [p] of the model with every program [tp] without a public,
    defined [malloc]; LinkPublic.v's [link_no_inject] at [_malloc]) and [export_no_inject] (at
    [export_named]): no memory injection [j] gives CompCert's [Events.symbols_inject j] from
    [tp]'s global environment to [unlinked p]'s, so a proof of K52 under [Mem.inject] cannot
    take [tp]'s other external calls through [ec_mem_inject] of [external_functions_properties]
    at those two environments.  [link_defs_of], [unl_defs_of] and [unl_found_at] state at every
    link the facts that [link_defs_eq], [caller_defs_eq], [unl_defs] and [unl_found] state at
    one program (these are their instances).
  - K52 as stated holds vacuously ([export_layout_vacuous], the section after
    [export_fsim_false]): [export_named] is the export before SimplLocals, whose functions read
    their parameters from memory ([function_entry1]), and at K52's [function_entry2] its run is
    stuck after ten silent steps ([export_dead]: [wrapOf] reads its parameter by [Evar]); a
    source that is stuck so is simulated by every semantics with an initial state
    ([lsim_of_dead], [export_unl_init]).  So [export_runs_as_link_of_layout] holds without a
    premise and says nothing about the export's runs.  K52's intended content (the export's runs
    at [function_entry1], or SimplLocals' output at [function_entry2], in the link) is OPEN; the
    second is stated as [export_simpl_layout_sim] ([layout_lsim] at [export_simpl], SimplLocals'
    output of [export_named], computed), which [export_simpl_runs_as_link_of_layout] consumes.
  - [export_simpl_run] (the section after [export_simpl_runs_as_link_of_layout]): at every link
    [p] of the model with [export_simpl], an initialized, nonstuck, terminating run of
    [export_simpl] in K52's source semantics ([SemK.sem_K (model_kt p) function_entry2
    export_simpl]: Clight's [initial_state], a [plus] with trace [E0] from it, a [final_state]
    at return value 7 at its end), computed by an executable step each of whose steps is a step
    of [SemK.stepK] ([stepK_exec_sound]), at both values of CompCert's Parameter
    [Compopts.debug]; [simpl_E2_run]: the same run of the route's [E2] (SemKWrapOf.v);
    [simpl_E2_rn]: at [Compopts.debug tt = false] (PREMISES K44's value), [E2] at the model's
    tag renamed by [export_fwd_pairs] is [export_simpl] ([Globals.check_rn]).
  One run, not K52: [export_simpl_layout_sim] stays OPEN. *)
From Stdlib Require Import String List ZArith.
From compcert Require Import Coqlib Maps Errors AST Linking Integers Values Memory Globalenvs.
From compcert Require Import Events Smallstep Ctypes Cop Clight Clightdefs.
Require Bridge.AllocModelC Bridge.AllocModel Bridge.HelperCtor Bridge.LeanRuntimeContracts Bridge.LeanRuntimeHelpers.
Require HelperExports.ExportWrapOfWrap Bridge.NamesWrapOfWrap Bridge.Internalize Bridge.LeanHeaderConstants.
Require Frontend.FrontendCompare Frontend.Temps Frontend.Tags Frontend.Globals.
Require Bridge.SemK Bridge.CallsAdmitted.
Require Bridge.BackendCertificateSemantics Frontend.LeanSim Frontend.Public Bridge.LinkPublic.
From Stdlib Require Wf_nat.
Require Bridge.ClightEq.
From compcert Require SimplLocals.
From compcert Require Compopts.
Require Bridge.ClightExec.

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

(** The composite tag of lean.h's anonymous [lean_object] in each program: the
    model's is the tag of the type that its [lean_alloc_small_object_core] returns a pointer to
    (clightgen names the anonymous struct, so the tag is read off the model, not
    written here), the export's the tag in the type of its declaration of the same function.
    Each is computed; a program without that shape would give [1%positive]. *)
Definition model_object_tag : ident :=
  match fn_return Bridge.AllocModelC.f_lean_alloc_small_object_core with
  | Tpointer (Tstruct id _) _ => id
  | _ => 1%positive
  end.

Definition export_object_tag : ident :=
  match (prog_defmap (program_of_program HelperExports.ExportWrapOfWrap.prog)) !
          HelperExports.ExportWrapOfWrap._lean_alloc_small_object_core with
  | Some (Gfun (External _ _ (Tpointer (Tstruct id _) _) _)) => id
  | _ => 1%positive
  end.

(** The export's tag of [lean_object] to the model's; every other tag is kept. *)
Definition export_tag (x: ident) : ident :=
  if peq x export_object_tag then model_object_tag else x.

(** [p] with every composite tag renamed by [t] ([Tags.rn_member] in the composites,
    [Tags.rg] in the definitions); [p] itself if [make_program] fails (computed, not proved:
    [Tags.check_tags] decides the output, [export_tagged_check]). *)
Definition retag_prog (t: ident -> ident) (p: Clight.program) : Clight.program :=
  match make_program
    (map (fun c => match c with
                   | Composite i su ms a => Composite (t i) su (map (Frontend.Tags.rn_member t) ms) a
                   end) (prog_types p))
    (map (fun d => (fst d, Frontend.Tags.rg t (snd d))) (prog_defs p))
    (prog_public p) (prog_main p) with
  | OK q => q
  | Error _ => p
  end.

(** The export at the model's tag of [lean_object]. *)
Definition export_tagged : Clight.program := retag_prog export_tag HelperExports.ExportWrapOfWrap.prog.

(** The export at clightgen's identifiers but its own tags (the first form of
    [export_named], [export_ids_untagged]). *)
Definition export_ids : Clight.program :=
  Frontend.Globals.rename_prog c_renaming HelperExports.ExportWrapOfWrap.prog.

(** The export at the model's tag of [lean_object] and at clightgen's identifiers (the form
    without the tag is [Untagged.export_named]). *)
Definition export_named : Clight.program :=
  Frontend.Globals.rename_prog c_renaming export_tagged.

(** The pairs of the tag renaming: each tag of the export to [export_tag] of it, and back. *)
Definition export_tag_pairs : list (ident * ident) :=
  map (fun c => (name_composite_def c, export_tag (name_composite_def c)))
    (prog_types HelperExports.ExportWrapOfWrap.prog).

Definition export_tag_back_pairs : list (ident * ident) :=
  map (fun xy => (snd xy, fst xy)) export_tag_pairs.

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
  ([export_back_pairs]).  [export_named] also has the model's tag of
  [lean_object]: [Tags.check_tags] decides the tag renaming ([export_tagged_check] and
  [export_named_tags_back_check], at [export_tag_pairs] and back), and
  [Globals.tags_globals_sim] composes the two simulations. *)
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

(** The four checks at the export (computed): the tags, then the identifiers, both ways. *)
Lemma export_tagged_check:
  Frontend.Tags.check_tags export_tag_pairs HelperExports.ExportWrapOfWrap.prog export_tagged = true.
Proof. vm_compute. reflexivity. Qed.

Lemma export_named_check:
  Frontend.Globals.check_rn export_fwd_pairs export_tagged export_named = true.
Proof. vm_compute. reflexivity. Qed.

Lemma export_named_tags_back_check:
  Frontend.Tags.check_tags export_tag_back_pairs export_named export_ids = true.
Proof. vm_compute. reflexivity. Qed.

Lemma export_named_back_check:
  Frontend.Globals.check_rn export_back_pairs export_ids HelperExports.ExportWrapOfWrap.prog = true.
Proof. vm_compute. reflexivity. Qed.

(** [EXPORT_NAMED] RUNS AS [EXPORTWRAPOFWRAP.PROG]: [Globals.tags_globals_sim] at the export, its
    tag renaming and its name table, both ways ([check_rn_runs_as] at [export_ids]). *)
Theorem export_named_runs_as:
  Frontend.Globals.ext_rename (Frontend.Temps.sw_app (Frontend.Temps.sw_build export_fwd_pairs nil)) ->
  Frontend.Globals.ext_rename (Frontend.Temps.sw_app (Frontend.Temps.sw_build export_back_pairs nil)) ->
  forward_simulation (Clight.semantics1 HelperExports.ExportWrapOfWrap.prog)
    (Frontend.Globals.rn_sem (Frontend.Globals.sw_bij (Frontend.Temps.sw_build export_fwd_pairs nil))
       (Clight.semantics1 export_named)) /\
  forward_simulation (Clight.semantics1 export_named)
    (Frontend.Globals.rn_sem (Frontend.Globals.sw_bij (Frontend.Temps.sw_build export_back_pairs nil))
       (Clight.semantics1 HelperExports.ExportWrapOfWrap.prog)).
Proof.
  intros X X'. split.
  - first [exact (Frontend.Globals.tags_globals_sim _ _ _ _ _ export_tagged_check export_named_check X) |
           eapply Frontend.Globals.tags_globals_sim;
             [exact export_tagged_check | exact export_named_check | exact X]].
  - first [exact (Frontend.Globals.tags_globals_sim _ _ _ _ _ export_named_tags_back_check
                    export_named_back_check X') |
           eapply Frontend.Globals.tags_globals_sim;
             [exact export_named_tags_back_check | exact export_named_back_check | exact X']].
Qed.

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

(** ** K49 at the link: lean.h's NULL test at the linked program's runs *)

(** At the link of the model with [export_named], on K38's domain, the model's [mi_malloc] at
    [model_sem_at] of the linked global environment (every caller continuation) returns a fresh
    block at offset 0, at which lean.h's NULL test steps to [Sskip], at every global environment,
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

(** ** Every link of the model simulates its unlinked program at the model's contracts

  At a link [p] of the model, the model's three functions are [p]'s own internal functions.
  [model_K ge name sg] is the contract of the outcomes of [model_sem_at ge k name sg] at every
  caller continuation [k]; [model_table ge] lists the three functions by identifier, C name and
  contract; [unlinked p] is [p] with the three functions replaced by externals of their names at
  their types ([SemK.ext_table], [CallsAdmitted.ext_prog]).  [link_runs_at_model]: at every link
  of the model in which no other external has one of the three names, [p] simulates
  [unlinked p] run with the model's contracts in the step ([SemK.sem_K]: a call of one of the
  three externals returns by [model_sem_at] of the link), at [function_entry2]
  ([SemK.internalize_K]).  [export_link_runs_at_model] is its instance at the link with
  [export_named]; [unlinked p] is not [export_named] (K52, [export_layout_sim], below). *)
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

(** EVERY LINK OF THE MODEL SIMULATES ITS UNLINKED PROGRAM AT THE MODEL'S CONTRACTS: at every
    link [p] of the model as in [link_internalized], [p] simulates [unlinked p] (not the export:
    [export_layout_sim]) with the model's contracts in the step ([SemK.internalize_K] at
    [function_entry2]).  Every link of the model. *)
Theorem link_runs_at_model: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  Bridge.SemK.kt_none (model_kt p) (prog_defs p) = true ->
  forward_simulation (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p)) (Clight.semantics2 p).
Proof.
  intros tp p L KN.
  exact (Bridge.SemK.internalize_K function_entry2 Bridge.Internalize.entry2_cenv (model_kt p)
    (unlinked p) p (link_internalized tp p L KN)).
Qed.

(** The definitions of every link of the model with a program [tp] are those of the link of
    the global definitions (every [tp]; computed at each [tp] below). *)
Lemma link_defs_of: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  prog_defs p = match link (program_of_program Bridge.AllocModelC.prog) (program_of_program tp) with
                | Some q => AST.prog_defs q | None => nil end.
Proof.
  intros tp p L. destruct (link_program_defs _ _ _ _ L) as (q & LQ & D). rewrite D, LQ. reflexivity.
Qed.

(** The definitions of the link of the model with [export_named] (computed). *)
Definition link_ast_defs : list (ident * globdef Clight.fundef type) :=
  match link (program_of_program Bridge.AllocModelC.prog) (program_of_program export_named) with
  | Some q => AST.prog_defs q
  | None => nil
  end.

Lemma link_defs_eq: forall p, link Bridge.AllocModelC.prog export_named = Some p ->
  prog_defs p = link_ast_defs.
Proof. intros p L. exact (link_defs_of export_named p L). Qed.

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

(** ** K52 at CompCert's simulation is false: [_malloc] is public in every link of the model

  CompCert's [forward_simulation] (common/Smallstep.v) asks, in its field
  [fsim_public_preserved], that the two semantics have the same public symbols.  LinkPublic.v
  ([no_fsim_public], [sem_K_public], [pub_b_ext]) proves the obstruction at every link: [LinkPublic.link_no_fsim], at every link [p]
  of every program [mp] with every program [tp], a name public and defined in [mp] and not in
  [tp] leaves no [forward_simulation] from [SemK.sem_K KT1 fe1 tp] to
  [SemK.sem_K KT2 fe2 (CallsAdmitted.ext_prog t p)].  [link_malloc_public]: in every link [p] of
  the model, [_malloc] is public and defined ([LinkPublic.pub_b_link]).  [layout_no_fsim]: the
  instance at the model and [_malloc]: at every link [p] of the model with a program [tp] in
  which [_malloc] is not both public and defined ([Public.pub_b tp _malloc = false]), there is
  no CompCert [forward_simulation] from [SemK.sem_K KT1 fe1 tp] to
  [SemK.sem_K KT2 fe2 (unlinked p)], at every [KT1], [fe1], [KT2] and [fe2].  The first form
  of K52, over the first forms of [export_named] and the model in frozen/, is refuted by the
  instance there: frozen/AllocLinkFalse.v's [export_layout_false].  It says nothing about the open form below, a
  [BackendCertificateSemantics.lean_forward_simulation], which has no public-symbol field. *)
Lemma link_malloc_public: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  Frontend.Public.pub_b p Bridge.AllocModelC._malloc = true.
Proof.
  intros tp p L.
  exact (Bridge.LinkPublic.pub_b_link _ _ _ Bridge.AllocModelC._malloc L ltac:(vm_compute; reflexivity)).
Qed.

Theorem layout_no_fsim: forall tp p KT1 fe1 KT2 fe2, link Bridge.AllocModelC.prog tp = Some p ->
  Frontend.Public.pub_b tp Bridge.AllocModelC._malloc = false ->
  ~ forward_simulation (Bridge.SemK.sem_K KT1 fe1 tp) (Bridge.SemK.sem_K KT2 fe2 (unlinked p)).
Proof.
  intros tp p KT1 fe1 KT2 fe2 L P. unfold unlinked.
  exact (Bridge.LinkPublic.link_no_fsim _ _ _ Bridge.AllocModelC._malloc _ _ _ _ _ L
    ltac:(vm_compute; reflexivity) P).
Qed.

(** No memory injection [j] gives CompCert's [Events.symbols_inject j] from the global
    environment of [tp] to that of [unlinked p], at every link [p] of the model with every
    program [tp] without a public, defined [malloc] ([LinkPublic.link_no_inject] at [_malloc]);
    [export_no_inject]: at [export_named].  So a proof of K52 under
    [Mem.inject] cannot take the export's other external calls through [ec_mem_inject] of
    [external_functions_properties] at those two environments. *)
Theorem layout_no_inject: forall tp p j, link Bridge.AllocModelC.prog tp = Some p ->
  Frontend.Public.pub_b tp Bridge.AllocModelC._malloc = false ->
  ~ Events.symbols_inject j (Clight.globalenv tp) (Clight.globalenv (unlinked p)).
Proof.
  intros tp p j L P. unfold unlinked.
  exact (Bridge.LinkPublic.link_no_inject _ _ _ Bridge.AllocModelC._malloc _ j L
    ltac:(vm_compute; reflexivity) P).
Qed.

Corollary export_no_inject: forall p j, link Bridge.AllocModelC.prog export_named = Some p ->
  ~ Events.symbols_inject j (Clight.globalenv export_named) (Clight.globalenv (unlinked p)).
Proof. intros p j L. exact (layout_no_inject _ _ j L ltac:(vm_compute; reflexivity)). Qed.

(** ** Runs that end: a [lean_forward_simulation] from the run of one program

  [ends L r n s]: every run of [L] from [s] is silent and reaches, within [n] steps, a final
  state of result [r], the only result there, with no step after it: each state of the run
  that is not final has a step ([ends_step]'s progress premise), so no run from
  [s] gets stuck before a final state.  [lsim_of_ends]: if every initial state of [L1] ends
  that way and is not final, and [L2] has an initial state with a silent run to a final state
  of result [r], then [L2] simulates [L1] ([BackendCertificateSemantics.lean_forward_simulation];
  every pair of semantics).  [WeakEnds] (after [caller_runs_as_link]) holds a weaker [ends]
  without the progress premise, under which a stuck state that is not final ends vacuously,
  with its lemmas; [ends_old]: every [ends] state is a [WeakEnds.ends]
  state. *)
Inductive ends (L: Smallstep.semantics) (r: int) : nat -> Smallstep.state L -> Prop :=
  | ends_final: forall n s, Smallstep.final_state L s r ->
      (forall r', Smallstep.final_state L s r' -> r' = r) ->
      (forall t s', ~ Smallstep.step L (Smallstep.globalenv L) s t s') -> ends L r n s
  | ends_step: forall n s, (forall r', ~ Smallstep.final_state L s r') ->
      (exists t s', Smallstep.step L (Smallstep.globalenv L) s t s') ->
      (forall t s', Smallstep.step L (Smallstep.globalenv L) s t s' -> t = E0 /\ ends L r n s') ->
      ends L r (S n) s.

Lemma ends_inv: forall L r n s t s', ends L r n s -> Smallstep.step L (Smallstep.globalenv L) s t s' ->
  exists n', n = S n' /\ t = E0 /\ ends L r n' s'.
Proof.
  intros L r n s t s' E HS. destruct E as [n s F U N | n s N P ST].
  - destruct (N t s' HS).
  - destruct (ST t s' HS) as [T E]. exists n. auto.
Qed.

Lemma ends_cases: forall L r n s, ends L r n s ->
  (Smallstep.final_state L s r /\ forall r', Smallstep.final_state L s r' -> r' = r) \/
  (forall r', ~ Smallstep.final_state L s r').
Proof. intros L r n s E. destruct E as [n s F U N | n s N P ST]; [left; auto | right; exact N]. Qed.

Theorem lsim_of_ends: forall (L1 L2: Smallstep.semantics) r N t0 t1,
  (forall s, Smallstep.initial_state L1 s -> ends L1 r N s /\ forall r', ~ Smallstep.final_state L1 s r') ->
  Smallstep.initial_state L2 t0 ->
  star (Smallstep.step L2) (Smallstep.globalenv L2) t0 E0 t1 ->
  Smallstep.final_state L2 t1 r ->
  Bridge.BackendCertificateSemantics.lean_forward_simulation L1 L2.
Proof.
  intros L1 L2 r N t0 t1 INIT I0 R F1.
  destruct (star_starN R) as [c RN].
  apply (@Bridge.BackendCertificateSemantics.Lean_forward_simulation L1 L2 nat lt
    (fun n s t => ends L1 r n s /\ (t = t1 \/ (t = t0 /\ forall r', ~ Smallstep.final_state L1 s r')))).
  - exact Wf_nat.lt_wf.
  - intros s I. destruct (INIT s I) as [E NF]. exists N, t0.
    split; [exact I0 | split; [exact E | right; split; [reflexivity | exact NF]]].
  - intros n s t r' [E M] F. destruct M as [T | [T NF]]; subst t.
    + destruct (ends_cases _ _ _ _ E) as [[_ U] | NF]; [rewrite (U r' F); exact F1 | destruct (NF r' F)].
    + destruct (NF r' F).
  - intros n s s' t tr HS [E M].
    destruct (ends_inv _ _ _ _ _ _ E HS) as (n' & EN & ET & E'). subst n tr.
    destruct M as [T | [T NF]]; subst t.
    + exists n', t1, O. split; [apply starN_refl|].
      split; [right; apply Nat.lt_succ_diag_r | split; [exact E' | left; reflexivity]].
    + destruct (ends_cases _ _ _ _ E') as [[F' _] | NF'].
      * exists n', t1, c. split; [exact RN|].
        split; [right; apply Nat.lt_succ_diag_r | split; [exact E' | left; reflexivity]].
      * exists n', t0, O. split; [apply starN_refl|].
        split; [right; apply Nat.lt_succ_diag_r | split; [exact E' | right; split; [reflexivity | exact NF']]].
Qed.

(** ** What is left: the export's runs in the link (K52: as stated proved vacuously below, [export_layout_vacuous]; its intended content OPEN, no axiom)

  [layout_lsim tp]: at every link [p] of the model with [tp], [unlinked p] simulates [tp], both
  run with the model's contracts in the step, as a
  [BackendCertificateSemantics.lean_forward_simulation] (the project's record: initial states,
  final states and steps, no public-symbol field).  [export_layout_sim] (K52) is
  [layout_lsim export_named].  An explicit weakening of the same simulation as CompCert's
  [forward_simulation], whose field
  [fsim_public_preserved] asks the two semantics to have the same public symbols; [layout_lsim]
  drops that preservation and keeps only the initial, final and step parts.  The weakening is
  strict: [layout_lsim_of_fsim] (after [caller_runs_as_link]) gives [layout_lsim tp] from the
  [forward_simulation] form at every [tp], and [layout_weakening_strict] shows [layout_lsim]
  at [alloc_caller], where the [forward_simulation] form is false.  The [forward_simulation]
  form is false at every [tp] without a public, defined [malloc] ([layout_no_fsim] above:
  [_malloc] is public in the link and in [unlinked p], not in [export_named]); the first form
  of K52, over the first forms of [export_named] and the model in frozen/, is refuted in
  frozen/AllocLinkFalse.v ([export_layout_false]).  The
  differences between [export_named] and [unlinked p]
  that a proof must handle, as this file states them: [unlinked p]'s definitions are those of
  the link, in [PTree.elements] order (not the export's order, so [Genv.globalenv] numbers the
  blocks differently), with the model's [malloc] ([EF_malloc]) as one more definition and one
  more public name; [link_model_types_agree] (below) shows the three functions of the model at
  the export's types.  That nothing else differs is not stated in this file.  It is stated, not
  proved: a proof needs a memory injection [j] from the export's blocks to the link's blocks
  (the permutation of the global blocks, then the fresh blocks in allocation order), a Clight
  simulation under [Mem.inject] (as [SimplLocalsproof] does it, for [function_entry2]), every
  other external call through [ec_mem_inject] of [external_functions_properties] (whose
  [symbols_inject] asks the public names to agree, which [malloc] breaks: [layout_no_inject]
  above, so such a proof calls them at the export's symbol environment on both sides), and the
  model's three contracts transported along
  [j] (their bodies call [malloc] and store into the fresh block only).
  [link_lsim_of_layout]: given [layout_lsim tp], every link of the model with [tp] in which no
  other external has one of the three names simulates [tp] (composed with
  [link_runs_at_model] by [LeanSim.lean_compose_fsim]; every [tp]).
  [export_runs_as_link_of_layout]: given K52, the link simulates [export_named].  The premise is
  satisfiable at one program: [caller_layout] (below) proves [layout_lsim alloc_caller].  At
  [export_named] it holds vacuously ([export_layout_vacuous], after
  [export_fsim_false]: [export_named] at [function_entry2] is stuck after ten silent steps), so
  the construction above is needed for K52's intended content, not for K52 as stated. *)
Definition layout_lsim (tp: Clight.program) : Prop :=
  forall p, link Bridge.AllocModelC.prog tp = Some p ->
  Bridge.BackendCertificateSemantics.lean_forward_simulation
    (Bridge.SemK.sem_K (model_kt p) function_entry2 tp)
    (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p)).

Definition export_layout_sim : Prop := layout_lsim export_named.

Theorem link_lsim_of_layout: forall tp p, layout_lsim tp -> link Bridge.AllocModelC.prog tp = Some p ->
  Bridge.SemK.kt_none (model_kt p) (prog_defs p) = true ->
  Bridge.BackendCertificateSemantics.lean_forward_simulation
    (Bridge.SemK.sem_K (model_kt p) function_entry2 tp) (Clight.semantics2 p).
Proof.
  intros tp p LS L KN.
  exact (Frontend.LeanSim.lean_compose_fsim _ _ _ (LS p L) (link_runs_at_model tp p L KN)).
Qed.

Theorem export_runs_as_link_of_layout: export_layout_sim ->
  exists p, link Bridge.AllocModelC.prog export_named = Some p /\
  Bridge.BackendCertificateSemantics.lean_forward_simulation
    (Bridge.SemK.sem_K (model_kt p) function_entry2 export_named) (Clight.semantics2 p).
Proof.
  intros LS. destruct alloc_link_exists as [p L]. exists p. split; [exact L|].
  exact (Frontend.LeanSim.lean_compose_fsim _ _ _ (LS p L) (export_link_sim p L)).
Qed.

(** ** K52's premise at one program: a [main] that calls [lean_alloc_small_object_core(16)]

  [alloc_caller]: [main] calls the model's [lean_alloc_small_object_core] (declared as the
  external [SemK.helper_ef] at the core's type, as [unlinked p] has it) with 16 and returns 0.
  [caller_link_exists] (computed): CompCert's linker links it with the model.
  [caller_layout]: [layout_lsim alloc_caller], at every link [p]: every run of [alloc_caller]
  with the model's contracts ends in [main]'s return of 0 after the call ([src_init], the call's
  contract by [AllocModel.core_back_at]); each state of the run before that return has a step
  ([src_go_entry], [src_go_body], [src_go_callstmt], [src_go_call] (the
  core's contract at every memory, [core_K16]), [src_go_back], [src_go_skip], [src_go_ret1]), so
  no run is stuck; and [unlinked p] has that run ([lsim_of_ends]; its call runs the core's body
  at the link, [AllocModel.core_run]).  [caller_runs_as_link]:
  the link simulates [alloc_caller] run with the model's contracts ([link_lsim_of_layout]).
  No external call of [alloc_caller] or of the link goes to [external_functions_sem].  One
  program. *)
Definition core_fd : Clight.fundef :=
  Bridge.CallsAdmitted.ext_fd
    (Bridge.SemK.helper_ef "lean_alloc_small_object_core"%string Bridge.AllocModelC.f_lean_alloc_small_object_core)
    Bridge.AllocModelC.f_lean_alloc_small_object_core.

Local Notation call16 := (Scall None (Evar Bridge.AllocModelC._lean_alloc_small_object_core
  (Tfunction (tuint :: nil) (fn_return Bridge.AllocModelC.f_lean_alloc_small_object_core) cc_default))
  (Econst_int (Int.repr 16) tuint :: nil)) (only parsing).
Local Notation ret0 := (Sreturn (Some (Econst_int (Int.repr 0) tint))) (only parsing).

Definition caller_main : function := {|
  fn_return := tint; fn_callconv := cc_default; fn_params := nil; fn_vars := nil; fn_temps := nil;
  fn_body := Ssequence call16 ret0 |}.

Definition alloc_caller : Clight.program :=
  mkprogram nil
    ((Bridge.AllocModelC._lean_alloc_small_object_core, Gfun core_fd) ::
     (Bridge.AllocModelC._main, Gfun (Internal caller_main)) :: nil)
    (Bridge.AllocModelC._lean_alloc_small_object_core :: Bridge.AllocModelC._main :: nil)
    Bridge.AllocModelC._main Logic.I.

Lemma link_exists_of: forall (p1 p2: Clight.program),
  match link (program_of_program p1) (program_of_program p2) with Some _ => true | None => false end = true ->
  match link (prog_types p1) (prog_types p2) with Some _ => true | None => false end = true ->
  exists p, link p1 p2 = Some p.
Proof.
  intros p1 p2.
  destruct (link (program_of_program p1) (program_of_program p2)) as [q|] eqn:L1;
    [|intros D; cbv iota in D; discriminate D].
  destruct (link (prog_types p1) (prog_types p2)) as [t|] eqn:L2;
    [|intros _ T; cbv iota in T; discriminate T].
  intros _ _. exact (link_program_some _ _ _ q t L1 L2).
Qed.

Lemma caller_link_exists: exists p, link Bridge.AllocModelC.prog alloc_caller = Some p.
Proof. apply link_exists_of; vm_compute; reflexivity. Qed.

Definition caller_ast_defs : list (ident * globdef Clight.fundef type) :=
  match link (program_of_program Bridge.AllocModelC.prog) (program_of_program alloc_caller) with
  | Some q => AST.prog_defs q
  | None => nil
  end.

Lemma caller_defs_eq: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p ->
  prog_defs p = caller_ast_defs.
Proof. intros p L. exact (link_defs_of alloc_caller p L). Qed.

Lemma caller_kt_none: forall ge, Bridge.SemK.kt_none (Bridge.SemK.kt_of (model_table ge)) caller_ast_defs = true.
Proof. intros ge. vm_compute. reflexivity. Qed.

(** The table of [unlinked p] at every link [p] of the model: the model's three functions as the
    externals [SemK.helper_ef] of their names. *)
Definition model_ext : list (ident * Clight.fundef) :=
  (Bridge.AllocModelC._lean_alloc_small_object_core, core_fd) ::
  (Bridge.AllocModelC._lean_inc_heartbeat, Bridge.CallsAdmitted.ext_fd
     (Bridge.SemK.helper_ef "lean_inc_heartbeat"%string Bridge.AllocModelC.f_lean_inc_heartbeat)
     Bridge.AllocModelC.f_lean_inc_heartbeat) ::
  (Bridge.AllocModelC._mi_malloc, Bridge.CallsAdmitted.ext_fd
     (Bridge.SemK.helper_ef "mi_malloc"%string Bridge.AllocModelC.f_mi_malloc)
     Bridge.AllocModelC.f_mi_malloc) :: nil.

Lemma unlinked_table: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  Bridge.SemK.ext_table p (model_table (Clight.globalenv p)) = model_ext.
Proof.
  intros tp p L. unfold model_table. cbn [Bridge.SemK.ext_table].
  rewrite (model_defmap_link tp p Bridge.AllocModelC._lean_alloc_small_object_core
    Bridge.AllocModelC.f_lean_alloc_small_object_core L ltac:(vm_compute; reflexivity)).
  rewrite (model_defmap_link tp p Bridge.AllocModelC._lean_inc_heartbeat
    Bridge.AllocModelC.f_lean_inc_heartbeat L ltac:(vm_compute; reflexivity)).
  rewrite (model_defmap_link tp p Bridge.AllocModelC._mi_malloc
    Bridge.AllocModelC.f_mi_malloc L ltac:(vm_compute; reflexivity)).
  reflexivity.
Qed.

(** [unl_defs_of]: at every link [p] of the model with every [tp], the definitions of
    [unlinked p] are those of [p] with the model's three functions as externals;
    [unl_found_at]: a function of those definitions is found at its symbol in [unlinked p]'s
    environment (every [p]); [unl_defs] and [unl_found] at [alloc_caller]. *)
Lemma unl_defs_of: forall tp p defs, link Bridge.AllocModelC.prog tp = Some p -> prog_defs p = defs ->
  prog_defs (unlinked p) = map (Bridge.CallsAdmitted.ext_def model_ext) defs.
Proof.
  intros tp p defs L E. unfold unlinked. rewrite (unlinked_table tp p L).
  change (prog_defs (Bridge.CallsAdmitted.ext_prog model_ext p))
    with (map (Bridge.CallsAdmitted.ext_def model_ext) (prog_defs p)).
  rewrite E. reflexivity.
Qed.

Lemma unl_found_at: forall p defs, prog_defs (unlinked p) = defs -> forall id fd,
  (PTree_Properties.of_list defs) ! id = Some (Gfun fd) ->
  exists b, Genv.find_symbol (Clight.globalenv (unlinked p)) id = Some b /\
    Genv.find_funct_ptr (Clight.globalenv (unlinked p)) b = Some fd.
Proof.
  intros p defs E id fd D.
  assert (D2: (prog_defmap (program_of_program (unlinked p))) ! id = Some (Gfun fd)).
  { unfold prog_defmap. change (AST.prog_defs (program_of_program (unlinked p))) with (prog_defs (unlinked p)).
    rewrite E. exact D. }
  destruct (proj1 (Genv.find_def_symbol _ _ _) D2) as (b & S & F).
  exists b. split; [exact S | exact (proj2 (Genv.find_funct_ptr_iff _ _ _) F)].
Qed.

Lemma unl_defs: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p ->
  prog_defs (unlinked p) = map (Bridge.CallsAdmitted.ext_def model_ext) caller_ast_defs.
Proof. intros p L. exact (unl_defs_of alloc_caller p _ L (caller_defs_eq p L)). Qed.

Lemma unl_found: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall id fd,
  (PTree_Properties.of_list (map (Bridge.CallsAdmitted.ext_def model_ext) caller_ast_defs)) ! id = Some (Gfun fd) ->
  exists b, Genv.find_symbol (Clight.globalenv (unlinked p)) id = Some b /\
    Genv.find_funct_ptr (Clight.globalenv (unlinked p)) b = Some fd.
Proof. intros p L. exact (unl_found_at p _ (unl_defs p L)). Qed.

Lemma unl_main: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  prog_main (unlinked p) = Bridge.AllocModelC._main.
Proof.
  intros tp p L. destruct (proj1 (link_linkorder _ _ _ L)) as [LO _]. destruct LO as (MAIN & _ & _).
  change (prog_main (unlinked p)) with (AST.prog_main (program_of_program p)).
  rewrite <- MAIN. reflexivity.
Qed.

Lemma no_gvar_in: forall (l: list (ident * globdef Clight.fundef type)),
  forallb (fun d => match snd d with Gvar _ => false | Gfun _ => true end) l = true ->
  forall id v, ~ In (id, Gvar v) l.
Proof.
  induction l as [|d l IH]; intros F id v IN; [destruct IN|].
  cbn [forallb] in F. apply andb_prop in F. destruct F as [F1 F2].
  destruct IN as [E|IN]; [subst d; cbn in F1; discriminate F1 | exact (IH F2 id v IN)].
Qed.

Lemma kt_core: forall ge,
  Bridge.SemK.kt_of (model_table ge)
    (Bridge.SemK.helper_ef "lean_alloc_small_object_core"%string Bridge.AllocModelC.f_lean_alloc_small_object_core) =
  Some (model_K ge "lean_alloc_small_object_core"%string Bridge.LeanRuntimeHelpers.sig_alloc_small_object_core).
Proof. intros ge. first [reflexivity | (vm_compute; reflexivity)]. Qed.

Lemma cast_ii: forall i m v, sem_cast (Vint i) tint tint m = Some v -> v = Vint i.
Proof. intros i m v H. cbn in H. first [congruence | (inversion H; reflexivity)]. Qed.

Lemma star_E0: forall (G S: Type) (st: G -> S -> trace -> S -> Prop) ge s1 s2 s3,
  st ge s1 E0 s2 -> star st ge s2 E0 s3 -> star st ge s1 E0 s3.
Proof. intros G S st ge s1 s2 s3 H R. eapply star_step; [exact H | exact R | reflexivity]. Qed.

Local Notation srcK p := (Bridge.SemK.sem_K (model_kt p) function_entry2 alloc_caller).

Ltac sem_red H := cbn [Smallstep.step Smallstep.globalenv Smallstep.final_state Smallstep.initial_state
  Bridge.SemK.sem_K] in H.

Ltac sgo := match goal with
  | g := Genv.globalenv _ |- _ => unfold g in *; clear g
  | H: context [fn_vars caller_main] |- _ => progress cbn [fn_vars caller_main] in H
  | H: context [fn_params caller_main] |- _ => progress cbn [fn_params caller_main] in H
  | H: context [fn_temps caller_main] |- _ => progress cbn [fn_temps caller_main] in H
  | H: context [fn_return caller_main] |- _ => progress cbn [fn_return caller_main] in H
  | H: context [fn_body caller_main] |- _ => progress cbn [fn_body caller_main] in H
  | H: Bridge.Internalize.stepf _ _ _ _ _ |- _ => unfold Bridge.Internalize.stepf in H; inversion H; clear H; subst
  | H: sem_cast (Vint _) tint tint _ = Some _ |- _ => apply cast_ii in H; subst
  | H: Genv.find_funct_ptr _ ?b = Some _ |- _ =>
      tryif is_var b then fail else (vm_compute in H; inversion H; clear H; subst)
  | _ => Bridge.AllocModel.go1
  end.

(** The core's contract at 16 holds at every memory ([core_mem]: the model's allocation and
    three stores succeed at every memory; [core_K16]); [caller_found]: the core in
    [alloc_caller]'s environment.  The [src_go_*] lemmas: each state of [alloc_caller]'s run
    before [main]'s return has a step (the progress premise of [ends_step]). *)
Lemma core_mem: forall m, exists m1 b m2 m3 m4,
  Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_intu (Int.repr 16))) = (m1, b) /\
  Mem.store Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu (Int.repr 16))) = Some m2 /\
  Mem.store Mint64 m2 b 0 (Vlong Int64.zero) = Some m3 /\
  Mem.store Mint16unsigned m3 b 4 (Vint (Int.repr 16)) = Some m4.
Proof.
  intros m0.
  assert (SZ: size_chunk Mptr = 8) by reflexivity.
  assert (AL: align_chunk Mptr = 8) by reflexivity.
  assert (U: Ptrofs.unsigned (Ptrofs.of_intu (Int.repr 16)) = 16) by reflexivity.
  destruct (Mem.alloc m0 (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_intu (Int.repr 16))))
    as [m1 b] eqn:A.
  assert (V: forall chunk ofs, - size_chunk Mptr <= ofs -> ofs + size_chunk chunk <= 16 ->
            (align_chunk chunk | ofs) -> Mem.valid_access m1 chunk b ofs Writable).
  { intros chunk ofs Lo Hh D. apply Mem.valid_access_implies with Freeable; [|constructor].
    eapply Mem.valid_access_alloc_same; [exact A | exact Lo | rewrite U; exact Hh | exact D]. }
  destruct (Mem.valid_access_store m1 Mptr b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu (Int.repr 16))))
    as [m2 S1].
  { apply V; [lia | lia | rewrite AL, SZ; exists (-1); reflexivity]. }
  destruct (Mem.valid_access_store m2 Mint64 b 0 (Vlong Int64.zero)) as [m3 S2].
  { eapply Mem.store_valid_access_1; [exact S1|].
    apply V; [lia | cbn; lia | apply Z.divide_0_r]. }
  destruct (Mem.valid_access_store m3 Mint16unsigned b 4 (Vint (Int.repr 16))) as [m4 S3].
  { eapply Mem.store_valid_access_1; [exact S2|].
    eapply Mem.store_valid_access_1; [exact S1|].
    apply V; [lia | cbn; lia | exists 2; reflexivity]. }
  exists m1, b, m2, m3, m4. split; [first [exact A | reflexivity] | split; [exact S1 | split; [exact S2 | exact S3]]].
Qed.

Lemma core_K16: forall ge m, Bridge.AllocModel.malloc_at ge -> exists t v m',
  model_K ge "lean_alloc_small_object_core"%string Bridge.LeanRuntimeHelpers.sig_alloc_small_object_core
    (Vint (Int.repr 16) :: nil) m t v m'.
Proof.
  intros ge m MA. destruct (core_mem m) as (m1 & b & m2 & m3 & m4 & A & S1 & S2 & S3).
  exists E0, (Vptr b Ptrofs.zero), m4. unfold model_K. intros k KC.
  unfold Bridge.AllocModel.model_sem_at. rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit.
  exact (Bridge.AllocModel.core_run ge k (Int.repr 16) m m1 b m2 m3 m4 MA KC A S1 S2 S3).
Qed.

Lemma caller_found: exists b,
  Genv.find_symbol (Clight.globalenv alloc_caller) Bridge.AllocModelC._lean_alloc_small_object_core = Some b /\
  Genv.find_funct_ptr (Clight.globalenv alloc_caller) b = Some core_fd.
Proof.
  assert (D: (prog_defmap (program_of_program alloc_caller)) ! Bridge.AllocModelC._lean_alloc_small_object_core =
    Some (Gfun core_fd)) by (vm_compute; reflexivity).
  destruct (proj1 (Genv.find_def_symbol _ _ _) D) as (b & S & F).
  exists b. split; [exact S | exact (proj2 (Genv.find_funct_ptr_iff _ _ _) F)].
Qed.

Lemma src_go_ret1: forall p le m, exists t s',
  Smallstep.step (srcK p) (Smallstep.globalenv (srcK p)) (State caller_main ret0 Kstop empty_env le m) t s'.
Proof.
  intros p le m.
  assert (C0: sem_cast (Vint (Int.repr 0)) tint tint m = Some (Vint (Int.repr 0))) by reflexivity.
  do 2 eexists. cbn [Smallstep.step Smallstep.globalenv Bridge.SemK.sem_K].
  eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
  unfold Bridge.Internalize.stepf. eapply step_return_1; [constructor | exact C0 | reflexivity].
Qed.

Lemma src_go_skip: forall p le m, exists t s',
  Smallstep.step (srcK p) (Smallstep.globalenv (srcK p))
    (State caller_main Sskip (Kseq ret0 Kstop) empty_env le m) t s'.
Proof.
  intros p le m. do 2 eexists. cbn [Smallstep.step Smallstep.globalenv Bridge.SemK.sem_K].
  eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
  unfold Bridge.Internalize.stepf. eapply step_skip_seq.
Qed.

Lemma src_go_back: forall p v le m, exists t s',
  Smallstep.step (srcK p) (Smallstep.globalenv (srcK p))
    (Returnstate v (Kcall None caller_main empty_env le (Kseq ret0 Kstop)) m) t s'.
Proof.
  intros p v le m. do 2 eexists. cbn [Smallstep.step Smallstep.globalenv Bridge.SemK.sem_K].
  eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
  unfold Bridge.Internalize.stepf. eapply step_returnstate.
Qed.

Lemma src_go_call: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall targs tres cc le m,
  exists t s', Smallstep.step (srcK p) (Smallstep.globalenv (srcK p))
    (Callstate (External (Bridge.SemK.helper_ef "lean_alloc_small_object_core"%string
       Bridge.AllocModelC.f_lean_alloc_small_object_core) targs tres cc) (Vint (Int.repr 16) :: nil)
     (Kcall None caller_main empty_env le (Kseq ret0 Kstop)) m) t s'.
Proof.
  intros p L targs tres cc le m.
  destruct (core_K16 (Clight.globalenv p) m (malloc_at_link alloc_caller p L)) as (t & v & m' & K).
  exists t, (Returnstate v (Kcall None caller_main empty_env le (Kseq ret0 Kstop)) m').
  cbn [Smallstep.step Smallstep.globalenv Bridge.SemK.sem_K].
  eapply Bridge.SemK.stepK_contract; [unfold model_kt; exact (kt_core (Clight.globalenv p)) | exact K].
Qed.

Lemma src_go_callstmt: forall p le m, exists t s',
  Smallstep.step (srcK p) (Smallstep.globalenv (srcK p))
    (State caller_main call16 (Kseq ret0 Kstop) empty_env le m) t s'.
Proof.
  intros p le m. destruct caller_found as (bc & FSc & FFc).
  assert (C16: sem_cast (Vint (Int.repr 16)) tuint tuint m = Some (Vint (Int.repr 16))) by reflexivity.
  do 2 eexists. cbn [Smallstep.step Smallstep.globalenv Bridge.SemK.sem_K].
  eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
  unfold Bridge.Internalize.stepf. eapply step_call.
  - reflexivity.
  - eapply eval_Elvalue; [apply eval_Evar_global; [reflexivity | exact FSc] | apply deref_loc_reference; reflexivity].
  - eapply eval_Econs; [constructor | exact C16 | constructor].
  - rewrite Genv.find_funct_find_funct_ptr. exact FFc.
  - reflexivity.
Qed.

Lemma src_go_body: forall p le m, exists t s',
  Smallstep.step (srcK p) (Smallstep.globalenv (srcK p))
    (State caller_main (Ssequence call16 ret0) Kstop empty_env le m) t s'.
Proof.
  intros p le m. do 2 eexists. cbn [Smallstep.step Smallstep.globalenv Bridge.SemK.sem_K].
  eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
  unfold Bridge.Internalize.stepf. eapply step_seq.
Qed.

Lemma src_go_entry: forall p m, exists t s',
  Smallstep.step (srcK p) (Smallstep.globalenv (srcK p)) (Callstate (Internal caller_main) nil Kstop m) t s'.
Proof.
  intros p m. do 2 eexists. cbn [Smallstep.step Smallstep.globalenv Bridge.SemK.sem_K].
  eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
  unfold Bridge.Internalize.stepf. eapply step_internal_function.
  econstructor; [constructor | constructor | intros x y X; destruct X | constructor | reflexivity].
Qed.

Ltac src_step P := apply ends_step;
  [intros ? F; sem_red F; inversion F
  | exact P
  | intros ? ? H; sem_red H; inversion H; clear H; subst; repeat sgo; try (split; [reflexivity|])].

Lemma src_ret: forall p m, ends (srcK p) (Int.repr 0) 0 (Returnstate (Vint (Int.repr 0)) Kstop m).
Proof.
  intros p m. apply ends_final.
  - exact (final_state_intro _ _).
  - intros r' F. sem_red F. inversion F; subst; reflexivity.
  - intros t s' H. sem_red H. inversion H; clear H; subst; repeat sgo.
Qed.

Lemma src_ret1: forall p le m, ends (srcK p) (Int.repr 0) 1 (State caller_main ret0 Kstop empty_env le m).
Proof. intros p le m. src_step (src_go_ret1 p le m). apply src_ret. Qed.

Lemma src_skip: forall p le m,
  ends (srcK p) (Int.repr 0) 2 (State caller_main Sskip (Kseq ret0 Kstop) empty_env le m).
Proof. intros p le m. src_step (src_go_skip p le m). apply src_ret1. Qed.

Lemma src_back: forall p v le m,
  ends (srcK p) (Int.repr 0) 3 (Returnstate v (Kcall None caller_main empty_env le (Kseq ret0 Kstop)) m).
Proof. intros p v le m. src_step (src_go_back p v le m). apply src_skip. Qed.

Lemma src_call: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall targs tres cc le m,
  ends (srcK p) (Int.repr 0) 4
    (Callstate (External (Bridge.SemK.helper_ef "lean_alloc_small_object_core"%string
       Bridge.AllocModelC.f_lean_alloc_small_object_core) targs tres cc) (Vint (Int.repr 16) :: nil)
     (Kcall None caller_main empty_env le (Kseq ret0 Kstop)) m).
Proof.
  intros p L targs tres cc le m. apply ends_step.
  - intros r' F. sem_red F. inversion F.
  - exact (src_go_call p L targs tres cc le m).
  - intros t s' H. sem_red H. inversion H; clear H; subst.
    + exfalso. match goal with KF: Bridge.SemK.kfree _ _ |- _ =>
        pose proof (KF _ _ _ _ _ _ _ eq_refl) as E end.
      pose proof (eq_trans (eq_sym E) (kt_core (Clight.globalenv p))) as E'. discriminate E'.
    + match goal with K1: model_kt p _ = Some _ |- _ =>
        pose proof (eq_trans (eq_sym K1) (kt_core (Clight.globalenv p))) as K3;
        injection K3 as K3; subst end.
      match goal with K2: model_K _ _ _ _ _ _ _ _ |- _ =>
        specialize (K2 Kstop I); unfold Bridge.AllocModel.model_sem_at in K2;
        rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit in K2;
        pose proof (Bridge.AllocModel.core_back_at _ _ _ _ _ _ _ (malloc_at_link alloc_caller p L) K2) as B end.
      inversion B; subst. split; [reflexivity | apply src_back].
Qed.

Lemma src_callstmt: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall le m,
  ends (srcK p) (Int.repr 0) 5 (State caller_main call16 (Kseq ret0 Kstop) empty_env le m).
Proof. intros p L le m. src_step (src_go_callstmt p le m). apply (src_call p L). Qed.

Lemma src_body: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall le m,
  ends (srcK p) (Int.repr 0) 6 (State caller_main (Ssequence call16 ret0) Kstop empty_env le m).
Proof. intros p L le m. src_step (src_go_body p le m). apply (src_callstmt p L). Qed.

Lemma src_entry: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall m,
  ends (srcK p) (Int.repr 0) 7 (Callstate (Internal caller_main) nil Kstop m).
Proof. intros p L m. src_step (src_go_entry p m). apply (src_body p L). Qed.

Lemma src_init: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall s,
  Smallstep.initial_state (srcK p) s ->
  ends (srcK p) (Int.repr 0) 7 s /\ forall r', ~ Smallstep.final_state (srcK p) s r'.
Proof.
  intros p L s I. sem_red I. inversion I; clear I; subst. repeat sgo.
  split; [apply (src_entry p L) | intros r' F; sem_red F; inversion F].
Qed.

Theorem caller_layout: layout_lsim alloc_caller.
Proof.
  intros p L.
  destruct (Genv.init_mem_exists (unlinked p)) as [m0 IM].
  { intros id v IN. exfalso.
    change (AST.prog_defs (program_of_program (unlinked p))) with (prog_defs (unlinked p)) in IN.
    rewrite (unl_defs p L) in IN.
    exact (no_gvar_in (map (Bridge.CallsAdmitted.ext_def model_ext) caller_ast_defs)
      ltac:(vm_compute; reflexivity) id v IN). }
  destruct (unl_found p L Bridge.AllocModelC._main (Internal caller_main) ltac:(vm_compute; reflexivity))
    as (bm & FSm & FFm).
  destruct (unl_found p L Bridge.AllocModelC._lean_alloc_small_object_core core_fd ltac:(vm_compute; reflexivity))
    as (bc & FSc & FFc).
  destruct (core_mem m0) as (m1 & b & m2 & m3 & m4 & A & S1 & S2 & S3).
  assert (C16: forall m, sem_cast (Vint (Int.repr 16)) tuint tuint m = Some (Vint (Int.repr 16))) by reflexivity.
  assert (C0: forall m, sem_cast (Vint (Int.repr 0)) tint tint m = Some (Vint (Int.repr 0))) by reflexivity.
  apply (lsim_of_ends (srcK p) (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p)) (Int.repr 0) 7
    (Callstate (Internal caller_main) nil Kstop m0)
    (Returnstate (Vint (Int.repr 0)) Kstop m4)).
  - exact (src_init p L).
  - cbn [Smallstep.initial_state Bridge.SemK.sem_K].
    econstructor; [exact IM | | exact FFm | reflexivity].
    rewrite (unl_main _ _ L). exact FSm.
  - cbn [Smallstep.step Smallstep.globalenv Bridge.SemK.sem_K].
    eapply star_E0.
    { eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
      unfold Bridge.Internalize.stepf. eapply step_internal_function.
      econstructor; [constructor | constructor | intros x y X; destruct X | constructor | reflexivity]. }
    eapply star_E0.
    { eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
      unfold Bridge.Internalize.stepf. eapply step_seq. }
    eapply star_E0.
    { eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
      unfold Bridge.Internalize.stepf. eapply step_call.
      - reflexivity.
      - eapply eval_Elvalue; [apply eval_Evar_global; [reflexivity | exact FSc] | apply deref_loc_reference; reflexivity].
      - eapply eval_Econs; [constructor | exact (C16 _) | constructor].
      - rewrite Genv.find_funct_find_funct_ptr. exact FFc.
      - reflexivity. }
    eapply star_E0.
    { eapply Bridge.SemK.stepK_contract with (t := E0) (v := Vptr b Ptrofs.zero) (m' := m4).
      - unfold model_kt. exact (kt_core (Clight.globalenv p)).
      - intros k KC. unfold Bridge.AllocModel.model_sem_at. rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit.
        exact (Bridge.AllocModel.core_run (Clight.globalenv p) k (Int.repr 16) m0 m1 b m2 m3 m4
          (malloc_at_link alloc_caller p L) KC A S1 S2 S3). }
    eapply star_E0.
    { eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
      unfold Bridge.Internalize.stepf. eapply step_returnstate. }
    eapply star_E0.
    { eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
      unfold Bridge.Internalize.stepf. eapply step_skip_seq. }
    eapply star_E0.
    { eapply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
      unfold Bridge.Internalize.stepf. eapply step_return_1; [constructor | exact (C0 _) | reflexivity]. }
    apply star_refl.
  - exact (final_state_intro _ _).
Qed.

Theorem caller_runs_as_link: exists p, link Bridge.AllocModelC.prog alloc_caller = Some p /\
  Bridge.BackendCertificateSemantics.lean_forward_simulation
    (Bridge.SemK.sem_K (model_kt p) function_entry2 alloc_caller) (Clight.semantics2 p).
Proof.
  destruct caller_link_exists as [p L]. exists p. split; [exact L|].
  apply (link_lsim_of_layout alloc_caller p caller_layout L).
  unfold model_kt. rewrite (caller_defs_eq p L). exact (caller_kt_none (Clight.globalenv p)).
Qed.

(** ** The explicit weakening of K52

  [layout_lsim_of_fsim]: at every program [tp], CompCert's [forward_simulation] form of K52 at
  every link gives [layout_lsim tp]
  ([BackendCertificateSemantics.lean_forward_simulation_of_compcert], which forgets
  [fsim_public_preserved]).  [layout_weakening_strict]: the converse fails; [layout_lsim]
  holds at [alloc_caller] ([caller_layout]) and the [forward_simulation] form is false there
  ([layout_no_fsim]: [_malloc] is public in the link, not in [alloc_caller]).  So [layout_lsim]
  is strictly weaker than the [forward_simulation] form: it drops the preservation of public symbols. *)
Theorem layout_lsim_of_fsim: forall tp,
  (forall p, link Bridge.AllocModelC.prog tp = Some p ->
    forward_simulation (Bridge.SemK.sem_K (model_kt p) function_entry2 tp)
      (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p))) -> layout_lsim tp.
Proof.
  intros tp F p L. exact (Bridge.BackendCertificateSemantics.lean_forward_simulation_of_compcert _ _ (F p L)).
Qed.

Theorem layout_weakening_strict: layout_lsim alloc_caller /\
  ~ (forall p, link Bridge.AllocModelC.prog alloc_caller = Some p ->
       forward_simulation (Bridge.SemK.sem_K (model_kt p) function_entry2 alloc_caller)
         (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p))).
Proof.
  split; [exact caller_layout|]. intros F. destruct caller_link_exists as [p L].
  exact (layout_no_fsim _ _ _ _ _ _ L ltac:(vm_compute; reflexivity) (F p L)).
Qed.

(** The [forward_simulation] form at [export_named] is false at
    every link: [layout_no_fsim] ([export_named] does not define [malloc]). *)
Corollary export_fsim_false: ~ (forall p, link Bridge.AllocModelC.prog export_named = Some p ->
  forward_simulation (Bridge.SemK.sem_K (model_kt p) function_entry2 export_named)
    (Bridge.SemK.sem_K (model_kt p) function_entry2 (unlinked p))).
Proof.
  intros F. destruct alloc_link_exists as [p L].
  exact (layout_no_fsim _ _ _ _ _ _ L ltac:(vm_compute; reflexivity) (F p L)).
Qed.

(** ** K52 as stated holds vacuously: [export_named] is stuck at [function_entry2]

  [export_named] is ccomp's export before SimplLocals ([ccomp -dclight]): its functions keep
  their parameters as memory locals and read them by [Evar], the [function_entry1] form (the
  route runs the export at [function_entry1]: SemKExport.v, FrontendTable.wrapof_rn; and
  SimplLocals' output at [function_entry2]: SemKWrapOf.v).  K52 ([export_layout_sim] =
  [layout_lsim export_named]) runs it at [function_entry2], where a parameter is a temporary
  and not a local variable: [wrapOf]'s first statement reads its parameter [x_4] by [Evar],
  which names neither a local variable of [wrapOf] nor a global symbol, so no step exists there.
  - [dead L n s]: [s] is not final and every step from [s] is silent and goes to a [dead]
    state of smaller measure, so every run from [s] makes at most [n] silent steps and then
    has no step and no final state (every semantics [L]); [dead_inv], [dead_nf] unfold it.
  - [lsim_of_dead]: a semantics whose initial states are [dead] is simulated by every
    semantics with an initial state (a [lean_forward_simulation]; the target stays at that
    state; every [L1], [L2]).
  - [export_dead]: every initial state of [export_named] at [function_entry2], at every
    contract table, is [dead] at measure 20 (computed: the entry of [main], four [Ssequence]
    steps, the call of [wrapOf], its entry, its label and two [Ssequence] steps; then the call
    of [wrap] cannot evaluate its argument [Evar x_4]).
  - [export_unl_init]: at every link [p] of the model with [export_named], [unlinked p] has an
    initial state (computed: [ClightEq.init_mem_of_globals_init_b] and [main] at its symbol;
    every table and entry).
  - [export_layout_vacuous]: [export_layout_sim], proved; it says nothing about the export's
    runs.  So [export_runs_as_link_of_layout] (the theorem that consumes K52) holds
    without a premise and says as little.  One program ([export_named]) at every link.
  - K52's intended content at [function_entry2]: [export_simpl_layout_sim] (below, OPEN). *)
Inductive dead (L: Smallstep.semantics) : nat -> Smallstep.state L -> Prop :=
  | dead_intro: forall n s, (forall r, ~ Smallstep.final_state L s r) ->
      (forall t s', Smallstep.step L (Smallstep.globalenv L) s t s' ->
        t = E0 /\ exists n', (n' < n)%nat /\ dead L n' s') -> dead L n s.

Lemma dead_inv: forall L n s t s', dead L n s -> Smallstep.step L (Smallstep.globalenv L) s t s' ->
  t = E0 /\ exists n', (n' < n)%nat /\ dead L n' s'.
Proof. intros L n s t s' D. destruct D as [n0 s0 NF ST]. intros HS. exact (ST t s' HS). Qed.

Lemma dead_nf: forall L n s r, dead L n s -> ~ Smallstep.final_state L s r.
Proof. intros L n s r D. destruct D as [n0 s0 NF ST]. exact (NF r). Qed.

Theorem lsim_of_dead: forall (L1 L2: Smallstep.semantics) t0,
  (forall s, Smallstep.initial_state L1 s -> exists n, dead L1 n s) ->
  Smallstep.initial_state L2 t0 -> Bridge.BackendCertificateSemantics.lean_forward_simulation L1 L2.
Proof.
  intros L1 L2 t0 INIT I0.
  apply (@Bridge.BackendCertificateSemantics.Lean_forward_simulation L1 L2 nat lt
    (fun n s t => dead L1 n s /\ t = t0)).
  - exact Wf_nat.lt_wf.
  - intros s I. destruct (INIT s I) as [n D]. exists n, t0. split; [exact I0 | split; [exact D | reflexivity]].
  - intros n s t r [D _] F. destruct (dead_nf _ _ _ r D F).
  - intros n s s' t tr HS [D T]. subst t. destruct (dead_inv _ _ _ _ _ D HS) as (ET & n' & LT & D'). subst tr.
    exists n', t0, O. split; [apply starN_refl | split; [right; exact LT | split; [exact D' | reflexivity]]].
Qed.

Ltac dgo := match goal with
  | g := Genv.globalenv _ |- _ => unfold g in *; clear g
  | H: Bridge.Internalize.stepf _ _ _ _ _ |- _ => unfold Bridge.Internalize.stepf in H; inversion H; clear H; subst
  | H: Genv.find_funct_ptr _ ?b = Some _ |- _ =>
      tryif is_var b then fail else (vm_compute in H; inversion H; clear H; subst)
  | _ => Bridge.AllocModel.go1
  end.

Ltac dnext := split; [reflexivity|];
  match goal with |- exists n', (n' < S ?m)%nat /\ _ => exists m; split; [apply Nat.lt_succ_diag_r|] end.

Ltac drun := apply dead_intro;
  [ intros ? Fd; sem_red Fd; inversion Fd
  | intros ? ? Hd; sem_red Hd; inversion Hd; clear Hd; subst; repeat dgo; dnext;
    try (progress cbn [fn_body]); drun ].

Lemma export_dead: forall KT s, Smallstep.initial_state (Bridge.SemK.sem_K KT function_entry2 export_named) s ->
  dead (Bridge.SemK.sem_K KT function_entry2 export_named) 20 s.
Proof. intros KT s I. sem_red I. inversion I; clear I; subst. repeat dgo. drun. Qed.

Lemma export_unl_init: forall KT fe p, link Bridge.AllocModelC.prog export_named = Some p ->
  exists s, Smallstep.initial_state (Bridge.SemK.sem_K KT fe (unlinked p)) s.
Proof.
  intros KT fe p L.
  pose proof (unl_defs_of export_named p _ L (link_defs_eq p L)) as E.
  destruct (Bridge.ClightEq.init_mem_of_globals_init_b (program_of_program (unlinked p))) as [m0 IM].
  { change (AST.prog_defs (program_of_program (unlinked p))) with (prog_defs (unlinked p)).
    rewrite E. vm_compute. reflexivity. }
  assert (T: match (PTree_Properties.of_list (map (Bridge.CallsAdmitted.ext_def model_ext) link_ast_defs))
                   ! Bridge.AllocModelC._main with
             | Some (Gfun f) => type_of_fundef f = Tfunction nil type_int32s cc_default
             | _ => False end) by (vm_compute; reflexivity).
  revert T.
  destruct ((PTree_Properties.of_list (map (Bridge.CallsAdmitted.ext_def model_ext) link_ast_defs))
              ! Bridge.AllocModelC._main) as [[fd|v]|] eqn:D; intros T; [| destruct T | destruct T].
  destruct (unl_found_at p _ E _ _ D) as (b & FS & FF).
  eexists. cbn [Smallstep.initial_state Bridge.SemK.sem_K].
  econstructor; [exact IM | | exact FF | exact T].
  rewrite (unl_main _ _ L). exact FS.
Qed.

Theorem export_layout_vacuous: export_layout_sim.
Proof.
  unfold export_layout_sim, layout_lsim. intros p L.
  destruct (export_unl_init (model_kt p) function_entry2 p L) as [t0 I0].
  apply (lsim_of_dead _ _ t0); [intros s I; exists 20%nat; exact (export_dead (model_kt p) s I) | exact I0].
Qed.

(** K52's intended content at [function_entry2].  [export_simpl]:
    SimplLocals' output of [export_named] ([export_simpl_ok], computed), whose functions take
    their parameters as temporaries (the [function_entry2] form).  [export_simpl_layout_sim] :=
    [layout_lsim export_simpl]: OPEN (stated, not proved, no axiom); its family [layout_lsim]
    has the instance [caller_layout].  [simpl_link_exists] (computed): the link of the model
    with [export_simpl] exists; [export_simpl_runs_as_link_of_layout] consumes
    [export_simpl_layout_sim] ([link_lsim_of_layout] at that link, [simpl_kt_none]).
    [export_simpl] is SimplLocals of [export_named] (clightgen's identifiers), not the route's
    [E2] (SimplLocals of the export at ccomp's identifiers, SemKWrapOf.v); that the two run
    alike is not stated here.  One program. *)
Definition export_simpl : Clight.program :=
  match SimplLocals.transf_program export_named with OK q => q | Error _ => export_named end.

Definition export_simpl_layout_sim : Prop := layout_lsim export_simpl.

Lemma export_simpl_ok: SimplLocals.transf_program export_named = OK export_simpl.
Proof.
  unfold export_simpl. destruct (SimplLocals.transf_program export_named) as [q|e] eqn:E; [reflexivity|].
  assert (OKB: match SimplLocals.transf_program export_named with OK _ => true | Error _ => false end = true)
    by (vm_compute; reflexivity).
  rewrite E in OKB. discriminate OKB.
Qed.

Lemma simpl_link_exists: exists p, link Bridge.AllocModelC.prog export_simpl = Some p.
Proof. apply link_exists_of; vm_compute; reflexivity. Qed.

Lemma simpl_kt_none: forall ge, Bridge.SemK.kt_none (Bridge.SemK.kt_of (model_table ge))
  match link (program_of_program Bridge.AllocModelC.prog) (program_of_program export_simpl) with
  | Some q => AST.prog_defs q | None => nil end = true.
Proof. intros ge. vm_compute. reflexivity. Qed.

Theorem export_simpl_runs_as_link_of_layout: export_simpl_layout_sim ->
  SimplLocals.transf_program export_named = OK export_simpl /\
  exists p, link Bridge.AllocModelC.prog export_simpl = Some p /\
  Bridge.BackendCertificateSemantics.lean_forward_simulation
    (Bridge.SemK.sem_K (model_kt p) function_entry2 export_simpl) (Clight.semantics2 p).
Proof.
  intros LS. split; [exact export_simpl_ok|].
  destruct simpl_link_exists as [p L]. exists p. split; [exact L|].
  apply (link_lsim_of_layout export_simpl p LS L).
  unfold model_kt. rewrite (link_defs_of export_simpl p L). exact (simpl_kt_none (Clight.globalenv p)).
Qed.

(** ** An initialized, nonstuck, terminating run of [export_simpl]

  [export_layout_vacuous] shows K52 as stated vacuous because [export_named] is stuck at
  [function_entry2]; [export_simpl_layout_sim] (K52's intended content) is not vacuous
  that way: [export_simpl] runs.  The run is computed by an executable step [stepK_exec], each
  step of which is a step of [SemK.stepK] at [function_entry2] ([stepK_exec_sound]): a call of
  an internal function by [entry2_exec] ([entry2_exec_sound]: [function_entry2_intro], whose
  allocation is ClightExec's [alloc_variables_exec]); a call of an external by an oracle [oc]
  whose every answer meets the table's contract ([oc_sound]; [stepK_contract]); every other
  state by ClightExec's [step1_exec] with an oracle [ob] for [Sbuiltin] ([OracleSound];
  [step_entry_other]: a step that is not an internal call does not read the entry).
  [runK_plus] takes one step and then at most [fuel] more, and stops where [stepK_exec] has no
  answer ([runK_plus_sound]: a [plus] of [stepK]).  The oracles: [debug_oracle] answers
  SimplLocals' [EF_debug] builtins as [extcall_debug_sem] does ([debug_oracle_sound]);
  [core_oracle] answers [lean_alloc_small_object_core] by the model's own run of its body
  ([core_exec]: [EF_malloc]'s block and the core's three stores; [core_exec_K]: the result is
  [model_K]'s contract by [AllocModel.core_run], at every [ge] with [malloc_at ge] and every
  caller continuation; [core_oracle_K]).  [run_of_ok]: at every program [q] on which the
  computed check [run_ok] holds and every [ge] with [malloc_at ge], Clight's [initial_state] of
  [q] ([init_mem_exec_eq], [initial_state_exec_sound]), a [plus] with trace [E0] of
  [SemK.sem_K (SemK.kt_of (model_table ge)) function_entry2 q] from it, and Clight's
  [final_state] at return value 7 at its end ([final_result_sound]).  The run is a [plus], so
  its first state steps, and every state on it but the last steps by the run itself, so no state
  on it is stuck; the last is final.
  - [export_simpl_run]: at every link [p] of the model with [export_simpl], that run of
    [export_simpl] in [SemK.sem_K (model_kt p) function_entry2 export_simpl], the source
    semantics of [export_simpl_layout_sim] and [export_simpl_runs_as_link_of_layout]
    ([export_simpl_run_ok]: [run_ok export_simpl], computed at both values of CompCert's
    Parameter [Compopts.debug]: [export_simpl_ok]'s output, then each value).
  - The route's [E2] (SemKWrapOf.v: [SimplLocals.transf_program prog = OK E2] at ccomp's
    identifiers; [simpl_E2_exists], computed): [simpl_E2_run], the same run of [E2] itself, in
    the same semantics with [model_kt p], at both values of [Compopts.debug]; [simpl_E2_rn], at
    [Compopts.debug tt = false] (PREMISES K44's value, no Rocq term proves it): [E2] at the
    model's tag of [lean_object] ([retag_prog export_tag], [Tags.check_tags] at
    [export_tag_pairs]) renamed by the bijection of the identifier map [export_fwd_pairs]
    ([NamesWrapOfWrap.names]) is [export_simpl] ([Globals.check_rn], so [Globals.match_rn]:
    the definitions, the public names, [main] and the composite table): SimplLocals commutes
    with the two renamings at the export.
  What the run excludes.  It is one run, an existential: not every run of [export_simpl]
  ([model_K] admits other outcomes, and nothing here is determinacy), and only the path that
  [main] takes ([wrapOf 7]: [lean_alloc_ctor] at size 16, the core's branch; no overflow, no
  [mi_malloc], no [lean_inc_heartbeat], no panic).  It is not K52 and not
  [export_simpl_layout_sim] (no simulation of the link is proved here; K52 stays OPEN), and
  [export_layout_vacuous] is not K52 either.  Of [E2] it covers [E2]'s own run with its five
  helpers' bodies and the core's contract, and at [Compopts.debug tt = false] the syntactic
  correspondence with [export_simpl]; it does not cover: the correspondence at
  [Compopts.debug tt = true] ([Globals.rs] keeps the identifier inside an [EF_debug] builtin,
  so [check_rn] does not hold there), the route's semantics of [E2] (wrapof_h's five helper
  contracts, [CallsAdmitted.ext_prog]), and a simulation between the runs of [E2] and of
  [export_simpl] at [function_entry2] ([Globals.check_rn_sim] is at [Clight.semantics1]).
  [init_mem_exec_eq] uses CompCert's [Axioms.proof_irr] (trusted, compiler-statement.txt). *)
Definition entry2_exec (ge: genv) (f: function) (vargs: list val) (m: mem) : option (env * temp_env * mem) :=
  if list_norepet_dec ident_eq (var_names (fn_vars f)) then
  if list_norepet_dec ident_eq (var_names (fn_params f)) then
  if list_disjoint_dec ident_eq (var_names (fn_params f)) (var_names (fn_temps f)) then
    let (e, m1) := Bridge.ClightExec.alloc_variables_exec ge empty_env m (fn_vars f) in
    match bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f)) with
    | Some le => Some (e, le, m1)
    | None => None
    end
  else None else None else None.

Lemma entry2_exec_sound: forall (ge: genv) f vargs m e le m1,
  entry2_exec ge f vargs m = Some (e, le, m1) -> function_entry2 ge f vargs m e le m1.
Proof.
  intros ge f vargs m e le m1 H. unfold entry2_exec in H.
  destruct (list_norepet_dec ident_eq (var_names (fn_vars f))) as [N1|N1]; cbv beta iota in H; [|discriminate H].
  destruct (list_norepet_dec ident_eq (var_names (fn_params f))) as [N2|N2]; cbv beta iota in H; [|discriminate H].
  destruct (list_disjoint_dec ident_eq (var_names (fn_params f)) (var_names (fn_temps f))) as [D|D];
    cbv beta iota in H; [|discriminate H].
  destruct (Bridge.ClightExec.alloc_variables_exec ge empty_env m (fn_vars f)) as [e1 m2] eqn:A.
  cbv beta iota in H.
  destruct (bind_parameter_temps (fn_params f) vargs (create_undef_temps (fn_temps f))) as [le1|] eqn:B;
    cbv beta iota in H; [|discriminate H].
  injection H as E1 E2 E3. subst e le m1.
  econstructor; [exact N1 | exact N2 | exact D | | exact B].
  eapply Bridge.ClightExec.alloc_variables_exec_sound. exact A.
Qed.

(** A step that is not the call of an internal function does not read the entry. *)
Lemma step_entry_other: forall (ge: genv) fe1 fe2 s t s',
  (forall f vargs k m, s <> Callstate (Internal f) vargs k m) ->
  Clight.step ge fe1 s t s' -> Clight.step ge fe2 s t s'.
Proof.
  intros ge fe1 fe2 s t s' N H. revert N.
  destruct H; intros N; first [exfalso; eapply N; reflexivity | econstructor; eauto].
Qed.

Definition stepK_exec (ge: genv) (ob oc: Bridge.ClightExec.oracle) (s: state) : option (trace * state) :=
  match s with
  | Callstate (Internal f) vargs k m =>
      match entry2_exec ge f vargs m with
      | Some (e, le, m1) => Some (E0, State f (fn_body f) k e le m1)
      | None => None
      end
  | Callstate (External ef targs tres cc) vargs k m =>
      match oc ef vargs m with
      | Some (t, v, m') => Some (t, Returnstate v k m')
      | None => None
      end
  | _ => Bridge.ClightExec.step1_exec ge ob s
  end.

(** Every answer of [oc] meets the contract that [KT] gives its external. *)
Definition oc_sound (KT: Bridge.SemK.ktable) (oc: Bridge.ClightExec.oracle) : Prop :=
  forall ef vargs m t v m', oc ef vargs m = Some (t, v, m') ->
  exists K, KT ef = Some K /\ K vargs m t v m'.

Lemma stepK_exec_sound: forall (KT: Bridge.SemK.ktable) (ge: genv) (ob oc: Bridge.ClightExec.oracle),
  Bridge.ClightExec.OracleSound ge ob -> oc_sound KT oc ->
  forall s t s', stepK_exec ge ob oc s = Some (t, s') -> Bridge.SemK.stepK KT function_entry2 ge s t s'.
Proof.
  intros KT ge ob oc OB OC s t s' H.
  destruct s as [f st k e le m | [f|ef targs tres cc] vargs k m | v k m]; cbn [stepK_exec] in H.
  - apply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
    unfold Bridge.Internalize.stepf.
    apply (step_entry_other ge (function_entry1 ge)); [intros ? ? ? ? E; discriminate E|].
    exact (Bridge.ClightExec.step1_exec_sound ge ob OB _ _ _ H).
  - destruct (entry2_exec ge f vargs m) as [[[e le] m1]|] eqn:E; cbv beta iota in H; [|discriminate H].
    injection H as E1 E2. subst t s'.
    apply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E'; discriminate E'|].
    unfold Bridge.Internalize.stepf. apply step_internal_function.
    exact (entry2_exec_sound ge f vargs m e le m1 E).
  - destruct (oc ef vargs m) as [[[t1 v] m']|] eqn:E; cbv beta iota in H; [|discriminate H].
    injection H as E1 E2. subst t s'.
    destruct (OC ef vargs m t1 v m' E) as (K & KE & KH).
    eapply Bridge.SemK.stepK_contract; [exact KE | exact KH].
  - apply Bridge.SemK.stepK_clight; [intros ? ? ? ? ? ? ? E; discriminate E|].
    unfold Bridge.Internalize.stepf.
    apply (step_entry_other ge (function_entry1 ge)); [intros ? ? ? ? E; discriminate E|].
    exact (Bridge.ClightExec.step1_exec_sound ge ob OB _ _ _ H).
Qed.

(** At most [fuel] steps of [stepK_exec], stopping where it has no answer. *)
Fixpoint runK (ge: genv) (ob oc: Bridge.ClightExec.oracle) (fuel: nat) (s: state) : trace * state :=
  match fuel with
  | O => (E0, s)
  | S n =>
      match stepK_exec ge ob oc s with
      | Some (t1, s1) => let (t2, s2) := runK ge ob oc n s1 in (t1 ** t2, s2)
      | None => (E0, s)
      end
  end.

Lemma runK_sound: forall (KT: Bridge.SemK.ktable) (ge: genv) (ob oc: Bridge.ClightExec.oracle),
  Bridge.ClightExec.OracleSound ge ob -> oc_sound KT oc ->
  forall fuel s t s', runK ge ob oc fuel s = (t, s') -> star (Bridge.SemK.stepK KT function_entry2) ge s t s'.
Proof.
  intros KT ge ob oc OB OC fuel. induction fuel as [|n IH]; intros s t s' H; cbn [runK] in H.
  - cbv beta iota in H. injection H as E1 E2. subst t s'. apply star_refl.
  - destruct (stepK_exec ge ob oc s) as [[t1 s1]|] eqn:E; cbv beta iota in H.
    + destruct (runK ge ob oc n s1) as [t2 s2] eqn:R. cbv beta iota in H.
      injection H as E1 E2. subst t s'.
      eapply star_step; [exact (stepK_exec_sound KT ge ob oc OB OC s t1 s1 E) | exact (IH s1 t2 s2 R) | reflexivity].
    + injection H as E1 E2. subst t s'. apply star_refl.
Qed.

(** One step of [stepK_exec], then [runK]: a [plus]. *)
Definition runK_plus (ge: genv) (ob oc: Bridge.ClightExec.oracle) (fuel: nat) (s: state) : option (trace * state) :=
  match stepK_exec ge ob oc s with
  | Some (t1, s1) => let (t2, s2) := runK ge ob oc fuel s1 in Some (t1 ** t2, s2)
  | None => None
  end.

Lemma runK_plus_sound: forall (KT: Bridge.SemK.ktable) (ge: genv) (ob oc: Bridge.ClightExec.oracle),
  Bridge.ClightExec.OracleSound ge ob -> oc_sound KT oc ->
  forall fuel s t s', runK_plus ge ob oc fuel s = Some (t, s') -> Smallstep.plus (Bridge.SemK.stepK KT function_entry2) ge s t s'.
Proof.
  intros KT ge ob oc OB OC fuel s t s' H. unfold runK_plus in H.
  destruct (stepK_exec ge ob oc s) as [[t1 s1]|] eqn:E; cbv beta iota in H; [|discriminate H].
  destruct (runK ge ob oc fuel s1) as [t2 s2] eqn:R. cbv beta iota in H.
  injection H as E1 E2. subst t s'.
  eapply Smallstep.plus_left; [exact (stepK_exec_sound KT ge ob oc OB OC s t1 s1 E) | exact (runK_sound KT ge ob oc OB OC fuel s1 t2 s2 R) | reflexivity].
Qed.

(** SimplLocals' [EF_debug] builtins, answered as [extcall_debug_sem] does. *)
Definition debug_oracle : Bridge.ClightExec.oracle := fun ef vargs m =>
  match ef with EF_debug _ _ _ => Some (E0, Vundef, m) | _ => None end.

Lemma debug_oracle_sound: forall (ge: Senv.t), Bridge.ClightExec.OracleSound ge debug_oracle.
Proof.
  intros ge ef vargs m t v m' H. unfold debug_oracle in H.
  destruct ef; cbv beta iota in H; try discriminate H.
  injection H as E1 E2 E3. subst t v m'. cbn [external_call]. apply extcall_debug_sem_intro.
Qed.

(** The model's core at size [n]: [EF_malloc]'s block, the size word, then the core's two stores. *)
Definition core_exec (n: int) (m: mem) : option (trace * val * mem) :=
  let (m1, b) := Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_intu n)) in
  match Bridge.ClightExec.store_x Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu n)) with
  | Some m2 =>
      match Bridge.ClightExec.store_x Mint64 m2 b 0 (Vlong Int64.zero) with
      | Some m3 =>
          match Bridge.ClightExec.store_x Mint16unsigned m3 b 4 (Vint n) with
          | Some m4 => Some (E0, Vptr b Ptrofs.zero, m4)
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Definition core_oracle : Bridge.ClightExec.oracle := fun ef vargs m =>
  match ef, vargs with
  | EF_external name _, Vint n :: nil =>
      if String.string_dec name "lean_alloc_small_object_core"%string then core_exec n m else None
  | _, _ => None
  end.

Lemma kt_core_sg: forall (ge: genv) sg,
  Bridge.SemK.kt_of (model_table ge) (EF_external "lean_alloc_small_object_core"%string sg) =
  Some (model_K ge "lean_alloc_small_object_core"%string Bridge.LeanRuntimeHelpers.sig_alloc_small_object_core).
Proof. intros ge sg. first [reflexivity | (vm_compute; reflexivity)]. Qed.

Lemma core_exec_K: forall (ge: genv) n m t v m', Bridge.AllocModel.malloc_at ge -> core_exec n m = Some (t, v, m') ->
  model_K ge "lean_alloc_small_object_core"%string Bridge.LeanRuntimeHelpers.sig_alloc_small_object_core
    (Vint n :: nil) m t v m'.
Proof.
  intros ge n m t v m' MA H. unfold core_exec in H.
  destruct (Mem.alloc m (- size_chunk Mptr) (Ptrofs.unsigned (Ptrofs.of_intu n))) as [m1 b] eqn:A.
  cbv beta iota in H.
  destruct (Bridge.ClightExec.store_x Mptr m1 b (- size_chunk Mptr) (Vptrofs (Ptrofs.of_intu n))) as [m2|] eqn:S1;
    cbv beta iota in H; [|discriminate H].
  destruct (Bridge.ClightExec.store_x Mint64 m2 b 0 (Vlong Int64.zero)) as [m3|] eqn:S2;
    cbv beta iota in H; [|discriminate H].
  destruct (Bridge.ClightExec.store_x Mint16unsigned m3 b 4 (Vint n)) as [m4|] eqn:S3;
    cbv beta iota in H; [|discriminate H].
  injection H as E1 E2 E3. subst t v m'.
  rewrite Bridge.ClightExec.store_x_eq in S1, S2, S3.
  unfold model_K. intros k KC. unfold Bridge.AllocModel.model_sem_at.
  rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit.
  exact (Bridge.AllocModel.core_run ge k n m m1 b m2 m3 m4 MA KC A S1 S2 S3).
Qed.

Lemma core_oracle_K: forall (ge: genv), Bridge.AllocModel.malloc_at ge ->
  oc_sound (Bridge.SemK.kt_of (model_table ge)) core_oracle.
Proof.
  intros ge MA ef vargs m t v m' H. unfold core_oracle in H.
  destruct ef as [name sg | | | | | | | | | | | ]; cbv beta iota in H; try discriminate H.
  destruct vargs as [|v0 vargs]; cbv beta iota in H; [discriminate H|].
  destruct v0 as [| n | | | | ]; cbv beta iota in H; try discriminate H.
  destruct vargs; cbv beta iota in H; [|discriminate H].
  destruct (String.string_dec name "lean_alloc_small_object_core"%string) as [E|E]; cbv beta iota in H;
    [|discriminate H].
  subst name. eexists. split; [exact (kt_core_sg ge sg) | exact (core_exec_K ge n m t v m' MA H)].
Qed.

(** Clight's initial state of [q], then [runK_plus] from it. *)
Definition simpl_run (q: Clight.program) (fuel: nat) : option (state * trace * state) :=
  match Bridge.ClightExec.init_mem_exec q with
  | Some m0 =>
      match Bridge.ClightExec.initial_state_exec q m0 with
      | Some s0 =>
          match runK_plus (Clight.globalenv q) debug_oracle core_oracle fuel s0 with
          | Some (t, s1) => Some (s0, t, s1)
          | None => None
          end
      | None => None
      end
  | None => None
  end.

(** The computed check: the run ends with trace [E0] at a final state of return value 7. *)
Definition run_ok (q: Clight.program) : bool :=
  match simpl_run q 3000 with
  | Some (_, nil, s1) =>
      match Bridge.ClightExec.final_result s1 with Some r => Int.eq r (Int.repr 7) | None => false end
  | _ => false
  end.

Lemma run_of_ok: forall q, run_ok q = true -> forall (ge: genv), Bridge.AllocModel.malloc_at ge ->
  exists s0 s1,
    Smallstep.initial_state (Bridge.SemK.sem_K (Bridge.SemK.kt_of (model_table ge)) function_entry2 q) s0 /\
    Smallstep.plus (Smallstep.step (Bridge.SemK.sem_K (Bridge.SemK.kt_of (model_table ge)) function_entry2 q))
      (Smallstep.globalenv (Bridge.SemK.sem_K (Bridge.SemK.kt_of (model_table ge)) function_entry2 q)) s0 E0 s1 /\
    Smallstep.final_state (Bridge.SemK.sem_K (Bridge.SemK.kt_of (model_table ge)) function_entry2 q) s1 (Int.repr 7).
Proof.
  intros q C ge MA. unfold run_ok in C.
  destruct (simpl_run q 3000) as [[[s0 t] s1]|] eqn:R; cbv beta iota in C; [|discriminate C].
  destruct t as [|ev t]; cbv beta iota in C; [|discriminate C].
  destruct (Bridge.ClightExec.final_result s1) as [r|] eqn:F; cbv beta iota in C; [|discriminate C].
  apply Int.same_if_eq in C. subst r.
  unfold simpl_run in R.
  destruct (Bridge.ClightExec.init_mem_exec q) as [m0|] eqn:M; cbv beta iota in R; [|discriminate R].
  destruct (Bridge.ClightExec.initial_state_exec q m0) as [s0'|] eqn:S0; cbv beta iota in R; [|discriminate R].
  destruct (runK_plus (Clight.globalenv q) debug_oracle core_oracle 3000 s0') as [[t' s1']|] eqn:RK;
    cbv beta iota in R; [|discriminate R].
  injection R as E1 E2 E3. subst s0 t' s1.
  exists s0', s1'. split; [|split].
  - assert (M0: Genv.init_mem q = Some m0) by (rewrite <- Bridge.ClightExec.init_mem_exec_eq; exact M).
    exact (Bridge.ClightExec.initial_state_exec_sound q m0 s0' M0 S0).
  - exact (runK_plus_sound (Bridge.SemK.kt_of (model_table ge)) (Clight.globalenv q) debug_oracle core_oracle
      (debug_oracle_sound _) (core_oracle_K ge MA) 3000 s0' E0 s1' RK).
  - exact (Bridge.ClightExec.final_result_sound s1' _ F).
Qed.

Lemma export_simpl_run_ok: run_ok export_simpl = true.
Proof.
  pose proof export_simpl_ok as T. revert T. generalize export_simpl as Q. intros Q T.
  vm_compute in T. injection T as E. subst Q.
  destruct (Compopts.debug tt); vm_compute; reflexivity.
Qed.

(** [EXPORT_SIMPL RUNS]: at every link [p] of the model with [export_simpl], an initial state
    of [export_simpl], a [plus] with trace [E0] from it in the source semantics of
    [export_simpl_layout_sim] ([model_kt p], [function_entry2]), and a final state of return
    value 7 at its end. *)
Theorem export_simpl_run: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  exists s0 s1,
    Smallstep.initial_state (Bridge.SemK.sem_K (model_kt p) function_entry2 export_simpl) s0 /\
    Smallstep.plus (Smallstep.step (Bridge.SemK.sem_K (model_kt p) function_entry2 export_simpl))
      (Smallstep.globalenv (Bridge.SemK.sem_K (model_kt p) function_entry2 export_simpl)) s0 E0 s1 /\
    Smallstep.final_state (Bridge.SemK.sem_K (model_kt p) function_entry2 export_simpl) s1 (Int.repr 7).
Proof.
  intros p L. unfold model_kt.
  exact (run_of_ok export_simpl export_simpl_run_ok (Clight.globalenv p) (malloc_at_link export_simpl p L)).
Qed.

Lemma simpl_E2_exists: exists E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2.
Proof.
  destruct (SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog) as [q|e] eqn:E; [exists q; reflexivity|].
  assert (OKB: match SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog with
               | OK _ => true | Error _ => false end = true) by (vm_compute; reflexivity).
  rewrite E in OKB. discriminate OKB.
Qed.

(** [E2] RUNS: the route's [E2] (SemKWrapOf.v) has the same run, in the same semantics. *)
Theorem simpl_E2_run: forall E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2 ->
  forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  exists s0 s1,
    Smallstep.initial_state (Bridge.SemK.sem_K (model_kt p) function_entry2 E2) s0 /\
    Smallstep.plus (Smallstep.step (Bridge.SemK.sem_K (model_kt p) function_entry2 E2))
      (Smallstep.globalenv (Bridge.SemK.sem_K (model_kt p) function_entry2 E2)) s0 E0 s1 /\
    Smallstep.final_state (Bridge.SemK.sem_K (model_kt p) function_entry2 E2) s1 (Int.repr 7).
Proof.
  intros E2 T p L.
  assert (C: run_ok E2 = true).
  { vm_compute in T. injection T as E. subst E2. destruct (Compopts.debug tt); vm_compute; reflexivity. }
  unfold model_kt. exact (run_of_ok E2 C (Clight.globalenv p) (malloc_at_link export_simpl p L)).
Qed.

(** [E2] RENAMED IS [EXPORT_SIMPL] at [Compopts.debug tt = false] (PREMISES K44's value): the
    model's tag of [lean_object], then the identifier map [export_fwd_pairs]. *)
Theorem simpl_E2_rn: forall E2, SimplLocals.transf_program HelperExports.ExportWrapOfWrap.prog = OK E2 ->
  Compopts.debug tt = false ->
  Frontend.Tags.check_tags export_tag_pairs E2 (retag_prog export_tag E2) = true /\
  Frontend.Globals.check_rn export_fwd_pairs (retag_prog export_tag E2) export_simpl = true /\
  Frontend.Globals.match_rn (Frontend.Temps.sw_app (Frontend.Temps.sw_build export_fwd_pairs nil))
    (retag_prog export_tag E2) export_simpl.
Proof.
  intros E2 T D. pose proof export_simpl_ok as T2. revert T2. generalize export_simpl as Q. intros Q T2.
  vm_compute in T. injection T as E. subst E2.
  vm_compute in T2. injection T2 as E. subst Q.
  try rewrite D.
  match goal with |- _ /\ ?C /\ _ => assert (CR: C) by (vm_compute; reflexivity) end.
  split; [vm_compute; reflexivity|]. split; [exact CR|].
  apply Frontend.Globals.check_rn_sound. exact CR.
Qed.

(** ** Runs that end without the progress premise

  A weaker [ends] (its [ends_step] has no progress premise, so a state that is not final and
  has no step ends vacuously), its lemmas and the run of [alloc_caller] over it ([src_ret] to
  [src_init]; [src_call] at every list of arguments), in dependency order.  [ends_old] (after the module): every [ends] state is a
  [WeakEnds.ends] state, so each lemma above implies its copy here. *)
Module WeakEnds.

Inductive ends (L: Smallstep.semantics) (r: int) : nat -> Smallstep.state L -> Prop :=
  | ends_final: forall n s, Smallstep.final_state L s r ->
      (forall r', Smallstep.final_state L s r' -> r' = r) ->
      (forall t s', ~ Smallstep.step L (Smallstep.globalenv L) s t s') -> ends L r n s
  | ends_step: forall n s, (forall r', ~ Smallstep.final_state L s r') ->
      (forall t s', Smallstep.step L (Smallstep.globalenv L) s t s' -> t = E0 /\ ends L r n s') ->
      ends L r (S n) s.

Lemma ends_inv: forall L r n s t s', ends L r n s -> Smallstep.step L (Smallstep.globalenv L) s t s' ->
  exists n', n = S n' /\ t = E0 /\ ends L r n' s'.
Proof.
  intros L r n s t s' E HS. destruct E as [n s F U N | n s N ST].
  - destruct (N t s' HS).
  - destruct (ST t s' HS) as [T E]. exists n. auto.
Qed.

Lemma ends_cases: forall L r n s, ends L r n s ->
  (Smallstep.final_state L s r /\ forall r', Smallstep.final_state L s r' -> r' = r) \/
  (forall r', ~ Smallstep.final_state L s r').
Proof. intros L r n s E. destruct E as [n s F U N | n s N ST]; [left; auto | right; exact N]. Qed.

Theorem lsim_of_ends: forall (L1 L2: Smallstep.semantics) r N t0 t1,
  (forall s, Smallstep.initial_state L1 s -> ends L1 r N s /\ forall r', ~ Smallstep.final_state L1 s r') ->
  Smallstep.initial_state L2 t0 ->
  star (Smallstep.step L2) (Smallstep.globalenv L2) t0 E0 t1 ->
  Smallstep.final_state L2 t1 r ->
  Bridge.BackendCertificateSemantics.lean_forward_simulation L1 L2.
Proof.
  intros L1 L2 r N t0 t1 INIT I0 R F1.
  destruct (star_starN R) as [c RN].
  apply (@Bridge.BackendCertificateSemantics.Lean_forward_simulation L1 L2 nat lt
    (fun n s t => ends L1 r n s /\ (t = t1 \/ (t = t0 /\ forall r', ~ Smallstep.final_state L1 s r')))).
  - exact Wf_nat.lt_wf.
  - intros s I. destruct (INIT s I) as [E NF]. exists N, t0.
    split; [exact I0 | split; [exact E | right; split; [reflexivity | exact NF]]].
  - intros n s t r' [E M] F. destruct M as [T | [T NF]]; subst t.
    + destruct (ends_cases _ _ _ _ E) as [[_ U] | NF]; [rewrite (U r' F); exact F1 | destruct (NF r' F)].
    + destruct (NF r' F).
  - intros n s s' t tr HS [E M].
    destruct (ends_inv _ _ _ _ _ _ E HS) as (n' & EN & ET & E'). subst n tr.
    destruct M as [T | [T NF]]; subst t.
    + exists n', t1, O. split; [apply starN_refl|].
      split; [right; apply Nat.lt_succ_diag_r | split; [exact E' | left; reflexivity]].
    + destruct (ends_cases _ _ _ _ E') as [[F' _] | NF'].
      * exists n', t1, c. split; [exact RN|].
        split; [right; apply Nat.lt_succ_diag_r | split; [exact E' | left; reflexivity]].
      * exists n', t0, O. split; [apply starN_refl|].
        split; [right; apply Nat.lt_succ_diag_r | split; [exact E' | right; split; [reflexivity | exact NF']]].
Qed.

Ltac src_step0 := apply ends_step;
  [intros ? F; sem_red F; inversion F
  | intros ? ? H; sem_red H; inversion H; clear H; subst; repeat sgo; try (split; [reflexivity|])].

Lemma src_ret: forall p m, ends (srcK p) (Int.repr 0) 0 (Returnstate (Vint (Int.repr 0)) Kstop m).
Proof.
  intros p m. apply ends_final.
  - exact (final_state_intro _ _).
  - intros r' F. sem_red F. inversion F; subst; reflexivity.
  - intros t s' H. sem_red H. inversion H; clear H; subst; repeat sgo.
Qed.

Lemma src_ret1: forall p le m, ends (srcK p) (Int.repr 0) 1 (State caller_main ret0 Kstop empty_env le m).
Proof. intros p le m. src_step0. apply src_ret. Qed.

Lemma src_skip: forall p le m,
  ends (srcK p) (Int.repr 0) 2 (State caller_main Sskip (Kseq ret0 Kstop) empty_env le m).
Proof. intros p le m. src_step0. apply src_ret1. Qed.

Lemma src_back: forall p v le m,
  ends (srcK p) (Int.repr 0) 3 (Returnstate v (Kcall None caller_main empty_env le (Kseq ret0 Kstop)) m).
Proof. intros p v le m. src_step0. apply src_skip. Qed.

Lemma src_call: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall targs tres cc vargs le m,
  ends (srcK p) (Int.repr 0) 4
    (Callstate (External (Bridge.SemK.helper_ef "lean_alloc_small_object_core"%string
       Bridge.AllocModelC.f_lean_alloc_small_object_core) targs tres cc) vargs
     (Kcall None caller_main empty_env le (Kseq ret0 Kstop)) m).
Proof.
  intros p L targs tres cc vargs le m. apply ends_step.
  - intros r' F. sem_red F. inversion F.
  - intros t s' H. sem_red H. inversion H; clear H; subst.
    + exfalso. match goal with KF: Bridge.SemK.kfree _ _ |- _ =>
        pose proof (KF _ _ _ _ _ _ _ eq_refl) as E end.
      pose proof (eq_trans (eq_sym E) (kt_core (Clight.globalenv p))) as E'. discriminate E'.
    + match goal with K1: model_kt p _ = Some _ |- _ =>
        pose proof (eq_trans (eq_sym K1) (kt_core (Clight.globalenv p))) as K3;
        injection K3 as K3; subst end.
      match goal with K2: model_K _ _ _ _ _ _ _ _ |- _ =>
        specialize (K2 Kstop I); unfold Bridge.AllocModel.model_sem_at in K2;
        rewrite Bridge.LeanRuntimeContracts.runtime_entry_hit in K2;
        pose proof (Bridge.AllocModel.core_back_at _ _ _ _ _ _ _ (malloc_at_link alloc_caller p L) K2) as B end.
      inversion B; subst. split; [reflexivity | apply src_back].
Qed.

Lemma src_callstmt: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall le m,
  ends (srcK p) (Int.repr 0) 5 (State caller_main call16 (Kseq ret0 Kstop) empty_env le m).
Proof. intros p L le m. src_step0. apply (src_call p L). Qed.

Lemma src_body: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall le m,
  ends (srcK p) (Int.repr 0) 6 (State caller_main (Ssequence call16 ret0) Kstop empty_env le m).
Proof. intros p L le m. src_step0. apply (src_callstmt p L). Qed.

Lemma src_entry: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall m,
  ends (srcK p) (Int.repr 0) 7 (Callstate (Internal caller_main) nil Kstop m).
Proof. intros p L m. src_step0. apply (src_body p L). Qed.

Lemma src_init: forall p, link Bridge.AllocModelC.prog alloc_caller = Some p -> forall s,
  Smallstep.initial_state (srcK p) s ->
  ends (srcK p) (Int.repr 0) 7 s /\ forall r', ~ Smallstep.final_state (srcK p) s r'.
Proof.
  intros p L s I. sem_red I. inversion I; clear I; subst. repeat sgo.
  split; [apply (src_entry p L) | intros r' F; sem_red F; inversion F].
Qed.

End WeakEnds.

Lemma ends_old: forall L r n s, ends L r n s -> WeakEnds.ends L r n s.
Proof.
  fix IH 5. intros L r n s E. destruct E as [n s F U N | n s N P ST].
  - exact (WeakEnds.ends_final L r n s F U N).
  - apply WeakEnds.ends_step; [exact N|]. intros t s' HS.
    destruct (ST t s' HS) as [T E']. split; [exact T | exact (IH L r n s' E')].
Qed.

(** ** The model's three functions at the export's types (computed)

  alloc_model.c includes the pinned lean.h (Lean v4.35.0), so the model defines
  [lean_alloc_small_object_core] at lean.h's [unsigned -> lean_object *],
  [lean_inc_heartbeat] at lean.h's [void -> void] and [mi_malloc] at
  lean/mimalloc.h's [size_t -> void *], and the export declares each at the same type (its
  tag of [lean_object] renamed to the model's in [export_named]).  [link_model_types_agree]: at
  the link [p] of the model with [export_named], the definition at each of the three names has
  the type of the export's declaration at that name, the type equality that Clight's
  [step_call] asks of the called function; [unlinked p]'s externals
  have the model's types ([CallsAdmitted.ext_fd]).  Over the first form of the export and the
  model the two types of the core differ (frozen/AllocLink.v's [link_core_type_differs]): a
  type obstruction to the intended call-preserving construction of [export_layout_sim], not a
  proof that it fails.  One program. *)
Lemma link_model_types_agree: forall p, link Bridge.AllocModelC.prog export_named = Some p ->
  forall id, In id (Bridge.AllocModelC._lean_alloc_small_object_core ::
                    Bridge.AllocModelC._lean_inc_heartbeat :: Bridge.AllocModelC._mi_malloc :: nil) ->
  match (prog_defmap p) ! id, (prog_defmap export_named) ! id with
  | Some (Gfun fd), Some (Gfun fd') => type_of_fundef fd = type_of_fundef fd'
  | _, _ => False
  end.
Proof.
  intros p L id IN. unfold prog_defmap.
  change (AST.prog_defs (program_of_program p)) with (prog_defs p).
  rewrite (link_defs_eq p L).
  cbn [In] in IN. destruct IN as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity.
Qed.

(** ** The first form of [export_named]

  [Untagged.export_named] is the export renamed to clightgen's identifiers with its own tags
  kept, [export_ids] ([export_ids_untagged]), with its two checks.  The first form of K52
  ([export_layout_sim]), its theorem [export_runs_as_link_of_layout] and the lemma
  [link_core_type_differs], over the first forms of the model, contracts and [export_named],
  are in frozen/AllocLink.v (compiled with frozen/AllocModel.v and frozen/alloc_model.c
  in their own directory by compose/alloc-link.sh); frozen/AllocLinkFalse.v refutes that
  form of K52 ([export_layout_false]). *)
Module Untagged.

Definition export_named : Clight.program :=
  Frontend.Globals.rename_prog c_renaming HelperExports.ExportWrapOfWrap.prog.

Lemma export_named_check:
  Frontend.Globals.check_rn export_fwd_pairs HelperExports.ExportWrapOfWrap.prog export_named = true.
Proof. vm_compute. reflexivity. Qed.

Lemma export_named_back_check:
  Frontend.Globals.check_rn export_back_pairs export_named HelperExports.ExportWrapOfWrap.prog = true.
Proof. vm_compute. reflexivity. Qed.

End Untagged.

(** The first form of [export_named] is [export_ids]. *)
Lemma export_ids_untagged: export_ids = Untagged.export_named.
Proof. reflexivity. Qed.

(** ** Toward [export_simpl_layout_sim] under [Mem.inject]: the global injection and the other external calls

  The global injection.  [link_inj tp p] maps each global block of [tp] to the block
  of the same name in [unlinked p], at offset 0 ([Genv.invert_symbol] in [tp], then
  [Genv.find_symbol] in [unlinked p]).  At every link [p] of the model with every program [tp]:
  each symbol of [tp] is mapped to the symbol of its name in [unlinked p] ([link_inj_symbol]:
  [Linking.prog_defmap_linkorder] defines the name in [p], and [CallsAdmitted.ext_prog] keeps
  the symbols, [ext_prog_symbol]), and distinct blocks of [tp] go to distinct blocks
  ([link_inj_injective]).  The fresh blocks (the run's allocations, at or above
  [Genv.genv_next] of [tp]) are not in [link_inj]: a simulation extends the injection at each
  allocation (CompCert's [Mem.alloc_parallel_inject]).  [link_inj] is Transport.v's [j0] at
  every name; the initial memories are in AllocInject.v.

  LinkPublic.v's public-symbol case.  CompCert's [Events.symbols_inject] holds at no
  injection from [tp] to [unlinked p] when [_malloc] is not public and defined in [tp]
  ([layout_no_inject], from LinkPublic.v's [link_no_inject]): its first clause asks the two
  environments for the same public symbols.  [simpl_inject_pub] checks that case at
  [export_simpl]: [_malloc] is public in [unlinked p] and not in [export_simpl], no injection
  meets [symbols_inject], and [link_inj] meets [symbols_inject_pub].  [symbols_inject_pub] is
  [symbols_inject] with that clause weakened to an inclusion (a public symbol of the first
  environment is public in the second) and the other three clauses word for word;
  [symbols_inject_pub_of]: [symbols_inject] gives it.  [link_inj_pub]: [link_inj tp p] meets it
  at every link [p] of the model with every [tp] (the volatile flags: [linkorder_vardef] keeps
  them, [gd_volatile_lo], and [ext_prog] replaces only the model's three functions, which are
  functions in every link, [unl_volatile]).  CompCert uses the first clause of
  [symbols_inject] only in [Events.eventval_match_inject] (the volatile loads and stores, the
  annotations), where the inclusion suffices ([eventval_match_inject_pub],
  [eventval_list_match_inject_pub]).

  The other external calls.  [ext_inject_pub S]: [ec_mem_inject] of
  [extcall_properties] with [symbols_inject_pub] for [symbols_inject].  [ext_inject_over ES IA]
  asks it of every external function of [ES] and every inline assembly of [IA]; at CompCert's
  [external_functions_sem] and [inline_assembly_sem] it is the premise for the other external calls, stated
  here and used by no theorem yet.  NON-VACUITY ([ext_inject_satisfiable]):
  [AllocModel.spec_sem] and the empty inline assembly meet [extcall_properties] at every name
  and signature (the form of [external_functions_properties] and
  [inline_assembly_properties]), [ext_inject_over], [ext_rename_over] at every bijection, K47,
  K49 and [noreturn] at the panic; every silent semantics with [extcall_properties] meets
  [ext_inject_pub] ([ext_inject_pub_of_silent], through [ec_mem_inject] at [SemKSimpl.se0]).
  Every link of the model and every program, except [simpl_inject_pub] (one program). *)

Require Bridge.SemKSimpl Frontend.Transport.
Local Transparent Linker_vardef.

(** [add_globals] at two lists of the same names, from two environments with the same symbols
    and next block, gives the same symbols and next block (every two lists). *)
Lemma add_globals_symb: forall (l1 l2: list (ident * globdef Clight.fundef type)) (g1 g2: Genv.t Clight.fundef type),
  map fst l1 = map fst l2 -> Genv.genv_symb g1 = Genv.genv_symb g2 -> Genv.genv_next g1 = Genv.genv_next g2 ->
  Genv.genv_symb (Genv.add_globals g1 l1) = Genv.genv_symb (Genv.add_globals g2 l2) /\
  Genv.genv_next (Genv.add_globals g1 l1) = Genv.genv_next (Genv.add_globals g2 l2).
Proof.
  induction l1 as [|d1 l1 IH]; intros l2 g1 g2 E S N; destruct l2 as [|d2 l2];
    cbn [map] in E; try discriminate E.
  - split; [exact S | exact N].
  - injection E as E1 E2.
    assert (S1: Genv.genv_symb (Genv.add_global g1 d1) = Genv.genv_symb (Genv.add_global g2 d2)).
    { change (PTree.set (fst d1) (Genv.genv_next g1) (Genv.genv_symb g1) =
              PTree.set (fst d2) (Genv.genv_next g2) (Genv.genv_symb g2)).
      rewrite E1, S, N. reflexivity. }
    assert (N1: Genv.genv_next (Genv.add_global g1 d1) = Genv.genv_next (Genv.add_global g2 d2)).
    { change (Pos.succ (Genv.genv_next g1) = Pos.succ (Genv.genv_next g2)). rewrite N. reflexivity. }
    exact (IH l2 (Genv.add_global g1 d1) (Genv.add_global g2 d2) E2 S1 N1).
Qed.

(** [CallsAdmitted.ext_prog] keeps the symbols (every table and program). *)
Lemma ext_prog_symbol: forall t (p: Clight.program) id,
  Genv.find_symbol (Clight.globalenv (Bridge.CallsAdmitted.ext_prog t p)) id =
  Genv.find_symbol (Clight.globalenv p) id.
Proof.
  intros t p id.
  assert (M: map fst (map (Bridge.CallsAdmitted.ext_def t) (prog_defs p)) = map fst (prog_defs p)).
  { induction (prog_defs p) as [|[i g] l IH]; [reflexivity|].
    cbn [map]. rewrite IH. f_equal. unfold Bridge.CallsAdmitted.ext_def. cbn [fst].
    destruct (Bridge.CallsAdmitted.ext_find t i); reflexivity. }
  destruct (add_globals_symb (map (Bridge.CallsAdmitted.ext_def t) (prog_defs p)) (prog_defs p)
    (@Genv.empty_genv Clight.fundef type (prog_public p)) (@Genv.empty_genv Clight.fundef type (prog_public p))
    M eq_refl eq_refl) as [S _].
  change (PTree.get id (Genv.genv_symb (Genv.add_globals (@Genv.empty_genv Clight.fundef type (prog_public p))
            (map (Bridge.CallsAdmitted.ext_def t) (prog_defs p)))) =
          PTree.get id (Genv.genv_symb (Genv.add_globals (@Genv.empty_genv Clight.fundef type (prog_public p))
            (prog_defs p)))).
  rewrite S. reflexivity.
Qed.

(** The volatile flag of a definition ([false] at a function). *)
Definition gd_volatile (gd: globdef Clight.fundef type) : bool :=
  match gd with Gvar v => gvar_volatile v | Gfun _ => false end.

Lemma gd_volatile_lo: forall (gd1 gd2: globdef Clight.fundef type), linkorder gd1 gd2 ->
  gd_volatile gd2 = gd_volatile gd1.
Proof.
  intros gd1 gd2 L. change (linkorder_def gd1 gd2) in L.
  destruct L as [fd1 fd2 _|v1 v2 LV]; [reflexivity|].
  change (linkorder_vardef v1 v2) in LV. destruct LV. reflexivity.
Qed.

Lemma vol_of_defs: forall (ge: Genv.t Clight.fundef type) b,
  Genv.block_is_volatile ge b = match Genv.find_def ge b with Some gd => gd_volatile gd | None => false end.
Proof.
  intros ge b. unfold Genv.block_is_volatile, Genv.find_var_info.
  destruct (Genv.find_def ge b) as [[f|v]|]; reflexivity.
Qed.

(** The block of a defined name is volatile as its definition (every program). *)
Lemma genv_volatile: forall (q: Clight.program) id b gd, (prog_defmap (program_of_program q))!id = Some gd ->
  Genv.find_symbol (Clight.globalenv q) id = Some b ->
  Genv.block_is_volatile (Clight.globalenv q) b = gd_volatile gd.
Proof.
  intros q id b gd D S.
  destruct (proj1 (Genv.find_def_symbol _ _ _) D) as (b2 & S2 & F).
  change (Genv.find_symbol (Genv.globalenv (program_of_program q)) id = Some b) in S.
  rewrite S in S2. injection S2 as <-.
  change (Genv.find_def (Clight.globalenv q) b = Some gd) in F.
  rewrite vol_of_defs, F. reflexivity.
Qed.

(** [add_globals] at two lists with the same volatile flags, from two environments with the
    same next block and flags, gives the same flags at every block (every two lists). *)
Lemma add_globals_vol: forall (l1 l2: list (ident * globdef Clight.fundef type)) (g1 g2: Genv.t Clight.fundef type),
  Forall2 (fun d1 d2 => gd_volatile (snd d1) = gd_volatile (snd d2)) l1 l2 ->
  Genv.genv_next g1 = Genv.genv_next g2 ->
  (forall b, option_map gd_volatile ((Genv.genv_defs g1)!b) = option_map gd_volatile ((Genv.genv_defs g2)!b)) ->
  forall b, option_map gd_volatile ((Genv.genv_defs (Genv.add_globals g1 l1))!b) =
            option_map gd_volatile ((Genv.genv_defs (Genv.add_globals g2 l2))!b).
Proof.
  intros l1 l2 g1 g2 F. revert g1 g2.
  induction F as [|d1 d2 r1 r2 V F' IH]; intros g1 g2 N D.
  - exact D.
  - cbv beta in V.
    assert (N1: Genv.genv_next (Genv.add_global g1 d1) = Genv.genv_next (Genv.add_global g2 d2)).
    { change (Pos.succ (Genv.genv_next g1) = Pos.succ (Genv.genv_next g2)). rewrite N. reflexivity. }
    assert (D1: forall b, option_map gd_volatile ((Genv.genv_defs (Genv.add_global g1 d1))!b) =
                          option_map gd_volatile ((Genv.genv_defs (Genv.add_global g2 d2))!b)).
    { intros b.
      change (option_map gd_volatile ((PTree.set (Genv.genv_next g1) (snd d1) (Genv.genv_defs g1))!b) =
              option_map gd_volatile ((PTree.set (Genv.genv_next g2) (snd d2) (Genv.genv_defs g2))!b)).
      rewrite N, !PTree.gsspec. destruct (peq b (Genv.genv_next g2)).
      - cbn [option_map]. rewrite V. reflexivity.
      - exact (D b). }
    exact (IH (Genv.add_global g1 d1) (Genv.add_global g2 d2) N1 D1).
Qed.

Lemma ext_defs_vol: forall t (l: list (ident * globdef Clight.fundef type)),
  (forall i g, In (i, g) l -> Bridge.CallsAdmitted.ext_find t i <> None -> gd_volatile g = false) ->
  Forall2 (fun d1 d2 => gd_volatile (snd d1) = gd_volatile (snd d2)) (map (Bridge.CallsAdmitted.ext_def t) l) l.
Proof.
  intros t l. induction l as [|[i g] l IH]; intros C; [constructor|].
  cbn [map]. constructor.
  - cbv beta. unfold Bridge.CallsAdmitted.ext_def. cbn [fst].
    destruct (Bridge.CallsAdmitted.ext_find t i) as [fd|] eqn:E; [|reflexivity].
    cbn [snd]. symmetry. change (gd_volatile g = false).
    apply (C i g); [left; reflexivity | rewrite E; discriminate].
  - apply IH. intros i' g' IN N. exact (C i' g' (or_intror IN) N).
Qed.

(** [CallsAdmitted.ext_prog] keeps the volatile flags when no name of its table is a volatile
    variable (every table and program). *)
Lemma ext_prog_volatile: forall t (p: Clight.program),
  (forall i g, In (i, g) (prog_defs p) -> Bridge.CallsAdmitted.ext_find t i <> None -> gd_volatile g = false) ->
  forall b, Genv.block_is_volatile (Clight.globalenv (Bridge.CallsAdmitted.ext_prog t p)) b =
            Genv.block_is_volatile (Clight.globalenv p) b.
Proof.
  intros t p C b.
  assert (V := add_globals_vol (map (Bridge.CallsAdmitted.ext_def t) (prog_defs p)) (prog_defs p)
    (@Genv.empty_genv Clight.fundef type (prog_public p)) (@Genv.empty_genv Clight.fundef type (prog_public p))
    (ext_defs_vol t (prog_defs p) C) eq_refl (fun b0 => eq_refl) b).
  change (option_map gd_volatile (Genv.find_def (Clight.globalenv (Bridge.CallsAdmitted.ext_prog t p)) b) =
          option_map gd_volatile (Genv.find_def (Clight.globalenv p) b)) in V.
  rewrite !vol_of_defs. revert V.
  destruct (Genv.find_def (Clight.globalenv (Bridge.CallsAdmitted.ext_prog t p)) b);
    destruct (Genv.find_def (Clight.globalenv p) b); cbn [option_map]; intros V; congruence.
Qed.

(** The names of [model_ext]. *)
Lemma model_ext_find: forall i, Bridge.CallsAdmitted.ext_find model_ext i <> None ->
  i = Bridge.AllocModelC._lean_alloc_small_object_core \/ i = Bridge.AllocModelC._lean_inc_heartbeat \/
  i = Bridge.AllocModelC._mi_malloc.
Proof.
  intros i N. unfold model_ext in N. cbn [Bridge.CallsAdmitted.ext_find] in N.
  destruct (Pos.eqb i Bridge.AllocModelC._lean_alloc_small_object_core) eqn:E1;
    [left; exact (proj1 (Pos.eqb_eq _ _) E1)|].
  destruct (Pos.eqb i Bridge.AllocModelC._lean_inc_heartbeat) eqn:E2;
    [right; left; exact (proj1 (Pos.eqb_eq _ _) E2)|].
  destruct (Pos.eqb i Bridge.AllocModelC._mi_malloc) eqn:E3;
    [right; right; exact (proj1 (Pos.eqb_eq _ _) E3)|].
  exfalso. apply N. reflexivity.
Qed.

(** At every link of the model, the names of [model_ext] are functions, so [unlinked p] has
    the volatile flags of [p] (every [tp]). *)
Lemma unl_volatile_cond: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  forall i g, In (i, g) (prog_defs p) -> Bridge.CallsAdmitted.ext_find model_ext i <> None -> gd_volatile g = false.
Proof.
  intros tp p L i g IN N.
  assert (D: (prog_defmap (program_of_program p))!i = Some g).
  { unfold prog_defmap. apply PTree_Properties.of_list_norepet; [exact (link_norepet _ _ _ L) | exact IN]. }
  destruct (model_ext_find i N) as [E|[E|E]]; subst i.
  - rewrite (model_defmap_link tp p Bridge.AllocModelC._lean_alloc_small_object_core
      Bridge.AllocModelC.f_lean_alloc_small_object_core L ltac:(vm_compute; reflexivity)) in D.
    injection D as <-. reflexivity.
  - rewrite (model_defmap_link tp p Bridge.AllocModelC._lean_inc_heartbeat
      Bridge.AllocModelC.f_lean_inc_heartbeat L ltac:(vm_compute; reflexivity)) in D.
    injection D as <-. reflexivity.
  - rewrite (model_defmap_link tp p Bridge.AllocModelC._mi_malloc
      Bridge.AllocModelC.f_mi_malloc L ltac:(vm_compute; reflexivity)) in D.
    injection D as <-. reflexivity.
Qed.

Lemma unl_volatile: forall tp p, link Bridge.AllocModelC.prog tp = Some p -> forall b,
  Genv.block_is_volatile (Clight.globalenv (unlinked p)) b = Genv.block_is_volatile (Clight.globalenv p) b.
Proof.
  intros tp p L b. unfold unlinked. rewrite (unlinked_table tp p L).
  apply ext_prog_volatile. exact (unl_volatile_cond tp p L).
Qed.

(** THE GLOBAL INJECTION: each global block of [tp] to the block of its name in [unlinked p],
    Transport.v's [j0] at the set of every name; [link_inj_def] unfolds it. *)
Definition link_inj (tp p: Clight.program) : meminj := Frontend.Transport.j0 tp (unlinked p) (fun _ => true).

Lemma link_inj_def: forall tp p b, link_inj tp p b =
  match Genv.invert_symbol (Clight.globalenv tp) b with
  | Some id => match Genv.find_symbol (Clight.globalenv (unlinked p)) id with
               | Some b' => Some (b', 0%Z)
               | None => None
               end
  | None => None
  end.
Proof. intros tp p b. reflexivity. Qed.

Lemma link_inj_inv: forall tp p b b' delta, link_inj tp p b = Some (b', delta) ->
  exists id, Genv.find_symbol (Clight.globalenv tp) id = Some b /\
    Genv.find_symbol (Clight.globalenv (unlinked p)) id = Some b' /\ delta = 0%Z.
Proof.
  intros tp p b b' delta E. rewrite link_inj_def in E.
  destruct (Genv.invert_symbol (Clight.globalenv tp) b) as [id|] eqn:I; [|discriminate E].
  destruct (Genv.find_symbol (Clight.globalenv (unlinked p)) id) as [b2|] eqn:F; [|discriminate E].
  injection E as <- <-. exists id. split; [apply Genv.invert_find_symbol; exact I|].
  split; [exact F | reflexivity].
Qed.

(** Each symbol of [tp] is mapped to the symbol of its name, at every link of the model. *)
Theorem link_inj_symbol: forall tp p id b, link Bridge.AllocModelC.prog tp = Some p ->
  Genv.find_symbol (Clight.globalenv tp) id = Some b ->
  exists b', link_inj tp p b = Some (b', 0%Z) /\ Genv.find_symbol (Clight.globalenv (unlinked p)) id = Some b'.
Proof.
  intros tp p id b L S.
  assert (D1: exists gd, (prog_defmap (program_of_program tp))!id = Some gd).
  { apply prog_defmap_dom. eapply Genv.find_symbol_inversion. exact S. }
  destruct D1 as [gd1 D1].
  destruct (proj2 (link_linkorder _ _ _ L)) as [LO _].
  destruct (prog_defmap_linkorder _ _ _ _ LO D1) as (gd2 & D2 & _).
  destruct (proj1 (Genv.find_def_symbol _ _ _) D2) as (b' & S2 & _).
  assert (S3: Genv.find_symbol (Clight.globalenv (unlinked p)) id = Some b').
  { unfold unlinked. rewrite ext_prog_symbol. exact S2. }
  exists b'. split; [|exact S3].
  assert (I: Genv.invert_symbol (Clight.globalenv tp) b = Some id) by (apply Genv.find_invert_symbol; exact S).
  rewrite link_inj_def. rewrite I. cbv beta iota. rewrite S3. reflexivity.
Qed.

Theorem link_inj_injective: forall tp p b1 b2 b' d1 d2,
  link_inj tp p b1 = Some (b', d1) -> link_inj tp p b2 = Some (b', d2) -> b1 = b2.
Proof.
  intros tp p b1 b2 b' d1 d2 J1 J2.
  destruct (link_inj_inv tp p b1 b' d1 J1) as (id1 & S1 & T1 & _).
  destruct (link_inj_inv tp p b2 b' d2 J2) as (id2 & S2 & T2 & _).
  apply Genv.find_invert_symbol in T1. apply Genv.find_invert_symbol in T2.
  assert (E: id1 = id2) by congruence. subst id2. congruence.
Qed.

(** CompCert's [Events.symbols_inject] with its first clause (the same public symbols)
    weakened to an inclusion; the other three clauses word for word. *)
Definition symbols_inject_pub (f: meminj) (ge1 ge2: Senv.t) : Prop :=
   (forall id, Senv.public_symbol ge1 id = true -> Senv.public_symbol ge2 id = true)
/\ (forall id b1 b2 delta,
     f b1 = Some (b2, delta) -> Senv.find_symbol ge1 id = Some b1 ->
     delta = 0%Z /\ Senv.find_symbol ge2 id = Some b2)
/\ (forall id b1,
     Senv.public_symbol ge1 id = true -> Senv.find_symbol ge1 id = Some b1 ->
     exists b2, f b1 = Some (b2, 0%Z) /\ Senv.find_symbol ge2 id = Some b2)
/\ (forall b1 b2 delta,
     f b1 = Some (b2, delta) ->
     Senv.block_is_volatile ge2 b2 = Senv.block_is_volatile ge1 b1).

Lemma symbols_inject_pub_of: forall f ge1 ge2, Events.symbols_inject f ge1 ge2 -> symbols_inject_pub f ge1 ge2.
Proof.
  intros f ge1 ge2 SI. unfold Events.symbols_inject in SI. destruct SI as (A & B & C & D).
  split; [|split; [exact B | split; [exact C | exact D]]].
  intros id P. rewrite A. exact P.
Qed.

(** [linkorder] keeps a public, defined name (LinkPublic.v's [pub_b_link] at a [linkorder]). *)
Lemma pub_b_lo: forall (q p: Clight.program) id, linkorder q p ->
  Frontend.Public.pub_b q id = true -> Frontend.Public.pub_b p id = true.
Proof.
  intros q p id LO P.
  unfold Frontend.Public.pub_b in P. apply andb_prop in P. destruct P as [P1 P2].
  destruct LO as [LO _].
  apply existsb_exists in P2. destruct P2 as ([i g] & IN & E). cbn [fst] in E.
  apply Pos.eqb_eq in E. subst i.
  assert (D: exists gd, (prog_defmap (program_of_program q)) ! id = Some gd).
  { apply prog_defmap_dom. unfold prog_defs_names.
    change (AST.prog_defs (program_of_program q)) with (prog_defs q).
    exact (in_map fst _ _ IN). }
  destruct D as [gd D].
  destruct (prog_defmap_linkorder _ _ _ _ LO D) as (gd2 & D2 & _).
  destruct LO as (_ & INC & _).
  unfold Frontend.Public.pub_b. apply andb_true_intro. split.
  - apply Frontend.Public.existsb_eqb_in. apply INC. apply Frontend.Public.existsb_eqb_in. exact P1.
  - apply existsb_exists. exists (id, gd2). split; [|exact (Pos.eqb_refl _)].
    change (prog_defs p) with (AST.prog_defs (program_of_program p)). apply in_prog_defmap. exact D2.
Qed.

(** THE GLOBAL INJECTION MEETS [symbols_inject_pub] at every link of the model with every
    program [tp]. *)
Theorem link_inj_pub: forall tp p, link Bridge.AllocModelC.prog tp = Some p ->
  symbols_inject_pub (link_inj tp p) (Clight.globalenv tp) (Clight.globalenv (unlinked p)).
Proof.
  intros tp p L. unfold symbols_inject_pub. split; [|split; [|split]].
  - intros id P.
    change (Genv.public_symbol (Genv.globalenv tp) id = true) in P.
    change (Genv.public_symbol (Genv.globalenv (unlinked p)) id = true).
    rewrite (Frontend.Public.pub_b_spec tp id) in P. rewrite (Frontend.Public.pub_b_spec (unlinked p) id).
    unfold unlinked. rewrite Bridge.LinkPublic.pub_b_ext.
    exact (pub_b_lo tp p id (proj2 (link_linkorder _ _ _ L)) P).
  - intros id b1 b2 delta J S.
    destruct (link_inj_inv tp p b1 b2 delta J) as (id' & S1 & S2 & ->).
    split; [reflexivity|].
    change (Genv.find_symbol (Clight.globalenv tp) id = Some b1) in S.
    assert (E: id' = id).
    { apply Genv.find_invert_symbol in S. apply Genv.find_invert_symbol in S1. congruence. }
    subst id'. exact S2.
  - intros id b1 _ S. change (Genv.find_symbol (Clight.globalenv tp) id = Some b1) in S.
    destruct (link_inj_symbol tp p id b1 L S) as (b2 & J & S2). exists b2. split; [exact J | exact S2].
  - intros b1 b2 delta J.
    destruct (link_inj_inv tp p b1 b2 delta J) as (id & S1 & S2 & _).
    change (Genv.block_is_volatile (Clight.globalenv (unlinked p)) b2 =
            Genv.block_is_volatile (Clight.globalenv tp) b1).
    rewrite (unl_volatile tp p L b2).
    unfold unlinked in S2. rewrite ext_prog_symbol in S2.
    assert (D1: exists gd, (prog_defmap (program_of_program tp))!id = Some gd).
    { apply prog_defmap_dom. eapply Genv.find_symbol_inversion. exact S1. }
    destruct D1 as [gd1 D1].
    destruct (proj2 (link_linkorder _ _ _ L)) as [LO _].
    destruct (prog_defmap_linkorder _ _ _ _ LO D1) as (gd2 & D2 & LD).
    rewrite (genv_volatile p id b2 gd2 D2 S2), (genv_volatile tp id b1 gd1 D1 S1).
    exact (gd_volatile_lo gd1 gd2 LD).
Qed.

(** LinkPublic.v's public-symbol case at [export_simpl]: [_malloc] is public in [unlinked p]
    and not in [export_simpl], so no injection meets CompCert's [symbols_inject]
    ([layout_no_inject]), and [link_inj] meets [symbols_inject_pub] ([link_inj_pub]).  One
    program. *)
Theorem simpl_inject_pub: forall p, link Bridge.AllocModelC.prog export_simpl = Some p ->
  symbols_inject_pub (link_inj export_simpl p) (Clight.globalenv export_simpl) (Clight.globalenv (unlinked p)) /\
  Senv.public_symbol (Clight.globalenv export_simpl) Bridge.AllocModelC._malloc = false /\
  Senv.public_symbol (Clight.globalenv (unlinked p)) Bridge.AllocModelC._malloc = true /\
  forall j, ~ Events.symbols_inject j (Clight.globalenv export_simpl) (Clight.globalenv (unlinked p)).
Proof.
  intros p L. split; [exact (link_inj_pub _ _ L)|].
  assert (P: Frontend.Public.pub_b export_simpl Bridge.AllocModelC._malloc = false) by (vm_compute; reflexivity).
  split; [|split].
  - change (Genv.public_symbol (Genv.globalenv export_simpl) Bridge.AllocModelC._malloc = false).
    rewrite Frontend.Public.pub_b_spec. exact P.
  - change (Genv.public_symbol (Genv.globalenv (unlinked p)) Bridge.AllocModelC._malloc = true).
    rewrite Frontend.Public.pub_b_spec. unfold unlinked. rewrite Bridge.LinkPublic.pub_b_ext.
    exact (link_malloc_public _ _ L).
  - intros j. exact (layout_no_inject _ _ j L P).
Qed.

(** The one use of the first clause in CompCert: [Events.eventval_match_inject] holds with the
    inclusion (every injection and two environments). *)
Lemma eventval_match_inject_pub: forall f ge1 ge2 ev ty v1 v2, symbols_inject_pub f ge1 ge2 ->
  eventval_match ge1 ev ty v1 -> Val.inject f v1 v2 -> eventval_match ge2 ev ty v2.
Proof.
  intros f ge1 ge2 ev ty v1 v2 SI EM. destruct SI as (A & B & C & D).
  destruct EM as [i|i|x|x|id b ofs P S]; intros VI.
  - inversion VI; subst; constructor.
  - inversion VI; subst; constructor.
  - inversion VI; subst; constructor.
  - inversion VI; subst; constructor.
  - inversion VI; subst.
    match goal with J: f b = Some (?b2, ?delta) |- _ =>
      destruct (B id b b2 delta J S) as [-> S2] end.
    rewrite Ptrofs.add_zero. apply ev_match_ptr; [exact (A id P) | exact S2].
Qed.

Lemma eventval_list_match_inject_pub: forall f ge1 ge2 evl tyl vl1, symbols_inject_pub f ge1 ge2 ->
  eventval_list_match ge1 evl tyl vl1 -> forall vl2, Val.inject_list f vl1 vl2 -> eventval_list_match ge2 evl tyl vl2.
Proof.
  intros f ge1 ge2 evl tyl vl1 SI EL. induction EL as [|e1 el t1 tl w1 wl EM EL' IH]; intros vl2 VI.
  - inversion VI; subst; constructor.
  - inversion VI; subst. constructor; [eapply eventval_match_inject_pub; eassumption | apply IH; assumption].
Qed.

(** The other external calls: [ec_mem_inject] of [extcall_properties] at [symbols_inject_pub]. *)
Definition ext_inject_pub (S: extcall_sem) : Prop :=
  forall ge1 ge2 vargs m1 t vres m2 f m1' vargs',
    symbols_inject_pub f ge1 ge2 ->
    S ge1 vargs m1 t vres m2 ->
    Mem.inject f m1 m1' ->
    Val.inject_list f vargs vargs' ->
    exists f' vres' m2',
       S ge2 vargs' m1' t vres' m2'
    /\ Val.inject f' vres vres'
    /\ Mem.inject f' m2 m2'
    /\ Mem.unchanged_on (loc_unmapped f) m1 m2
    /\ Mem.unchanged_on (loc_out_of_reach f m1) m1' m2'
    /\ inject_incr f f'
    /\ inject_separated f f' m1 m1'.

(** The premise for the other external calls at the families [ES] of external functions and [IA] of inline
    assembly (at CompCert's: [ext_inject_over external_functions_sem inline_assembly_sem]). *)
Definition ext_inject_over (ES IA: string -> signature -> extcall_sem) : Prop :=
  (forall name sg, ext_inject_pub (ES name sg)) /\ (forall txt sg, ext_inject_pub (IA txt sg)).

(** A silent semantics ([AllocModel.silent_sem]) with [extcall_properties] meets
    [ext_inject_pub] (every semantics and signature). *)
Lemma ext_inject_pub_of_silent: forall (S: extcall_sem) sg,
  extcall_properties S sg -> Bridge.AllocModel.silent_sem S -> ext_inject_pub S.
Proof.
  intros S sg P SI ge1 ge2 vargs m1 t vres m2 f m1' vargs' _ H MI VI.
  destruct (SI ge1 Bridge.SemKSimpl.se0 vargs m1 t vres m2 H) as [T H0]. subst t.
  destruct (@ec_mem_inject S sg P Bridge.SemKSimpl.se0 Bridge.SemKSimpl.se0 vargs m1 E0 vres m2 f m1' vargs'
    (Bridge.SemKSimpl.se0_inject f) H0 MI VI) as (f' & vres' & m2' & H' & R).
  destruct (SI Bridge.SemKSimpl.se0 ge2 vargs' m1' E0 vres' m2' H') as [_ H2].
  exists f', vres', m2'. split; [exact H2 | exact R].
Qed.

(** NON-VACUITY of that premise, with the route's other premises on the external
    families: [AllocModel.spec_sem] and the empty inline assembly meet [extcall_properties] at
    every name and signature, [ext_inject_over], [ext_rename_over] at every bijection, K47,
    K49 and [noreturn] at the panic. *)
Theorem ext_inject_satisfiable: exists ES IA: string -> signature -> extcall_sem,
  (forall name sg, extcall_properties (ES name sg) sg) /\
  (forall txt sg, extcall_properties (IA txt sg) sg) /\
  ext_inject_over ES IA /\ (forall g, ext_rename_over ES IA g) /\
  Bridge.AllocModel.model_linked_on ES /\ Bridge.AllocModel.model_linked_oom ES /\
  Bridge.LeanRuntimeHelpers.noreturn ES "lean_internal_panic_out_of_memory"%string.
Proof.
  destruct Bridge.AllocModel.null_branch_satisfiable as [_ (ES & P & L & O & N & S)].
  exists ES, (fun _ _ => Bridge.LeanRuntimeContracts.empty_sem).
  split; [exact P|]. split; [intros txt sg; exact (Bridge.LeanRuntimeContracts.empty_sem_ok sg)|].
  split.
  { split.
    - intros name sg. exact (ext_inject_pub_of_silent _ sg (P name sg) (S name sg)).
    - intros txt sg. exact (ext_inject_pub_of_silent _ sg (Bridge.LeanRuntimeContracts.empty_sem_ok sg)
        (silent_empty_family txt sg)). }
  split; [intros g; exact (ext_rename_over_silent _ _ g S silent_empty_family)|].
  split; [exact L|]. split; [exact O | exact N].
Qed.

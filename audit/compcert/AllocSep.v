(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The link's two units compiled separately at assembly, without K48

  AllocAsm.v's [link_asm_behaves] is about the link of the allocator model with [export_simpl]
  compiled as one Clight program.  Here the two units are compiled separately and linked at
  assembly, as a C toolchain does: CompCert's separate compilation theorem
  ([Compiler.separate_transf_c_program_correct]) from Cshmgen on, at [Clight.semantics2].
  - [back_separate_list] (every nonempty list of Clight units): when [back_program]
    (ClightBackendSemantics.v) compiles each unit, and the units link to [p], the assembly
    units link to some [tp] and [Clight.semantics2 p] is simulated by [Asm.semantics tp]
    ([Linking.link_list_compose_passes] at ClightBackendSemantics.v's [back_passes], whose
    passes commute with linking);
  - [link_list_two] (every linker): the link of a list of two units is their link;
  - [layout_separate_asm_behaves] (every second unit [q], every trace and value):
    when [q] meets K52's form [AllocLink.layout_lsim q], links with the model to [p] in which no
    other external has a contract of the model's table, runs in K52's source semantics to the
    trace [t] (an output trace) and the value [r], and CompCert's passes after SimplLocals compile
    the model to [tm] (PREMISES K56, OPEN) and [q] to [tq] (PREMISES K58, OPEN), [tm] and [tq]
    link, and the linked assembly program has the behavior [Terminates t r] and no other
    ([back_separate_list] at the two units, [AllocLink.link_lsim_of_layout], ShortPath.v's
    [terminates_behaves_unique] at [Asm.semantics_determinate]);
  - [layout_separate_premises_hold]: its premises other than the two compilation equations hold
    together, at [q = export_simpl] ([AllocInject.export_simpl_layout_sim_holds],
    [AllocLink.simpl_link_exists], AllocRoute.v's [export_simpl_kt_none] and
    [export_simpl_terminates_K]);
  - [separate_link_asm_behaves]: [layout_separate_asm_behaves] at [export_simpl]: when
    CompCert's passes after SimplLocals compile the model [AllocModelC.prog] to [tm] (PREMISES
    K56, OPEN) and ccomp's Clight compiler compiles [AllocLink.export_named] to [te] (PREMISES
    K57, OPEN), [tm] and [te] link, and the linked assembly program has the behavior
    [Terminates E0 (Int.repr 7)] and no other.
  The premises K56, K57 and K58 are compilation equations, OPEN for K15's reason: Allocation's
  solver is sealed, so no Rocq proof computes CompCert's output.  No theorem of this file takes
  K48 ([alloc_ctor_externals_on external_functions_sem]) or K38; in the link the model's three
  functions are internal.  - [layout_separate_asm_behaves_rn] (every bijection [b] of
    identifiers, unit, trace and value): [layout_separate_asm_behaves] with the linked assembly
    program renamed by [fw b] (AsmRename.v's [match_asm_rn]): under Globals.v's
    [ext_rename (fw b)] (PREMISES K51), every such renaming of it has the behavior
    [Terminates (rtr (fw b) t) r] and no other ([AsmRename.asm_rename_behaves]);
  - [separate_link_asm_behaves_ccomp]: [separate_link_asm_behaves]'s linked program
    at ccomp's identifiers ([AsmRename.asm_rename] by the bijection of the export's name table
    back to them, [AllocLink.export_back_pairs], the bijection of
    [AllocLink.export_named_back_check]): under K51 at that bijection, it has the behavior
    [Terminates E0 (Int.repr 7)] and no other.
  The scope is two units, the model and one unit [q] at clightgen's identifiers, and their
  linked assembly program at every numbering of identifiers.  ccomp's own assembly of its
  export [E2] (HelperExports.ExportWrapOfWrap.prog, at ccomp's identifiers) is not covered: no
  theorem says that it is the renaming of the assembly of [export_named]. *)
From compcert Require Import Coqlib Errors AST Linking Integers Values Events Smallstep Behaviors.
From compcert Require Import Ctypes Clight.
From compcert Require Asm Compiler SimplLocals.
Require Bridge.AllocModelC Bridge.AllocLink Bridge.AllocInject Bridge.AllocRoute.
Require Bridge.SemK Bridge.BackendCertificateSemantics Bridge.ShortPath.
Require Frontend.Globals Frontend.Temps Bridge.AsmRename.
Require Import Bridge.ClightBackendSemantics.

(** CompCert's separate compilation from Cshmgen on: when CompCert's passes after SimplLocals
    compile each Clight unit of a nonempty list [units] to the assembly unit at its place in
    [asm_units], and the Clight units link to [p], the assembly units link to some [tp], and
    [Clight.semantics2 p] is simulated by [Asm.semantics tp].  Every list of Clight units; the
    proof is [Compiler.separate_transf_c_program_correct]'s (CompCert's
    [Linking.link_list_compose_passes]) at [back_passes]. *)
Theorem back_separate_list (units: nlist Clight.program) (asm_units: nlist Asm.program)
    (p: Clight.program) :
  nlist_forall2 (fun u t => back_program u = OK t) units asm_units ->
  link_list units = Some p ->
  exists tp, link_list asm_units = Some tp /\
    forward_simulation (Clight.semantics2 p) (Asm.semantics tp).
Proof.
  intros U L.
  assert (UM: nlist_forall2 match_back units asm_units).
  { eapply nlist_forall2_imply. exact U. simpl; intros. apply back_program_match; auto. }
  assert (exists tp, link_list asm_units = Some tp /\ match_back p tp) as (tp & LT & MT).
  { eapply link_list_compose_passes; eauto. }
  exists tp; split; [exact LT|].
  apply match_back_correct. exact MT.
Qed.

(** The link of a list of two units is their link.  Every linker. *)
Lemma link_list_two {A: Type} {LA: Linker A} (a b: A) :
  link_list (ncons a (nbase b)) = link a b.
Proof. reflexivity. Qed.

(** THE MODEL AND A UNIT AT ASSEMBLY, NO K48: at every Clight unit [q] that meets K52's form
    [AllocLink.layout_lsim q] (PREMISES K52), every link [p] of the model with [q] in which no
    other external has a contract of [AllocLink.model_kt p], every run of [q] in K52's source
    semantics ([SemK.sem_K (model_kt p) function_entry2 q]) to an output trace [t] and a value
    [r], and every two assembly programs [tm] and [tq] that CompCert's passes after SimplLocals
    give from the model ([back_program AllocModelC.prog = OK tm], PREMISES K56, OPEN) and from
    [q] ([back_program q = OK tq], PREMISES K58, OPEN), [tm] and [tq] link to some [tp], and
    [Asm.semantics tp] has the behavior [Terminates t r] and no other.  The run through
    [AllocLink.link_lsim_of_layout] to the link and through [back_separate_list] at the two
    units to [tp] ([lean_forward_simulation_preserves_termination]), then ShortPath.v's
    [terminates_behaves_unique] at [Asm.semantics_determinate].  Every such unit, trace and
    value; [layout_separate_premises_hold] is an instance of its non-compilation premises. *)
Theorem layout_separate_asm_behaves (q p: Clight.program) (t: trace) (r: int)
    (tm tq: Asm.program) :
  Bridge.AllocLink.layout_lsim q ->
  link Bridge.AllocModelC.prog q = Some p ->
  Bridge.SemK.kt_none (Bridge.AllocLink.model_kt p) (prog_defs p) = true ->
  Bridge.BackendCertificateSemantics.lean_terminates
    (Bridge.SemK.sem_K (Bridge.AllocLink.model_kt p) function_entry2 q) t r ->
  output_trace t ->
  back_program Bridge.AllocModelC.prog = OK tm ->
  back_program q = OK tq ->
  exists tp, link tm tq = Some tp /\
    program_behaves (Asm.semantics tp) (Terminates t r) /\
    (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates t r).
Proof.
  intros LS L KN T O Bm Bq.
  assert (U: nlist_forall2 (fun u a => back_program u = OK a)
              (ncons Bridge.AllocModelC.prog (nbase q)) (ncons tm (nbase tq))).
  { apply ncons_forall2; [exact Bm|]. apply nbase_forall2. exact Bq. }
  assert (LL: link_list (ncons Bridge.AllocModelC.prog (nbase q)) = Some p).
  { rewrite link_list_two. exact L. }
  destruct (back_separate_list _ _ p U LL) as (tp & LT & F).
  rewrite link_list_two in LT.
  exists tp. split; [exact LT|].
  exact (Bridge.ShortPath.terminates_behaves_unique _ t r
    (Bridge.BackendCertificateSemantics.lean_forward_simulation_preserves_termination _ _
       (Bridge.BackendCertificateSemantics.lean_forward_simulation_of_compcert _ _ F) t r
       (Bridge.BackendCertificateSemantics.lean_forward_simulation_preserves_termination _ _
          (Bridge.AllocLink.link_lsim_of_layout q p LS L KN) t r T))
    O (Asm.semantics_determinate tp)).
Qed.

(** THE PREMISES OTHER THAN THE COMPILATION EQUATIONS HOLD TOGETHER: [layout_separate_asm_behaves]'s
    premises before K56 and K58 hold at [q = export_simpl] (SimplLocals' output of
    [AllocLink.export_named]), its link [p] with the model ([AllocLink.simpl_link_exists]), the
    trace [E0] and the value 7: K52 ([AllocInject.export_simpl_layout_sim_holds]), AllocRoute.v's
    [export_simpl_kt_none] and [export_simpl_terminates_K]; [E0] is an output trace.  No
    premise. *)
Lemma layout_separate_premises_hold:
  exists q p t r,
    Bridge.AllocLink.layout_lsim q /\
    link Bridge.AllocModelC.prog q = Some p /\
    Bridge.SemK.kt_none (Bridge.AllocLink.model_kt p) (prog_defs p) = true /\
    Bridge.BackendCertificateSemantics.lean_terminates
      (Bridge.SemK.sem_K (Bridge.AllocLink.model_kt p) function_entry2 q) t r /\
    output_trace t.
Proof.
  destruct Bridge.AllocLink.simpl_link_exists as [p L].
  exists Bridge.AllocLink.export_simpl, p, E0, (Int.repr 7).
  exact (conj Bridge.AllocInject.export_simpl_layout_sim_holds
           (conj L (conj (Bridge.AllocRoute.export_simpl_kt_none p L)
                     (conj (Bridge.AllocRoute.export_simpl_terminates_K p L) I)))).
Qed.

(** THE TWO UNITS AT ASSEMBLY, NO K48: when CompCert's passes after SimplLocals compile the
    model [AllocModelC.prog] (clightgen's output, after SimplLocals) to [tm] (PREMISES K56,
    OPEN) and ccomp's Clight compiler compiles [AllocLink.export_named] (ccomp's export of
    WrapOfWrap.c at clightgen's identifiers and the model's tag of [lean_object]) to [te]
    (PREMISES K57, OPEN), [tm] and [te] link, and the linked assembly program has the behavior
    [Terminates E0 (Int.repr 7)] and no other.  [layout_separate_asm_behaves] at
    [export_simpl] and its link with the model ([AllocLink.simpl_link_exists]), with K52 there
    ([AllocInject.export_simpl_layout_sim_holds]), AllocRoute.v's [export_simpl_kt_none] and
    [export_simpl_terminates_K], and K58 there from K57 by ClightBackendSemantics.v's
    [back_of_clight] at [AllocLink.export_simpl_ok].  The two units of one link. *)
Theorem separate_link_asm_behaves (tm te: Asm.program) :
  back_program Bridge.AllocModelC.prog = OK tm ->
  Compiler.transf_clight_program Bridge.AllocLink.export_named = OK te ->
  exists tp, link tm te = Some tp /\
    program_behaves (Asm.semantics tp) (Terminates E0 (Int.repr 7)) /\
    (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates E0 (Int.repr 7)).
Proof.
  intros Bm Te.
  destruct Bridge.AllocLink.simpl_link_exists as [p L].
  exact (layout_separate_asm_behaves Bridge.AllocLink.export_simpl p E0 (Int.repr 7) tm te
    Bridge.AllocInject.export_simpl_layout_sim_holds L (Bridge.AllocRoute.export_simpl_kt_none p L)
    (Bridge.AllocRoute.export_simpl_terminates_K p L) I Bm
    (back_of_clight _ _ _ Bridge.AllocLink.export_simpl_ok Te)).
Qed.

(** AT EVERY NUMBERING OF IDENTIFIERS: [layout_separate_asm_behaves]
    with the linked assembly program renamed: at every bijection [b] of identifiers, under
    Globals.v's [ext_rename (fw b)] (PREMISES K51: CompCert's two parameters of external calls
    do not depend on the numbering of identifiers), when its other premises hold, [tm] and [tq]
    link to some [tp], and every [tp'] that is [tp] renamed by [fw b] (AsmRename.v's
    [match_asm_rn]; [AsmRename.asm_rename_match]: [asm_rename (fw b) tp] is one) has the behavior
    [Terminates (rtr (fw b) t) r] and no other ([AsmRename.asm_rename_behaves]).  Every bijection,
    unit, trace and value; K51 holds at every bijection at the semantics of
    [AllocLink.ext_rename_satisfiable]. *)
Theorem layout_separate_asm_behaves_rn (b: Frontend.Globals.bij) (q p: Clight.program)
    (t: trace) (r: int) (tm tq: Asm.program) :
  Bridge.AllocLink.layout_lsim q ->
  link Bridge.AllocModelC.prog q = Some p ->
  Bridge.SemK.kt_none (Bridge.AllocLink.model_kt p) (prog_defs p) = true ->
  Bridge.BackendCertificateSemantics.lean_terminates
    (Bridge.SemK.sem_K (Bridge.AllocLink.model_kt p) function_entry2 q) t r ->
  output_trace t ->
  back_program Bridge.AllocModelC.prog = OK tm ->
  back_program q = OK tq ->
  Frontend.Globals.ext_rename (Frontend.Globals.fw b) ->
  exists tp, link tm tq = Some tp /\
    forall tp', Bridge.AsmRename.match_asm_rn (Frontend.Globals.fw b) tp tp' ->
    program_behaves (Asm.semantics tp')
      (Terminates (Frontend.Globals.rtr (Frontend.Globals.fw b) t) r) /\
    (forall beh, program_behaves (Asm.semantics tp') beh ->
       beh = Terminates (Frontend.Globals.rtr (Frontend.Globals.fw b) t) r).
Proof.
  intros LS L KN T O Bm Bq X.
  destruct (layout_separate_asm_behaves q p t r tm tq LS L KN T O Bm Bq) as (tp & LT & Bh & _).
  exists tp. split; [exact LT|]. intros tp' M.
  exact (Bridge.AsmRename.asm_rename_behaves b tp tp' t r M X Bh O).
Qed.

(** THE TWO UNITS AT ASSEMBLY AT CCOMP'S IDENTIFIERS, NO K48: when CompCert's passes after
    SimplLocals compile the model to [tm] (PREMISES K56, OPEN) and ccomp's Clight compiler
    compiles [AllocLink.export_named] to [te] (PREMISES K57, OPEN), [tm] and [te] link to some
    [tp], and, under K51 at the bijection of the export's name table back to ccomp's
    identifiers ([Temps.sw_build AllocLink.export_back_pairs nil], the bijection of
    [AllocLink.export_named_back_check]), [tp] renamed by it ([AsmRename.asm_rename]) has the
    behavior [Terminates E0 (Int.repr 7)] and no other.  [layout_separate_asm_behaves_rn] at
    that bijection and at [separate_link_asm_behaves]'s unit, trace and value.  The two units of
    one link, renamed. *)
Theorem separate_link_asm_behaves_ccomp (tm te: Asm.program) :
  back_program Bridge.AllocModelC.prog = OK tm ->
  Compiler.transf_clight_program Bridge.AllocLink.export_named = OK te ->
  Frontend.Globals.ext_rename
    (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) ->
  exists tp, link tm te = Some tp /\
    program_behaves (Asm.semantics (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) tp))
      (Terminates E0 (Int.repr 7)) /\
    (forall beh, program_behaves (Asm.semantics (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) tp)) beh ->
       beh = Terminates E0 (Int.repr 7)).
Proof.
  intros Bm Te.
  (* The name table as a variable [m]: no conversion below computes [Temps.sw_build]. *)
  generalize Bridge.AllocLink.export_back_pairs as m. intros m X.
  destruct Bridge.AllocLink.simpl_link_exists as [p L].
  destruct (layout_separate_asm_behaves_rn
    (Frontend.Globals.sw_bij (Frontend.Temps.sw_build m nil))
    Bridge.AllocLink.export_simpl p E0 (Int.repr 7) tm te
    Bridge.AllocInject.export_simpl_layout_sim_holds L (Bridge.AllocRoute.export_simpl_kt_none p L)
    (Bridge.AllocRoute.export_simpl_terminates_K p L) I Bm
    (back_of_clight _ _ _ Bridge.AllocLink.export_simpl_ok Te) X) as (tp & LT & H).
  exists tp. split; [exact LT|].
  exact (H (Bridge.AsmRename.asm_rename (Frontend.Temps.sw_app (Frontend.Temps.sw_build m nil)) tp)
    (Bridge.AsmRename.asm_rename_match (Frontend.Temps.sw_app (Frontend.Temps.sw_build m nil)) tp)).
Qed.

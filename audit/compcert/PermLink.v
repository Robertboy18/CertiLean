(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The linked assembly program of [AsmRenameLink.ccomp_link_asm] has its behavior
    (the permutation step of the assembly route at ccomp's assembly)

  [AsmRenameLink.ccomp_link_asm] gives, under K56, K57, K60 (OPEN) and K51 (SATISFIABLE), a link [tp'] of
  the model's assembly renamed by [G] with ccomp's assembly of the export, and a program
  [asm_rename G tp] with the behavior [Terminates E0 (Int.repr 7)] and no other, such that [tp']
  is [asm_rename G tp] up to the order of its definitions ([AsmRenameLink.perm_defs]); the
  behavior of [tp'] itself was not proved there.
  - [ccomp_link_asm_behaves]: with the extra premise [EXT : extcall_zero_delta] (PermExt.v),
    [tp'] itself has the behavior [Terminates E0 (Int.repr 7)] and no other.
  - [perm_terminates]: every two assembly programs [tp'] and [q] with [perm_defs tp' q], no name
    defined twice in [tp'], and [EXT]: when [q] terminates with a trace [t] that is an output
    trace and a result [r], [Terminates t r] is a behavior of [tp'] and its only one.  The proof:
    PermAsm.v's [perm_asm_sim] from [q] to [tp'] carries the run over ([fsim_terminates]), and
    [tp'] is determinate (CompCert's [Asm.semantics_determinate]), so
    DeterminateTermination.v's [terminates_unique] gives no other behavior.
  - [fsim_terminates]: a forward simulation carries a terminating behavior over (by CompCert's
    [simulation_star]; Behaviors.v's [forward_simulation_behavior_improves] is not used, since it
    needs [ClassicalEpsilon.constructive_indefinite_description], which the trusted list does
    not accept).
  - [link_norepet]: a link of two programs defines no name twice.
  [EXT] is OPEN at CompCert's [external_call] (PermExt.v's [extcall_zero_delta_of_over] reduces it
  to [ext_zero_over external_functions_sem inline_assembly_sem]; [ext_zero_satisfiable] shows only
  that this per-family condition is satisfiable, at two other families: its instance at CompCert's
  two families stays open). Neither theorem is on a release route.
  Both theorems use Events.v's axioms [external_functions_properties] and
  [inline_assembly_properties] (through [Asm.semantics_determinate] and
  [external_call_spec]); they are corollaries of
  - [perm_terminates_prog]: [perm_terminates] with [EXT] replaced by PermProg.v's [ext_ok tp']
    (Events.v's properties and [ext_zero] at the external functions of [tp'] that are not
    [ef_safe] only: [EF_external], [EF_inline_asm], unknown builtins); [tp'] is
    determinate by PermProg.v's [asm_determinate_prog]; EVERY two programs, no axiom of Events.v;
  - [ccomp_link_asm_behaves_prog]: ONE PROGRAM, under [AsmRenameLink.ccomp_link_asm]'s premises
    only, with Events.v's two axioms from its pass proofs: the link [tp'] exists, and when
    [ext_ok tp'] holds it has the behavior [Terminates E0 (Int.repr 7)] and no other. [ext_ok tp']
    is OPEN ([tp'] has [EF_external]s); PermProg.v's [prog_safe_ok] discharges it at every program
    whose external functions are all [ef_safe]: no [EF_external], [EF_inline_asm], or [EF_builtin]
    or [EF_runtime] that [lookup_builtin_function] does not know; [ex1_ok] at one.
  K61: [ccomp_link_asm_behaves_names] (ONE PROGRAM) is [ccomp_link_asm_behaves_prog]
  with [ext_ok tp'] replaced by the premises of PermPass.v's [ccomp_link_ext_ok] that Events.v's
  [external_functions_properties] does not give: [ext_zero] of [external_functions_sem] at the 37
  names [ccomp_names37] (OPEN) and [builtins_in ccomp_names37] at [tm] and at [ta] (OPEN).
  [wrapof_row_builtins_in] (ONE PROGRAM) proves that check at [ta] for [Endpoint_WrapOf.RowC], the
  compiler at ccomp-cert's recorded oracles, not for CompCert's own; at [tm]: AllocRowC.v. *)

From Stdlib Require Import Permutation.
From compcert Require Import Coqlib Maps Errors AST Integers Globalenvs Linking Events Smallstep Behaviors.
From compcert Require Asm Compiler.
Require Frontend.Globals Frontend.Temps.
Require HelperExports.ExportWrapOfWrap.
Require Bridge.AllocModelC Bridge.AllocLink Bridge.ClightBackendSemantics Bridge.AsmRename.
Require Bridge.AsmRenameLink Bridge.DeterminateTermination.
Require Import Bridge.PermDefs Bridge.PermExt Bridge.PermAsm Bridge.PermProg.

Local Transparent Linker_prog Linker_def Linker_fundef Linker_vardef Linker_varinit Linker_unit.

(** A link of two assembly programs defines no name twice. *)
Lemma link_norepet (p1 p2 p : Asm.program) : link p1 p2 = Some p -> list_norepet (prog_defs_names p).
Proof.
  intros L. change (link p1 p2) with (link_prog p1 p2) in L.
  destruct (link_prog_inv p1 p2 p L) as (_ & _ & ->).
  unfold prog_defs_names; cbn [prog_defs]. exact (PTree.elements_keys_norepet _).
Qed.

(** A forward simulation carries a terminating behavior over. *)
Lemma fsim_terminates (L1 L2 : semantics) t r :
  forward_simulation L1 L2 -> program_behaves L1 (Terminates t r) -> program_behaves L2 (Terminates t r).
Proof.
  intros [index order ms S] B. inv B.
  match goal with Hb : state_behaves _ _ _ |- _ => inv Hb end.
  match goal with I1 : initial_state _ ?s1, St : star _ _ ?s1 _ ?s1' |- _ =>
    assert (A : exists i s2, initial_state L2 s2 /\ ms i s1 s2)
      by (eapply (fsim_match_initial_states S); eassumption);
    destruct A as (i & s2 & I2 & M);
    assert (A : exists i' s2', Star L2 s2 t s2' /\ ms i' s1' s2')
      by (eapply (simulation_star S); eassumption);
    destruct A as (i' & s2' & St2 & M')
  end.
  apply program_runs with s2; [exact I2|].
  apply state_terminates with s2'; [exact St2|].
  eapply (fsim_match_final_states S); eassumption.
Qed.

(** EVERY TWO PROGRAMS: two assembly programs that are each other up to the order of their
    definitions, the first with no name defined twice and [ext_ok] (PermProg.v): when the second
    terminates with an output trace, so does the first, and that is its only behavior. *)
Theorem perm_terminates_prog (tp' q : Asm.program) t r :
  Bridge.AsmRenameLink.perm_defs tp' q -> list_norepet (prog_defs_names tp') -> ext_ok tp' ->
  program_behaves (Asm.semantics q) (Terminates t r) -> output_trace t ->
  program_behaves (Asm.semantics tp') (Terminates t r) /\
  (forall beh, program_behaves (Asm.semantics tp') beh -> beh = Terminates t r).
Proof.
  intros P N EO B0 O. destruct P as [PD PP PM].
  assert (NQ : list_norepet (prog_defs_names q)).
  { unfold prog_defs_names.
    apply (norepet_perm (map fst (prog_defs tp'))); [apply Permutation_map; exact PD | exact N]. }
  assert (F : forward_simulation (Asm.semantics q) (Asm.semantics tp')).
  { apply perm_asm_sim_prog; [apply Permutation_sym; exact PD | symmetry; exact PP | symmetry; exact PM
                             | exact NQ | intros ef IN; exact (proj2 (ext_ok_all _ EO ef (prog_efs_perm _ _ PD ef IN)))]. }
  pose proof (fsim_terminates _ _ _ _ F B0) as B.
  exact (conj B (Bridge.DeterminateTermination.terminates_unique _
    (asm_determinate_prog tp' (fun ef IN => proj1 (ext_ok_all _ EO ef IN))) t r B O)).
Qed.

(** Two assembly programs that are each other up to the order of their definitions: when one
    terminates with an output trace, so does the other, and that is its only behavior
    ([perm_terminates_prog] at Events.v's [external_call_spec], which uses Events.v's axioms). *)
Theorem perm_terminates (tp' q : Asm.program) t r :
  Bridge.AsmRenameLink.perm_defs tp' q -> list_norepet (prog_defs_names tp') -> extcall_zero_delta ->
  program_behaves (Asm.semantics q) (Terminates t r) -> output_trace t ->
  program_behaves (Asm.semantics tp') (Terminates t r) /\
  (forall beh, program_behaves (Asm.semantics tp') beh -> beh = Terminates t r).
Proof.
  intros P N EXT. exact (perm_terminates_prog tp' q t r P N (fun ef _ _ => conj (external_call_spec ef) (EXT ef))).
Qed.

(** ONE PROGRAM, CCOMP'S ASSEMBLY OF THE EXPORT: under the premises of
    [AsmRenameLink.ccomp_link_asm] (K56, K57 and K60 OPEN, K51 SATISFIABLE) only: every assembly
    program [ta] that ccomp's Clight compiler gives from [ExportWrapOfWrap.prog] links with the
    model's assembly [tm] renamed by [G] to a program [tp'], and when [tp'] has [ext_ok]
    (PermProg.v; OPEN at [tp']) it has the behavior [Terminates E0 (Int.repr 7)] and no other. *)
Theorem ccomp_link_asm_behaves_prog (tm te : Asm.program) :
  Bridge.ClightBackendSemantics.back_program Bridge.AllocModelC.prog = OK tm ->
  Compiler.transf_clight_program Bridge.AllocLink.export_named = OK te ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog =
    OK (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) te) ->
  Frontend.Globals.ext_rename
    (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) ->
  forall ta, Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK ta ->
  exists tp', link (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) tm) ta = Some tp' /\
    (ext_ok tp' ->
     program_behaves (Asm.semantics tp') (Terminates E0 (Int.repr 7)) /\
     (forall beh, program_behaves (Asm.semantics tp') beh -> beh = Terminates E0 (Int.repr 7))).
Proof.
  intros Bm Te Ta X ta Ta'.
  destruct (Bridge.AsmRenameLink.ccomp_link_asm tm te Bm Te Ta X ta Ta') as (tp & tp' & L & P & Bh & _).
  exists tp'. split; [exact L|].
  intros EO. exact (perm_terminates_prog _ _ _ _ P (link_norepet _ _ _ L) EO Bh I).
Qed.

(** ONE PROGRAM, CCOMP'S ASSEMBLY OF THE EXPORT: under the premises of
    [AsmRenameLink.ccomp_link_asm] (K56, K57 and K60 OPEN, K51 SATISFIABLE) and [EXT]: every assembly
    program [ta] that ccomp's Clight compiler gives from [ExportWrapOfWrap.prog] links with the
    model's assembly [tm] renamed by [G] to a program [tp'] with the behavior
    [Terminates E0 (Int.repr 7)] and no other ([ccomp_link_asm_behaves_prog] at Events.v's
    [external_call_spec], which uses Events.v's axioms). *)
Theorem ccomp_link_asm_behaves (tm te : Asm.program) :
  Bridge.ClightBackendSemantics.back_program Bridge.AllocModelC.prog = OK tm ->
  Compiler.transf_clight_program Bridge.AllocLink.export_named = OK te ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog =
    OK (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) te) ->
  Frontend.Globals.ext_rename
    (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) ->
  extcall_zero_delta ->
  forall ta, Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK ta ->
  exists tp', link (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) tm) ta = Some tp' /\
    program_behaves (Asm.semantics tp') (Terminates E0 (Int.repr 7)) /\
    (forall beh, program_behaves (Asm.semantics tp') beh -> beh = Terminates E0 (Int.repr 7)).
Proof.
  intros Bm Te Ta X EXT ta Ta'.
  destruct (ccomp_link_asm_behaves_prog tm te Bm Te Ta X ta Ta') as (tp' & L & B).
  exists tp'. split; [exact L|]. apply B. intros ef _ _. exact (conj (external_call_spec ef) (EXT ef)).
Qed.

Require Bridge.PermPass.

(** ONE PROGRAM, CCOMP'S ASSEMBLY OF THE EXPORT (K61): under the premises of
    [AsmRenameLink.ccomp_link_asm] (K56, K57 and K60 OPEN, K51 SATISFIABLE), [ext_zero] of
    [external_functions_sem] at the 37 names [PermPass.ccomp_names37] (OPEN, K62's kind) and
    [PermPass.builtins_in ccomp_names37] at [tm] and at [ta] (OPEN: two computations once [tm] and
    [ta] are known): every assembly program [ta] that ccomp's Clight compiler gives from
    [ExportWrapOfWrap.prog] links with the model's assembly [tm] renamed by [G] to a program [tp']
    with the behavior [Terminates E0 (Int.repr 7)] and no other ([ccomp_link_asm_behaves_prog] at
    PermPass.v's [ccomp_link_ext_ok]; [extcall_properties] at the 37 names by Events.v's axiom
    [external_functions_properties]). *)
Theorem ccomp_link_asm_behaves_names (tm te : Asm.program) :
  Bridge.ClightBackendSemantics.back_program Bridge.AllocModelC.prog = OK tm ->
  Compiler.transf_clight_program Bridge.AllocLink.export_named = OK te ->
  Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog =
    OK (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) te) ->
  Frontend.Globals.ext_rename
    (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) ->
  (forall name sg, In name Bridge.PermPass.ccomp_names37 -> ext_zero (external_functions_sem name sg)) ->
  forall ta, Compiler.transf_clight_program HelperExports.ExportWrapOfWrap.prog = OK ta ->
  Bridge.PermPass.builtins_in Bridge.PermPass.ccomp_names37 tm = true ->
  Bridge.PermPass.builtins_in Bridge.PermPass.ccomp_names37 ta = true ->
  exists tp', link (Bridge.AsmRename.asm_rename
      (Frontend.Temps.sw_app (Frontend.Temps.sw_build Bridge.AllocLink.export_back_pairs nil)) tm) ta = Some tp' /\
    program_behaves (Asm.semantics tp') (Terminates E0 (Int.repr 7)) /\
    (forall beh, program_behaves (Asm.semantics tp') beh -> beh = Terminates E0 (Int.repr 7)).
Proof.
  intros Bm Te Ta X Z ta Ta' Cm Ca.
  destruct (ccomp_link_asm_behaves_prog tm te Bm Te Ta X ta Ta') as (tp' & L & B).
  exists tp'. split; [exact L|]. apply B.
  apply (Bridge.PermPass.ccomp_link_ext_ok tm ta tp' Bm Ta' L Cm Ca).
  intros name sg N. exact (conj (external_functions_properties name sg) (Z name sg N)).
Qed.

From LeanCodegenParams Require Endpoint_WrapOf RowVal_WrapOf.
Require Bridge.WrapOfRowC.

(** ONE PROGRAM AT CCOMP-CERT'S RECORDED ORACLES (K61 (1) at [ta]:
    a checked bound on actual [regalloc] output): [Endpoint_WrapOf.RowC] is CompCert 3.18's
    compiler as a functor (certify's CompCertP7.Make) at the answers that ccomp-cert's OCaml oracles
    gave when it compiled WrapOfWrap.c, [regalloc]'s and [enumerate_aux]'s among them
    (params/rows/OraclesLTL_WrapOf.v). Every [ta] that it gives from [ExportWrapOfWrap.prog] passes
    [builtins_in ccomp_names37]: the one it gives is [RowVal_WrapOf.asm13] (WrapOfRowC.v's
    [e30_at_rowC], which also shows the premise satisfiable), and the check is a [vm_compute] at it.
    That is [ccomp_link_asm_behaves_names]'s premise at [ta] for that compiler, not for CompCert's
    own: no theorem shows that [Compiler.transf_clight_program] at CompCert's Parameters gives
    [asm13] (Endpoint_WrapOf.v's [bridge_equation] is a definition that no theorem proves), and
    [tm] (the allocator model's assembly) has its own row in AllocRowC.v. *)
Theorem wrapof_row_builtins_in (ta : Asm.program) :
  LeanCodegenParams.Endpoint_WrapOf.RowC.Compiler.transf_clight_program
    HelperExports.ExportWrapOfWrap.prog = OK ta ->
  Bridge.PermPass.builtins_in Bridge.PermPass.ccomp_names37 ta = true.
Proof.
  intro E. rewrite Bridge.WrapOfRowC.e30_at_rowC in E. injection E; intro H; subst ta.
  vm_compute. reflexivity.
Qed.

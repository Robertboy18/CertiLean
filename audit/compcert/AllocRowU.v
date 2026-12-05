(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The link's two units at ONE recorded row of CompCert

  ONE PROGRAM, the link of the allocator model with ccomp's export of WrapOfWrap.c, at ONE
  COMPILER: [Endpoint_LinkModel.RowC], certify's [CompCertP7.Make] (CompCert 3.18's compiler as a
  functor) at the row LinkModel, whose Parameters are the answers that ccomp-cert's OCaml oracles
  gave when a recording ccomp (compose/link-row.sh: compose/alloc-row.sh's tree, numbering
  identifiers canonically as clightgen does) compiled the two units, alloc_model.c and
  WrapOfWrap.c: one record, the union of the two compilations' records (record-params.py refuses
  two answers at one key).  The row LinkExport is the same instance ([Endpoint_LinkExport]'s Row
  and RowAB are module aliases of [Endpoint_LinkModel]'s), with the program
  [AllocLink.export_named]; [BackRowLink] is clightback.py gen-at at that instance.
  - [rowu_model_compiled]: the instance compiles the recording ccomp's export of alloc_model.c
    ([LinkModelWrap.prog]) to [RowVal_LinkModel.asm13], and its SimplLocals sends that export to
    [AllocModelC.prog] (clightgen's output); [rowu_export_compiled]: it compiles
    [AllocLink.export_named] to [RowVal_LinkExport.asm13].  Computed, no premise.
  - [rowu_link_asm_behaves]: under [Archi.win64 = false] and [Compopts.debug tt = false] (CompCert's
    two Parameters that the instance's proofs read, E33's boundary: ccomp's x86_64 Linux extraction
    without -g binds both), the two assembly programs link to some [tp], and [Asm.semantics tp]
    (CompCert's own Asm) has the behavior [Terminates E0 (Int.repr 7)] and no other.  CompCert's
    separate compilation ([Linking.link_list_compose_passes]) at the instance's passes after
    SimplLocals ([BackRowLink.CB.Clight_back_passes], each pass with its [TransfLink]), then
    AllocSep.v's tail: [AllocLink.link_lsim_of_layout] at [export_simpl]
    ([AllocInject.export_simpl_layout_sim_holds], AllocRoute.v's [export_simpl_kt_none] and
    [export_simpl_terminates_K]) and ShortPath.v's [terminates_behaves_unique].  It takes neither
    K56 nor K57 (CompCert's own compiler at the two units, OPEN: Allocation's solver is sealed):
    the compilation equations are the instance's, computed.
  - [rowu_builtins_in]: both assembly programs pass [PermPass.builtins_in ccomp_names37] (K61 (1)
    at this compiler's [tm] and [ta], a [vm_compute]).
  - [printed_link_asm_behaves]: the two theorems above in the
    form whose premises name the units' assembly programs [tm] and [ta], [tm = RowVal_LinkModel.asm13]
    and [ta = RowVal_LinkExport.asm13], in place of K56 and K57 (equations at CompCert's own
    compiler).  These are the facts of the run that link-row.sh step 4 checks as compose's artifact
    step checks its rows (audit/bridge/certify/artifact.sh): ccomp-cert's .s of alloc_model.c, and
    of WrapOfWrap.c, is byte for byte that [asm13] printed as ccomp prints its own result.
    [printed_link_premises_sat]: the premises hold (at [asm13] itself, [eq_refl]).
  Not covered: CompCert's own compiler (no theorem says that [Compiler.transf_clight_program] at
  CompCert's Parameters gives these programs; Endpoint_LinkModel.v's [bridge_equation] is a
  definition that no theorem proves); ccomp's own assembly files, which link-row.sh compares
  with the recording compilations' (.s equal but line 2) and, in step 4, with [asm13] printed:
  checks outside Rocq, whose printer (CompCert's PrintAsm) and the assembler are trusted as at
  compose's release rows. *)
From compcert Require Import Coqlib Errors AST Linking Integers Values Events Smallstep Behaviors.
From compcert Require Import Ctypes Clight.
From compcert Require Asm Archi Compopts SimplLocals.
From LeanCodegenParams Require Endpoint_LinkModel Endpoint_LinkExport RowVal_LinkModel RowVal_LinkExport.
From LeanCodegenParams Require Row1_LinkModel RowCClight_LinkModel RowCClight_LinkExport.
From LeanCodegenParams Require BackRowLink LinkModelWrap LinkExportWrap.
Require Bridge.AllocModelC Bridge.AllocLink Bridge.AllocInject Bridge.AllocRoute Bridge.AllocSep.
Require Bridge.BackendCertificateSemantics Bridge.ShortPath Bridge.PermPass.

Module BR := BackRowLink.BackRowLink.

(** The model's SimplLocals output at the row is [AllocModelC.prog], proof field
    [prog_comp_env_eq] included (by [vm_compute]). *)
Lemma rowu_model_simpl_out : Row1_LinkModel.simpl_locals_out = Bridge.AllocModelC.prog.
Proof. vm_compute. reflexivity. Qed.

Theorem rowu_model_compiled :
  Endpoint_LinkModel.RowC.Compiler.transf_clight_program LinkModelWrap.prog = OK RowVal_LinkModel.asm13 /\
  Endpoint_LinkModel.RowC.C1.SimplLocals.transf_program LinkModelWrap.prog = OK Bridge.AllocModelC.prog.
Proof.
  split; [exact RowCClight_LinkModel.clight_asm_eq|].
  rewrite <- rowu_model_simpl_out. exact RowCClight_LinkModel.simpl_locals_C.
Qed.

Theorem rowu_export_compiled :
  Endpoint_LinkModel.RowC.Compiler.transf_clight_program Bridge.AllocLink.export_named =
    OK RowVal_LinkExport.asm13.
Proof. exact RowCClight_LinkExport.clight_asm_eq. Qed.

Theorem rowu_link_asm_behaves :
  Archi.win64 = false -> Compopts.debug tt = false ->
  exists tp, link RowVal_LinkModel.asm13 RowVal_LinkExport.asm13 = Some tp /\
    program_behaves (Asm.semantics tp) (Terminates E0 (Int.repr 7)) /\
    (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates E0 (Int.repr 7)).
Proof.
  intros W D.
  assert (W': Archi.win64 = BR.PARAMS.win64) by exact W.
  assert (D': Compopts.debug tt = BR.PARAMS.debug tt) by (rewrite D; reflexivity).
  destruct rowu_model_compiled as [Em Sm].
  assert (Se: BR.M.C1.SimplLocals.transf_program Bridge.AllocLink.export_named = OK Bridge.AllocLink.export_simpl).
  { rewrite (BR.simpl_locals_eq D'). exact Bridge.AllocLink.export_simpl_ok. }
  pose proof (BR.CB.transf_clight_back_match _ _ _ Em Sm) as Pm.
  pose proof (BR.CB.transf_clight_back_match _ _ _ rowu_export_compiled Se) as Pe.
  destruct Bridge.AllocLink.simpl_link_exists as [p L].
  assert (LL: link_list (ncons Bridge.AllocModelC.prog (nbase Bridge.AllocLink.export_simpl)) = Some p).
  { rewrite Bridge.AllocSep.link_list_two. exact L. }
  assert (U: nlist_forall2 (pass_match (compose_passes BR.CB.Clight_back_passes))
               (ncons Bridge.AllocModelC.prog (nbase Bridge.AllocLink.export_simpl))
               (ncons RowVal_LinkModel.asm13 (nbase RowVal_LinkExport.asm13))).
  { apply ncons_forall2; [exact Pm|]. apply nbase_forall2. exact Pe. }
  assert (exists tp, link_list (ncons RowVal_LinkModel.asm13 (nbase RowVal_LinkExport.asm13)) = Some tp /\
            pass_match (compose_passes BR.CB.Clight_back_passes) p tp) as (tp & LT & MT).
  { eapply link_list_compose_passes; eauto. }
  rewrite Bridge.AllocSep.link_list_two in LT.
  pose proof (compose_forward_simulations (BR.CB.clight_back_preservation p tp MT)
                (BR.AB.forward_of_step (BR.AB.asm_step_eq W') tp)) as F.
  exists tp. split; [exact LT|].
  exact (Bridge.ShortPath.terminates_behaves_unique _ E0 (Int.repr 7)
    (Bridge.BackendCertificateSemantics.lean_forward_simulation_preserves_termination _ _
       (Bridge.BackendCertificateSemantics.lean_forward_simulation_of_compcert _ _ F) E0 (Int.repr 7)
       (Bridge.BackendCertificateSemantics.lean_forward_simulation_preserves_termination _ _
          (Bridge.AllocLink.link_lsim_of_layout Bridge.AllocLink.export_simpl p
             Bridge.AllocInject.export_simpl_layout_sim_holds L (Bridge.AllocRoute.export_simpl_kt_none p L))
          E0 (Int.repr 7) (Bridge.AllocRoute.export_simpl_terminates_K p L)))
    I (Asm.semantics_determinate tp)).
Qed.

Theorem rowu_builtins_in :
  Bridge.PermPass.builtins_in Bridge.PermPass.ccomp_names37 RowVal_LinkModel.asm13 = true /\
  Bridge.PermPass.builtins_in Bridge.PermPass.ccomp_names37 RowVal_LinkExport.asm13 = true.
Proof. split; vm_compute; reflexivity. Qed.

(** ONE PROGRAM, THE PRINTED ASSEMBLY (in place of K56 and K57): for the
    model's assembly program [tm] and the export's [ta], when [tm] is [RowVal_LinkModel.asm13] and
    [ta] is [RowVal_LinkExport.asm13] (the facts that compose/link-row.sh step 4 checks of the run:
    the pinned ccomp-cert's .s of alloc_model.c, and of WrapOfWrap.c, is byte for byte that program
    printed as ccomp prints its own result; certify/artifact.sh at the rows LinkModel and
    LinkExport), both pass [PermPass.builtins_in ccomp_names37] (K61 (1)), they link to some [tp],
    and [Asm.semantics tp] has the behavior [Terminates E0 (Int.repr 7)] and no other, under
    [Archi.win64 = false] and [Compopts.debug tt = false] (E33, the two CompCert Parameters that the
    instance's proofs read).  That is the conclusion of AllocSep.v's [separate_link_asm_behaves] with
    its premises K56 (CompCert's own passes after SimplLocals give [tm] from [AllocModelC.prog]) and
    K57 (CompCert's own Clight compiler gives [ta] from [AllocLink.export_named]) replaced by these
    two equations and E33's two, plus [builtins_in] at both: [rowu_builtins_in] and
    [rowu_link_asm_behaves]. *)
Theorem printed_link_asm_behaves (tm ta : Asm.program) :
  tm = RowVal_LinkModel.asm13 -> ta = RowVal_LinkExport.asm13 ->
  Archi.win64 = false -> Compopts.debug tt = false ->
  Bridge.PermPass.builtins_in Bridge.PermPass.ccomp_names37 tm = true /\
  Bridge.PermPass.builtins_in Bridge.PermPass.ccomp_names37 ta = true /\
  exists tp, link tm ta = Some tp /\
    program_behaves (Asm.semantics tp) (Terminates E0 (Int.repr 7)) /\
    (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates E0 (Int.repr 7)).
Proof.
  intros -> -> W D.
  destruct rowu_builtins_in as [Bm Ba].
  exact (conj Bm (conj Ba (rowu_link_asm_behaves W D))).
Qed.

(** The two premises of [printed_link_asm_behaves] that name [tm] and [ta] are satisfiable: at
    [tm := RowVal_LinkModel.asm13] and [ta := RowVal_LinkExport.asm13] ([eq_refl]); there the
    theorem is [rowu_builtins_in] with [rowu_link_asm_behaves]. *)
Lemma printed_link_premises_sat :
  exists tm ta : Asm.program, tm = RowVal_LinkModel.asm13 /\ ta = RowVal_LinkExport.asm13.
Proof. exists RowVal_LinkModel.asm13, RowVal_LinkExport.asm13. split; reflexivity. Qed.

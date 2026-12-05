(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** * The link of the allocator model at assembly, without K48

  AllocRoute.v's [export_simpl_link_terminates] (no premise) gives a run of trace [E0] to the
  value 7 of [Clight.semantics2 p] at every link [p] of the model
  ([AllocModelC.prog], clightgen's output of audit/runtime/alloc-model/alloc_model.c) with
  [export_simpl] (SimplLocals' output of [AllocLink.export_named]).  Both are programs after
  SimplLocals: clightgen runs SimplExpr and SimplLocals (export/ExportDriver.ml), and
  [export_simpl] is [SimplLocals.transf_program export_named] ([AllocLink.export_simpl_ok]).
  So the passes of CompCert's Clight compiler that apply to the link are those after
  SimplLocals, from Cshmgen on, and no hypothesis that the link is a SimplLocals output is
  needed.  (There is none in general: at [Compopts.debug tt = true] SimplLocals puts a debug
  builtin in front of the body of every function with a parameter, and the model's
  [mi_malloc] and [lean_alloc_small_object_core] have a parameter and no such builtin, so the
  link is SimplLocals' output of no program at that value.)
  Those passes are ClightBackendSemantics.v's (one statement of CompCert's
  backend, whose [back_correct] is their instance at a SimplLocals output): [back_program]
  (CompCert 3.18's [Cshmgen.transl_program], [Cminorgen.transl_program] and
  [Compiler.transf_cminor_program]), [back_of_clight], [back_passes] and [match_back] (the passes
  in relational style), [back_program_match], [match_back_correct] and [back_program_correct]
  (every program: [back_program p2 = OK tp] gives CompCert's forward simulation from
  [Clight.semantics2 p2] to [Asm.semantics tp]).
  - [link_asm_behaves]: at every link [p] of the model with [export_simpl] and every [tp] with
    [back_program p = OK tp], [Asm.semantics tp] has the behavior [Terminates E0 (Int.repr 7)]
    and no other: AllocRoute.v's [export_simpl_link_terminates] carried through
    [back_program_correct] ([lean_forward_simulation_preserves_termination]), then ShortPath.v's
    [terminates_behaves_unique] at [Asm.semantics_determinate].
  Its one premise is the compilation equation [back_program p = OK tp] (PREMISES K55), OPEN for
  K15's reason: Allocation's solver is sealed, so no Rocq proof computes CompCert's output.
  K48 and K38: no theorem of this file takes [alloc_ctor_externals_on external_functions_sem]
  (K48) or [alloc_ctor_externals external_functions_sem] (K38); in the link the model's three
  functions are internal and their contracts inject (AllocRoute.v's [model_kt_k_inject]).  The
  scope is the one link of the model with [export_simpl] (clightgen's identifiers), compiled as
  one Clight program; AllocSep.v compiles its two units separately; ccomp's export [E2] is not
  covered. *)
From compcert Require Import Coqlib Errors AST Linking Integers Values Events Smallstep Behaviors.
From compcert Require Import Ctypes Clight.
From compcert Require Asm.
Require Bridge.AllocModelC Bridge.AllocLink Bridge.AllocRoute.
Require Bridge.BackendCertificateSemantics Bridge.ShortPath.
Require Import Bridge.ClightBackendSemantics.

(** THE LINK AT ASSEMBLY, NO K48: at every link [p] of the model with [export_simpl] (one
    exists, [AllocLink.simpl_link_exists], computed) and every assembly program [tp] that
    CompCert's passes from Cshmgen on give from [p] ([back_program p = OK tp], PREMISES K55,
    OPEN), [Asm.semantics tp] has the behavior [Terminates E0 (Int.repr 7)] and no other.
    AllocRoute.v's [export_simpl_link_terminates] (no premise) through [back_program_correct],
    and ShortPath.v's [terminates_behaves_unique] at [Asm.semantics_determinate].  One link,
    compiled as one Clight program. *)
Theorem link_asm_behaves (p: Clight.program) (tp: Asm.program) :
  link Bridge.AllocModelC.prog Bridge.AllocLink.export_simpl = Some p ->
  back_program p = OK tp ->
  program_behaves (Asm.semantics tp) (Terminates E0 (Int.repr 7)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh -> beh = Terminates E0 (Int.repr 7)).
Proof.
  intros L B.
  exact (Bridge.ShortPath.terminates_behaves_unique _ E0 (Int.repr 7)
    (Bridge.BackendCertificateSemantics.lean_forward_simulation_preserves_termination _ _
       (Bridge.BackendCertificateSemantics.lean_forward_simulation_of_compcert _ _
          (back_program_correct p tp B))
       E0 (Int.repr 7) (Bridge.AllocRoute.export_simpl_link_terminates p L))
    I (Asm.semantics_determinate tp)).
Qed.

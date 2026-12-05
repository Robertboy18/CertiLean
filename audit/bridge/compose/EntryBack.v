(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * The certify entries at assembly through CompCert's backend after SimplLocals

    FrontendEntry.entry_compiled's link 1 with CompCert's Clight compiler split at SimplLocals'
    output: FrontendEntry.entry_export_behaves at the empty table and the runtime [no_runtime]
    (the five Rocq checks of an entry with no external function), CompCert 3.18's SimplLocals
    ([ClightBackendSemantics.simpl_correct]) and a forward simulation from [Clight.semantics2] of
    SimplLocals' output to [Asm.semantics] of the assembly program, with CompCert's determinacy of
    Asm ([Asm.semantics_determinate]).
    - [entry_back_behaves]: at every such simulation.  BackAsm_<M>.v's [<tag>_back_nv] gives one at
      each certify row under the hypotheses [Archi.win64 = false] and [Compopts.debug tt = false]
      (the row's recorded flags, assumed there): to Make(Row)'s assembly program
      [RowVal_<M>.asm13].  It gives neither the row's Box nor K59.
    - [entry_back_asm_behaves]: at CompCert 3.18's own passes after SimplLocals,
      [ClightBackendSemantics.back_program E2 = OK tp] (PREMISES K59:
      [back_program_correct], the passes' relational certificates and the composition of their
      semantic preservation theorems).
      At SimplLocals' output that premise is ccomp's equation [Compiler.transf_clight_program E =
      OK tp] (PREMISES R2), both ways: [ClightBackendSemantics.back_iff_clight] (from R2 to K59
      [back_of_clight] there).  K59 at a row is R2 at the row.
    compose/BackAsm_<M>.v (written by compose/semkrowc.py backasm-gen at every row of certify's
    table, audit/bridge/certify/entries.txt) states [entry_back_asm_behaves] at each row;
    compose/back-asm.sh compiles this file and those, and checks their Print Assumptions in fail
    mode. *)
From compcert Require Import Coqlib Errors Smallstep Behaviors.
From compcert Require Clight Asm Events Integers SimplLocals.
From LeanImport Require Lean. Require Bridge.ImportStep Bridge.EvalExpr Bridge.External.
From Bridge Require ClightBackendSemantics.
From Frontend Require Tags Globals Inject TransportCheck FrontendEntry.

(** AT ASSEMBLY AFTER SIMPLLOCALS, EVERY SIMULATION: for an entry [e] whose Lean run [Box Runs]
    holds and whose five Rocq checks hold at the Clight programs [Eall], [Ern] and [E] (no external
    function: [noext_b]), every [E2] that CompCert's SimplLocals gives from [E] and every assembly
    program [tp] with a forward simulation from [Clight.semantics2 E2] to [Asm.semantics tp]: [tp]
    terminates with the empty trace and [entry_word e], and that is its only behaviour.  Every
    entry, every four Clight programs, every assembly program, every simulation. *)
Theorem entry_back_behaves (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (Eall Ern E E2 : Clight.program)
  (mt m : list (AST.ident * AST.ident)) (tp : Asm.program) :
  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  FrontendEntry.entry_check_b e = true -> FrontendEntry.entry_chain_b e Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.noext_b Ern = true ->
  SimplLocals.transf_program E = Errors.OK E2 ->
  forward_simulation (Clight.semantics2 E2) (Asm.semantics tp) ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
   beh = Terminates Events.E0 (FrontendEntry.entry_word e)).
Proof.
  intros [Hr] EC K T N SN S F.
  exact (FrontendEntry.entry_export_behaves e Eall Ern E mt m tp nil
    (fun _ => Bridge.External.no_runtime) nil
    (fun _ _ _ _ _ _ _ _ _ X => False_ind _ X)
    (fun _ _ => Bridge.EvalExpr.box _ (fun q' E' => Hr q' E' Bridge.External.no_runtime))
    EC K T N SN (fun _ _ => Forall_nil _) (fun x (H : In x nil) => False_ind _ H)
    (fun _ _ _ _ X => False_ind _ X)
    (compose_forward_simulations (ClightBackendSemantics.simpl_correct E E2 S) F)
    (Asm.semantics_determinate tp)).
Qed.

(** AT ASSEMBLY THROUGH COMPCERT'S OWN PASSES AFTER SIMPLLOCALS: [entry_back_behaves] at every
    [tp] that CompCert 3.18's Clight compiler after SimplLocals computes from [E2]
    ([ClightBackendSemantics.back_program E2 = OK tp], PREMISES K59), whose simulation is
    [ClightBackendSemantics.back_program_correct].  No Rocq proof gives that premise at a program
    with an internal function: the passes run Allocation, whose solver is sealed (as K15 and K55).
    Every entry, every four Clight programs, every assembly program. *)
Corollary entry_back_asm_behaves (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (Eall Ern E E2 : Clight.program)
  (mt m : list (AST.ident * AST.ident)) (tp : Asm.program) :
  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  FrontendEntry.entry_check_b e = true -> FrontendEntry.entry_chain_b e Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.noext_b Ern = true ->
  SimplLocals.transf_program E = Errors.OK E2 ->
  ClightBackendSemantics.back_program E2 = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
   beh = Terminates Events.E0 (FrontendEntry.entry_word e)).
Proof.
  intros B EC K T N SN S P.
  exact (entry_back_behaves e Eall Ern E E2 mt m tp B EC K T N SN S
    (ClightBackendSemantics.back_program_correct E2 tp P)).
Qed.

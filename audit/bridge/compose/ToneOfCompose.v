(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** The composition at [toneOf] with the Lean theorem as an imported
    statement.

    compose/run.sh exports [BridgeCompose.ToneOfReturns] and
    [BridgeCompose.ToneIndex] (compose/Statement.lean) with the roots of the
    step export, into the one import universe of ImportStep.v, in Error Mode
    "Fail" with 0 skipped entries.  [BridgeCompose.ToneOfReturns] is the
    statement of [EndToEnd.ToneOf.returns] at every checked program whose
    input is the literal [BridgeEmitted.toneOfInput], with the function
    literal [BridgeEmitted.toneOfFunction]; Lean's kernel proves it from
    [returns] ([BridgeCompose.toneOfReturns]) and proves the statement of
    [returns] back from it ([BridgeCompose.returns_of_toneOfReturns]).  Only
    the statement is imported: the proof [BridgeCompose.toneOfReturns] is
    not in the export, so the Lean theorem is the premise [Box
    L.BridgeCompose_ToneOfReturns] here.

    - [tone_of_returns_of_lean]: from that premise and [program_of_lean]
      of the input of [tone_of], at every runtime [r]: [Genv.init_mem cp]
      gives a memory [m0], the symbol of [toneOf] has a block [b] at which
      [Genv.find_funct_ptr] finds [fundef_of_lean] of the imported
      [.internal toneOfFunction], Lean's [Global.initialMemory] gives [s],
      and for every imported [v : UInt8] with [ToneIndex v] there is, under
      [StrictProp.Squash], a Lean run [Es] from the call of [toneOf] on
      [[.int v.toUInt32]] from [stop] in [s] to the return of
      [.int (toneWord v)] to [stop] in some [s'], its traces are empty, and
      CompCert's [star step1] runs from the call of [toneOf] on the [Vint]
      of [v.toUInt32] from [Kstop] in [m0] to the return of the [Vint] of
      [toneWord v] to [Kstop] in a memory [m'] related to [s'] by
      [mem_match].  The Lean premise is applied at the program [tone_of]
      (the same imported constants as [tone_of_returns_lean], Initial.v:
      [Lean.eq_refl] is the input premise, by conversion), at [r], [v], the
      memory [s] and the continuation [stop] (whose [callContinuation] is
      [stop] by conversion).

    Kept: no short-path theorem is this statement, a Clight
    [star step1] run of [toneOf] itself at every [v] with [ToneIndex v],
    since [entry_runs_arguments] (ShortPath.v) gives Asm behaviours of an
    entry program and needs [Entry.Runs] at each argument list.

    The file ends with the [Print Assumptions] of its theorem and the
    [Print] of the imported statement. *)
From Stdlib Require Import ZArith List.
From compcert Require Import Coqlib Maps Errors Integers Values AST Memory Ctypes Cop Clight Globalenvs Events.
From compcert Require Smallstep.
From Stdlib Require StrictProp.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Function Bridge.Value Bridge.Memory Bridge.Program
  Bridge.EvalExpr Bridge.Offsets Bridge.Access Bridge.Scalar Bridge.Statement Bridge.Call Bridge.Layout
  Bridge.External Bridge.Emitted Bridge.KeepOpt Bridge.Initial.

Module L := Bridge.ImportStep.

Local Abbreviation CM p r := (L.LeanCodegen_CompCert_V318_Concrete_clightModel p r).
Local Abbreviation LInput p := (L.LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input p).
Local Abbreviation LCalling p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_calling (CM p r)).
Local Abbreviation LStop p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_Continuation_stop (CM p r)).
Local Abbreviation LReturning p r := (L.LeanCodegen_CompCert_V318_ClightSemantics_State_returning (CM p r)).
Local Abbreviation LInitialMemory := L.LeanCodegen_CompCert_V318_Concrete_Global_initialMemory.
Local Abbreviation LToneOfFundef :=
  (L.LeanCodegen_CompCert_V318_Clight_Fundef_internal L.BridgeEmitted_toneOfFunction).
Local Abbreviation LEntry p r := (L.LeanCodegen_CompCert_V318_Concrete_Laws_Clight1FunctionEntry p r).
Local Abbreviation LValueInt := L.LeanCodegen_CompCert_V318_Concrete_Value_int.
Local Abbreviation LToneWord := L.LeanCodegen_EndToEnd_ToneOf_toneWord.

(** [tone_of_returns_lean] (Initial.v) with its Lean premise discharged
    by the imported statement of [EndToEnd.ToneOf.returns]
    ([BridgeCompose.ToneOfReturns]) at [tone_of]. *)
Theorem tone_of_returns_of_lean r cp :
  Box L.BridgeCompose_ToneOfReturns ->
  program_of_lean (LInput tone_of) = OK cp ->
  exists m0 b s,
    Genv.init_mem cp = Some m0 /\
    Genv.find_symbol (Genv.globalenv cp) tone_of_id = Some b /\
    Genv.find_funct_ptr (Genv.globalenv cp) b = Some (fundef_of_lean LToneOfFundef) /\
    LInitialMemory (LInput tone_of) = L.Option_some_inst1 _ s /\
    forall v, Box (L.BridgeCompose_ToneIndex v) ->
      Box (StrictProp.Squash (exists Es s' m',
        Box (L.LeanCodegen_CompCert_V318_ClightSemantics_Steps (CM tone_of r) (LEntry tone_of r)
          (LCalling tone_of r LToneOfFundef
            (L.List_cons_inst1 _ (LValueInt (L.UInt8_toUInt32 v)) (L.List_nil_inst1 _)) (LStop tone_of r) s) Es
          (LReturning tone_of r (LValueInt (LToneWord v)) (LStop tone_of r) s')) /\
        (exists n, Es = empty_traces tone_of r n) /\
        Smallstep.star step1 (Clight.globalenv cp)
          (Callstate (fundef_of_lean LToneOfFundef) (Vint (uint32_of_lean (L.UInt8_toUInt32 v)) :: nil) Kstop m0) E0
          (Returnstate (Vint (uint32_of_lean (LToneWord v))) Kstop m') /\
        mem_match s' m')).
Proof.
  intros [H] P.
  destruct (tone_of_returns_lean r cp P) as (m0 & b & s & A & B & C & E & T).
  exists m0, b, s. refine (conj A (conj B (conj C (conj E _)))).
  intros v [Hv]. apply box.
  destruct (H tone_of (Lean.eq_refl _) r v Hv s (LStop tone_of r)) as [Es X].
  destruct X as [s' X].
  destruct (T v Es s' (box _ X)) as [Q].
  destruct Q as [[N (m' & St & Mm)]].
  apply StrictProp.squash.
  exists Es, s', m'. exact (conj (box _ X) (conj N (conj St Mm))).
Qed.

Print Assumptions Bridge.ToneOfCompose.tone_of_returns_of_lean.
Print L.BridgeCompose_ToneIndex.
Print L.BridgeCompose_ToneOfReturns.

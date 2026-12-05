(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* audit/bridge/certify/params/release/ReleaseMake.v: THE RELEASE THEOREM OVER MAKE(P).
   release.py's route applies
   FrontendEntry.entry_compiled, whose last hypothesis is CompCert's own compilation equation
   [Compiler.transf_clight_program E = OK tp].  No theorem links that equation to Make(P)'s
   (Make(P)'s chunks are a functor whose Parameters are its arguments, CompCert's are
   Parameters of compcert.*, and nothing in Rocq relates a functor's applications to the
   Parameters).  This file states the same release theorem at every compiler that has a
   simulation proof ([entry_compiled_by]: entry_compiled's premises, with [comp E = OK tp] in
   place of CompCert's equation), and at Make(P) for every P : Params7 with
   [Archi.win64 = P.win64] ([ReleaseMake.entry_compiled_make], AsmBridge(P).stock_correct for
   the simulation).  The link to ccomp-cert is method (i) of
   audit/bridge/certify/README.md ("The compilation equation at a row"): run-row.sh's recording
   ccomp compiles the row byte for byte as ccomp-cert does, and its record gives Make(Row)'s
   Parameters; that link is a checked script, not a Rocq theorem.
   NON-VACUITY: [entry_compiled_make_at_stock] is the functor's theorem at P = Stock, where
   [Archi.win64 = Stock.win64] is [eq_refl]; at a row, release/ReleaseRow_<M>.v's
   [<tag>_release_row] applies [entry_compiled_by] at Make(Row)'s compiler
   (Endpoint_<M>.RowAB.CA.M = Endpoint_<M>.RowC) with every hypothesis but [runs] and [W]
   discharged, the compilation equation by RowCClight_<M>.clight_asm_eq.
   params/check-c4link.sh compiles this file and checks the Print Assumptions of
   [entry_compiled_by] and [entry_compiled_make_at_stock] in fail mode, one file each. *)
From compcert Require Import Coqlib Errors Smallstep Behaviors.
From compcert Require Clight Asm Archi Events Integers.
From LeanImport Require Lean. Require Bridge.ImportStep Bridge.EvalExpr Bridge.External.
From Frontend Require Tags Globals Inject TransportCheck FrontendEntry.
From LeanCodegenParams Require Import CompilerParams.
From LeanCodegenParams Require CompCertP7 AsmBridge.

(** The release theorem at a compiler [comp] with a forward simulation for each of its outputs:
    FrontendEntry.entry_compiled's statement with [comp E = OK tp] for CompCert's equation. *)
Theorem entry_compiled_by (comp : Clight.program -> Errors.res Asm.program)
  (correct : forall p tp, comp p = Errors.OK tp ->
     forward_simulation (Clight.semantics1 p) (Asm.semantics tp))
  (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (Eall Ern E : Clight.program)
  (mt m : list (AST.ident * AST.ident)) (tp : Asm.program) :
  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  FrontendEntry.entry_check_b e = true -> FrontendEntry.entry_chain_b e Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.noext_b Ern = true ->
  comp E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
   beh = Terminates Events.E0 (FrontendEntry.entry_word e)).
Proof.
  intros [Hr] EC K T N SN P.
  exact (FrontendEntry.entry_export_behaves e Eall Ern E mt m tp nil
    (fun _ => Bridge.External.no_runtime) nil
    (fun _ _ _ _ _ _ _ _ _ F => False_ind _ F)
    (fun _ _ => Bridge.EvalExpr.box _ (fun q' E' => Hr q' E' Bridge.External.no_runtime))
    EC K T N SN (fun _ _ => Forall_nil _) (fun x (H : In x nil) => False_ind _ H)
    (fun _ _ _ _ F => False_ind _ F)
    (correct E tp P) (Asm.semantics_determinate tp)).
Qed.

(** The release theorem over Make(P): at every P : Params7 with [Archi.win64 = P.win64], Make(P)'s
    compilation equation for CompCert's (AsmBridge(P).stock_correct). *)
Module ReleaseMake (P : CompCertP7.Params7).
Module AB := AsmBridge.AsmBridge P.

Corollary entry_compiled_make (W : Archi.win64 = P.win64)
  (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (Eall Ern E : Clight.program)
  (mt m : list (AST.ident * AST.ident)) (tp : Asm.program) :
  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  FrontendEntry.entry_check_b e = true -> FrontendEntry.entry_chain_b e Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.noext_b Ern = true ->
  AB.CA.M.Compiler.transf_clight_program E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
   beh = Terminates Events.E0 (FrontendEntry.entry_word e)).
Proof. exact (entry_compiled_by _ (AB.stock_correct W) e Eall Ern E mt m tp). Qed.
End ReleaseMake.

(** NON-VACUITY of the functor's premise W: at CompCert's own Parameters it is [eq_refl]. *)
Module ReleaseMakeStock := ReleaseMake Stock.

Corollary entry_compiled_make_at_stock
  (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (Eall Ern E : Clight.program)
  (mt m : list (AST.ident * AST.ident)) (tp : Asm.program) :
  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  FrontendEntry.entry_check_b e = true -> FrontendEntry.entry_chain_b e Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.noext_b Ern = true ->
  ReleaseMakeStock.AB.CA.M.Compiler.transf_clight_program E = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
   beh = Terminates Events.E0 (FrontendEntry.entry_word e)).
Proof. exact (ReleaseMakeStock.entry_compiled_make eq_refl e Eall Ern E mt m tp). Qed.


(** LINK 2 FOR EVERY PROGRAM AT MAKE(ROW), ONE THEOREM.  [ReleaseAt P AB] takes the recorder's
    Parameters P (run-row.sh's record, Recorded_<M>.v, as Endpoint_<M>.Row) and an AsmBridge
    instance AB at P (Endpoint_<M>.RowAB, whose CA.M is Endpoint_<M>.RowC): the instance the row's
    files are already stated at, so that its premise is about the names of RowCClight_<M>.clight_asm_eq.
    (ReleaseMake(P) above applies AsmBridge to P a second time; its compiler's names are not RowC's.)
    For EVERY Clight program E and Asm program asm13 that Make(P)'s compiler sends E to,
    [AB.CA.M.Compiler.transf_clight_program E = OK asm13] ("Make(Row)'s checker accepts (E, asm13)",
    decided at a row by Rocq computation, clight_asm_eq, Qed), and every P whose recorded win64 is
    false ([R : P.win64 = false], the recorder's answer; at a row [eq_refl] of Recorded_<M>.v's
    [win64 := false]):
    - [link2_at]: under [W : Archi.win64 = false], CompCert's own semantics preservation at Make(P)'s
      compiler (AB.stock_correct: ClightAt's transf_clight_program_correct, CompCert's proof at the
      functor, then AsmBridge's step agreement) gives a forward simulation from Clight.semantics1 E to
      CompCert's Asm.semantics asm13;
    - [release_at]: with link 1's premises (Box Runs of a Lean Entry and the five Rocq checks of
      FrontendEntry.entry_compiled), asm13 terminates with E0 and the entry's word and has no other
      behaviour ([entry_compiled_by] at comp := Make(P)'s compiler and correct := link 2).
    Each certify row's release theorem (release/ReleaseRow_<M>.v, generated by rowgen.py release) is
    the instance [ReleaseAt Endpoint_<M>.Row Endpoint_<M>.RowAB] at R := eq_refl and the row's checker
    answer.  This is RowC's equation, an equation of Make(Row), not CompCert's own
    Compiler.transf_clight_program E = OK asm13 (OPEN, not pursued).  W is the architecture
    boundary, a TRUST item: Archi.win64 is CompCert's [Parameter win64: bool] (x86_64/Archi.v:65) with no
    equation, so no closed Rocq proof of [Archi.win64 = false] exists (AsmBridge.v's header); the
    extraction (x86/extractionMachdep.v:23-26) and ccomp-cert's configuration (SYSTEM=linux) fix it.
    The tie from asm13 to the shipped .s is audit/bridge/certify/artifact.sh, a checked script.
    NON-VACUITY: AsmBridgeS P is met by every AsmBridge instance (AsmBridge.StockBridge at Stock, below;
    Endpoint_<M>.RowAB at the 15 rows); [R] and the checker premise are met at the 15 rows (eq_refl,
    clight_asm_eq) by release/ReleaseRow_<M>.v; W is the same premise as each row's W before.
    The three module types follow compose/SemKAt.v's CompilerOf, MakeOf and BackOf,
    which this file does not Require (SemKAt.v needs the SemK bridge); AsmBridgeS reads AsmBridge's
    stock_correct where BackOf reads BackAt's back_correct_at. *)
Module Type CompilerS.
  Parameter transf_clight_program : Clight.program -> Errors.res Asm.program.
End CompilerS.
Module Type MakeS.
  Declare Module Compiler : CompilerS.
End MakeS.
Module Type ClightAtS.
  Declare Module M : MakeS.
End ClightAtS.
(** What ReleaseAt reads of an AsmBridge instance at P: Make(P)'s compiler and its simulation proof. *)
Module Type AsmBridgeS (P : CompCertP7.Params7).
  Declare Module CA : ClightAtS.
  Parameter stock_correct : Archi.win64 = P.win64 ->
    forall p tp, CA.M.Compiler.transf_clight_program p = Errors.OK tp ->
    forward_simulation (Clight.semantics1 p) (Asm.semantics tp).
End AsmBridgeS.

Module ReleaseAt (P : CompCertP7.Params7) (AB : AsmBridgeS P).

(** Link 2 at every (E, asm13) that Make(P)'s checker accepts, at a recorded win64 of false. *)
Theorem link2_at (R : P.win64 = false) (W : Archi.win64 = false)
  (E : Clight.program) (asm13 : Asm.program) :
  AB.CA.M.Compiler.transf_clight_program E = Errors.OK asm13 ->
  forward_simulation (Clight.semantics1 E) (Asm.semantics asm13).
Proof. exact (AB.stock_correct (eq_trans W (eq_sym R)) E asm13). Qed.

(** The release theorem at every such (E, asm13): asm13's behaviour. *)
Theorem release_at (R : P.win64 = false) (W : Archi.win64 = false)
  (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (Eall Ern E : Clight.program)
  (mt m : list (AST.ident * AST.ident)) (asm13 : Asm.program) :
  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->
  FrontendEntry.entry_check_b e = true -> FrontendEntry.entry_chain_b e Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.noext_b Ern = true ->
  AB.CA.M.Compiler.transf_clight_program E = Errors.OK asm13 ->
  program_behaves (Asm.semantics asm13) (Terminates Events.E0 (FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics asm13) beh ->
   beh = Terminates Events.E0 (FrontendEntry.entry_word e)).
Proof.
  exact (entry_compiled_by AB.CA.M.Compiler.transf_clight_program
    (fun p tp => link2_at R W p tp) e Eall Ern E mt m asm13).
Qed.

(** THE COMPOSED
    RELEASE THEOREM'S SHAPE, ONE THEOREM OVER EVERY PROGRAM.  [release_at] with its Box premise
    replaced by link 3 in the form the import of the general check gives it: the Box is built here,
    [Bridge.EvalExpr.box _ (check_sound e c h)], from a soundness theorem [check_sound] over EVERY
    entry and certificate and the Bool check's answer [h] at ONE (e, c).  For every Lean Entry e
    whose check is true at a certificate c and every (E, asm13) that Make(P)'s compiler accepts,
    asm13 terminates with E0 and e's word and has no other behaviour.  Each premise, and what
    discharges it:
    - [R : P.win64 = false]: PROVED at every row, [eq_refl] (Recorded_<M>.v's win64 := false);
    - [W : Archi.win64 = false]: TRUST (CompCert's [Parameter win64: bool], x86_64/Archi.v:65, has no
      equation; the extraction and ccomp-cert's SYSTEM=linux fix it; docs/TRUST.md);
    - [Certificate], [check] and [check_sound] (link 3, the same for every program): OPEN.  They
      are the Rocq statements of Lean's [BridgeGeneralEntry.Entry.check] and [Entry.check_sound]
      (audit/bridge/compose/GeneralEntryStatement.lean; Lean's proof of check_sound is
      [EndToEnd.EntryCheck.check_sound] at the entry's
      fields), which no import gives to this theorem yet: check_sound's closure has been imported to
      its end once, for one tree's export (CertBox.S000..S136 passed, 0 files not reached, no axiom
      sentences; docs/TRUST.md), but no compose has the rows' Box import and no row's
      ReleaseBox_<M>.v compiles (Box 0 of 15, link 3 met at 0 of 15 rows);
    - [c] and [h : check e c = true] (per program): OPEN until that import; then [c] is certify's
      entry certificate of the row and [h] is the step "the imported check evaluates to true" at
      (e, c), [eq_refl] at the type [check e c = true] by some reduction of the imported check
      (vm_compute, lazy or the kernel's conversion: no strategy is part of this statement; under
      the Lean import, vm_compute does not reduce a UInt32 or String comparison within 90 s (the
      import's Lean.v defines Nat in unary));
    - the five Rocq checks of FrontendEntry.entry_compiled (link 1): PROVED at every row, each Qed
      in the row's Entry<rowid>.v (c5.sh --table);
    - [AB.CA.M.Compiler.transf_clight_program E = OK asm13] (Make(P)'s checker accepts (E, asm13)):
      PROVED at every row, RowCClight_<M>.clight_asm_eq at E by CompareEq_<M>.compare_eq_<M>.  This is
      Make(Row)'s equation; CompCert's own [Compiler.transf_clight_program E = OK asm13] is OPEN and
      not pursued and is not a premise here.
    Outside Rocq: the tie from asm13 to the shipped .s is audit/bridge/certify/artifact.sh, a checked
    script (the printer, the assembler and the linker are TRUST items).
    CONDITIONAL INSTANCES: the theorem quantifies over R, W, Certificate, check,
    check_sound, e, c, h, Eall, Ern, E, mt, m, asm13, the five checks and the equation.  Each certify
    row's release/ReleaseRow_<M>.v proves [<tag>_release_checked], its conditional instance at the
    row's RA: R, e, Eall, Ern, E, mt, m, asm13, the five checks and the equation are discharged, and
    exactly [Certificate], [check], [check_sound], [c], [h] (link 3, OPEN) and [W] (TRUST) stay its
    hypotheses: no premise of link 3 is met at any row (Box at no row).  check-c4link.sh checks each
    instance's Print Assumptions in fail mode; no check is evaluated (no vm_compute). *)
Theorem release_checked (R : P.win64 = false) (W : Archi.win64 = false)
  (Certificate : Type)
  (check : Bridge.ImportStep.BridgeGeneralEntry_Entry -> Certificate -> Bridge.ImportStep.Bool)
  (check_sound : forall (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (c : Certificate),
     LeanImport.Lean.eq (check e c) Bridge.ImportStep.Bool_true ->
     Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e)
  (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (c : Certificate)
  (h : LeanImport.Lean.eq (check e c) Bridge.ImportStep.Bool_true)
  (Eall Ern E : Clight.program) (mt m : list (AST.ident * AST.ident)) (asm13 : Asm.program) :
  FrontendEntry.entry_check_b e = true -> FrontendEntry.entry_chain_b e Eall = true ->
  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->
  Inject.side_b Ern Ern && TransportCheck.noext_b Ern = true ->
  AB.CA.M.Compiler.transf_clight_program E = Errors.OK asm13 ->
  program_behaves (Asm.semantics asm13) (Terminates Events.E0 (FrontendEntry.entry_word e)) /\
  (forall beh, program_behaves (Asm.semantics asm13) beh ->
   beh = Terminates Events.E0 (FrontendEntry.entry_word e)).
Proof.
  exact (release_at R W e Eall Ern E mt m asm13 (Bridge.EvalExpr.box _ (check_sound e c h))).
Qed.
End ReleaseAt.

(** NON-VACUITY of the functor's argument: AsmBridge's instance at CompCert's own Parameters meets
    AsmBridgeS (the rows' instances Endpoint_<M>.RowAB are the others).  At Stock, R reads
    [Archi.win64 = false], the premise W; the rows meet R by [eq_refl]. *)
Module ReleaseAtStock := ReleaseAt Stock AsmBridge.StockBridge.

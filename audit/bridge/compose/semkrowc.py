#!/usr/bin/env python3
# Copyright (c) 2026 Robert Joseph George. All rights reserved.
# SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
# Authors: Robert Joseph George
"""SemKRowC_<M>.v at every line of compose/semkrowc.txt.

  semkrowc.py gen      write audit/bridge/compose/SemKRowC_<M>.v for every line of the table
  semkrowc.py check    each committed SemKRowC_*.v is the generator's text for its line, and no other
                       SemKRowC_*.v exists
  semkrowc.py rows     print the table's rows M, in its order, one line, space-separated
  semkrowc.py backrows print the rows whose E30 is `-` (their BackRow<M> is semk-rowc.sh's), the same way
  semkrowc.py e30mods  print M:F for every other row, E30's module Bridge.F, the same way
  semkrowc.py backasm-gen    write audit/bridge/compose/BackAsm_<M>.v for every row M of certify's table
                             (audit/bridge/certify/entries.txt, rowgen.py's certify_rows, in its order)
                             and for every line M of compose/semkrowc.txt (the rows that call the runtime)
  semkrowc.py backasm-check  each committed BackAsm_*.v is the generator's text for its row, and no
                             other BackAsm_*.v exists
  semkrowc.py backasm-rows   print the rows M of certify's table, in its order, one line, space-separated
  semkrowc.py backasm-calls  print the lines M of compose/semkrowc.txt, in its order, the same way

SemKRowC_<M>.v states SemKAt.v's export THEOREM at the row's release instance: compose/semk-rowc.sh
(at a line whose E30 is `-`; at another line the block of E30's file) writes Bridge.BackRow<M> with
`clightback.py gen-at TREE BackRow<M>.v BackRow<M> Endpoint_<M>.Row Endpoint_<M>.RowAB
Endpoint_<M>` (a build artifact: BackAt.v's back_correct_at at the AsmBridge
instance Endpoint_<M>.RowAB itself, so its compiler BackRow<M>.M is Endpoint_<M>.RowC by module
aliases), and the file applies SemKAt's functor to (Endpoint_<M>.Row, BackRow<M>), discharges
Make(Row)'s equation at EXPORT with params/rows/RowCClight_<M>.v's clight_asm_eq at STAGE (the same
Clight program, by conversion), and pairs THEOREM's conclusion with the row's release corollary
row_release_C_at_false at the same assembly program RowVal_<M>.asm13.  The generator refuses a line
whose M has no line in params/rowgen/rows.txt or no params/rows/RowCClight_<M>.v, or whose THEOREM
is not in SemKAt.v's functor with the premises and the conclusion the file uses.

E30: `-` at a row whose Make(Row) equation at EXPORT no other file states: the file
proves it as its e30_at_rowC (the text above, CallChain's).  Otherwise the qualified name of the one
theorem that states it (`Theorem NAME :` then `  RowC.Compiler.transf_clight_program
HelperExports.EXPORT.prog = Errors.OK asm13.`, in compose/ or certify/params/at/, in a file that
imports Endpoint_<M> and RowVal_<M>, so RowC and asm13 are the row's): the file Requires its module,
uses it in export_behaves_rowC_on and states no e30_at_rowC, and its statements name the assembly
program qualified, RowVal_<M>.asm13 (at WrapOf the text of compose/SemKRow.v's statements).
`semkrowc.py backrows` prints the rows whose E30 is `-` (semk-rowc.sh writes their BackRow<M>; the
block of E30's file writes the others', at WrapOf params/check-at.sh step 4).

BackAsm_<M>.v: at EVERY row of certify's table (rowgen.py's
certify_rows and release_rows: a row of entries.txt without its line of params/rowgen/rows.txt is
refused), the row's theorem at Asm.semantics through CompCert 3.18's own passes,
<tag>_back_asm: compose/EntryBack.v's entry_back_asm_behaves at the row's Lean Entry, c4.sh's
programs Compare<X>.E_all, E_rn and E and the five Rocq checks of Entry<rowid>.v, with the row's Box,
SimplLocals' equation at E and ClightBackendSemantics.back_program E2 = OK tp (PREMISES K59) as its
hypotheses; and its lemma <tag>_back_nv, which proves only this: SimplLocals computes an E2 from
E (no premise), and under the hypotheses that win64 and debug are the row's recorded values (the
row's line of rows.txt; assumed, not proved) BackRow<M>.back_correct_at (written
by compose/back-asm.sh with `clightback.py gen-at TREE BackRow<M>.v BackRow<M> Endpoint_<M>.Row
Endpoint_<M>.RowAB Endpoint_<M>`) gives the forward simulation from Clight.semantics2 E2 to
Make(Row)'s RowVal_<M>.asm13 at RowCClight_<M>.clight_asm_eq (carried to E by
CertLink.CompareEq_<M>.compare_eq_<M>).  It gives neither the row's Box (R1) nor K59 (asm13 is
Make(Row)'s output, not a tp with back_program E2 = OK tp), so it is no proof that the premises
of entry_back_behaves or of <tag>_back_asm hold together at the row.  The generator also refuses
a row whose entry constant is not BridgeCertifyEntry.<M> at <M>Wrap, whose recorded win64 or debug
is not a boolean, whose params/rows/RowCClight_<M>.v has no clight_asm_eq at <M>Wrap.prog, or when
EntryBack.v does not state entry_back_asm_behaves with the premises the file uses.

BackAsm_<M>.v at a line M of semkrowc.txt: the rows
whose program calls the runtime, so whose `noext` check fails (<tag>_calls: TransportCheck.noext_b of
the export HelperExports.EXPORT.prog is false, by evaluation) and EntryBack.v does not apply.  Here
<tag> is THEOREM's prefix before `_export_behaves` (wrapof, callchain), and the file states:
<tag>_back_asm_on, compose/SemKExport.v's <tag>_export_behaves_back_on with its simulation premise
from ClightBackendSemantics.back_program_correct, so with K48 (alloc_ctor_externals_on
external_functions_sem), the line's Box, SimplLocals' equation at the export and
ClightBackendSemantics.back_program E2 = OK tp (K59) as its hypotheses; <tag>_back_asm, the same under
K38 (alloc_ctor_externals) by alloc_ctor_externals_on_of; <tag>_back_nv as at certify's rows
(SimplLocals computes an E2 from the export; under the row's recorded win64 and debug,
BackRow<M>.back_correct_at at E30's equation gives the forward simulation from Clight.semantics2 E2
to RowVal_<M>.asm13; neither the Box nor K59); and the non-vacuity instances of K48 and K38,
<tag>_k48_nv (AllocModel.v's alloc_ctor_externals_on_satisfiable) and <tag>_k38_nv (SemKExport.v's
alloc_ctor_externals_satisfiable): each a concrete semantics with extcall_properties at every name
and signature that meets the premise.  compose/back-asm.sh compiles these files in compose/run.sh's
own world (build/compose, compose-frontend, helper-exports), not certify's bridge.  The generator
refuses a line that semkrowc.py check refuses, whose M is also a row of certify's table, whose
recorded win64 or debug is not a boolean, or when SemKExport.v does not state
<tag>_export_behaves_back_on (or alloc_ctor_externals_satisfiable), AllocModel.v
alloc_ctor_externals_on_satisfiable, or ClightBackendSemantics.v back_program_correct with the
statement the file uses.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
AUDIT = os.path.dirname(os.path.dirname(HERE))
TABLE = os.path.join(HERE, "semkrowc.txt")
ROWS = os.path.join(AUDIT, "bridge", "certify", "params", "rowgen", "rows.txt")
ROWDIR = os.path.join(AUDIT, "bridge", "certify", "params", "rows")
SEMKAT = os.path.join(HERE, "SemKAt.v")
# the PREMISES.md.in row of each BOX the table may name (the generated file's comment names it)
BOX_IDS = {"Bridge.CallChainImport.BridgeCallChainStep_FieldRunsOfRules": "E50",
           "Bridge.ImportStep.BridgeWrapOf_FieldRunsOfRules": "K11"}
# where E30's module Bridge.<F> may be (compose/semk-rowc.sh loads it from $work, logical name Bridge)
E30_DIRS = [HERE, os.path.join(AUDIT, "bridge", "certify", "params", "at")]
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
PATH = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)+")

TEMPLATE = """\
(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(* Generated by audit/bridge/compose/semkrowc.py from its line @M@ of compose/semkrowc.txt; do
   not edit (`semkrowc.py gen` writes it, `semkrowc.py check` compares it). *)

(** * @M@'s export through SemKAt at its release row's instance, Make(Row) = Endpoint_@M@.RowC

    @BACKBY@ writes [Bridge.BackRow@M@] with clightback.py gen-at (a build artifact):
    BackAt.v's [back_correct_at] at the AsmBridge instance [Endpoint_@M@.RowAB] itself (module
    aliases, no new functor application), so its compiler [BackRow@M@.M] is the release row's
    [Endpoint_@M@.RowC].  [RowSemKAt] is SemKAt.v's functor at the row's parameter and that instance.
@E30DOC@
    - [export_behaves_rowC_on]: SemKAt's [@THEOREM@] at RowSemKAt with [@E30@]: given
      [HelperCtor.alloc_ctor_externals_on external_functions_sem] (K48), [Box @BOXNAME@] (@BOXID@) and
      the two agreements (win64, debug), the row's assembly program [asm13] behaves as
      [Terminates E0 (Int.repr @VALUE@)], and that is its only behaviour.  CompCert's own
      [Compiler.transf_clight_program] equation (K15) is not used.
    - [export_behaves_rowC_at_false]: the same with the agreements at the row's recorded values
      (win64 = false, debug = false).
    - [release_and_export_rowC]: at the same instance and the same [asm13], the release row's
      forward simulation of @STAGE@.prog (rows/RowCClight_@M@.v's [row_release_C_at_false]) and
      the behaviour above.
    Scope: one program (ccomp's export of @STAGE@.c), one P (Endpoint_@M@.Row), one assembly
    program (RowVal_@M@.asm13), at Make(Row) = Endpoint_@M@.RowC.  K48 and @BOXID@ stay premises. *)
From compcert Require Import Coqlib Errors AST Integers Events Smallstep.
From compcert Require Compopts Archi Clight Asm Behaviors.
From LeanCodegenParams Require Import Endpoint_@M@ RowVal_@M@.
From LeanCodegenParams Require @STAGE@ RowCClight_@M@.
Require Bridge.HelperCtor Bridge.EvalExpr Bridge.SemKAt Bridge.BackRow@M@.
Require @BOXMOD@ HelperExports.@EXPORT@.@E30REQ@

(** SemKAt.v's functor at the row's parameter and the release row's instance. *)
Module RowSemKAt := Bridge.SemKAt.SemKAt Row Bridge.BackRow@M@.BackRow@M@.

@E30THM@(** SemKAt's [@THEOREM@] at RowSemKAt, its Make(P) equation discharged by
    [@E30@]. *)
Theorem export_behaves_rowC_on :
  Bridge.HelperCtor.alloc_ctor_externals_on external_functions_sem ->
  Bridge.EvalExpr.Box @BOX@ ->
  Archi.win64 = Row.win64 -> Compopts.debug tt = Row.debug tt ->
  Behaviors.program_behaves (Asm.semantics @ASM@) (Behaviors.Terminates E0 (Int.repr @VALUE@)) /\\
  (forall beh, Behaviors.program_behaves (Asm.semantics @ASM@) beh -> beh = Behaviors.Terminates E0 (Int.repr @VALUE@)).
Proof.
  intros R3 F W D.
  exact (RowSemKAt.@THEOREM@ R3 F W D asm13 @E30@).
Qed.

(** The same at the row's recorded values ([win64 := false], [debug := false]). *)
Corollary export_behaves_rowC_at_false :
  Bridge.HelperCtor.alloc_ctor_externals_on external_functions_sem ->
  Bridge.EvalExpr.Box @BOX@ ->
  Archi.win64 = false -> Compopts.debug tt = false ->
  Behaviors.program_behaves (Asm.semantics @ASM@) (Behaviors.Terminates E0 (Int.repr @VALUE@)) /\\
  (forall beh, Behaviors.program_behaves (Asm.semantics @ASM@) beh -> beh = Behaviors.Terminates E0 (Int.repr @VALUE@)).
Proof.
  intros R3 F W0 D0.
  exact (export_behaves_rowC_on R3 F (eq_trans W0 (eq_refl : false = Row.win64))
    (eq_trans D0 (eq_refl : false = Row.debug tt))).
Qed.

(** ONE INSTANCE, ONE ASSEMBLY PROGRAM: the release row's forward simulation of @STAGE@.prog to
    [asm13] and [asm13]'s behaviour. *)
Corollary release_and_export_rowC :
  Bridge.HelperCtor.alloc_ctor_externals_on external_functions_sem ->
  Bridge.EvalExpr.Box @BOX@ ->
  Archi.win64 = false -> Compopts.debug tt = false ->
  forward_simulation (Clight.semantics1 @STAGE@.prog) (Asm.semantics @ASM@) /\\
  Behaviors.program_behaves (Asm.semantics @ASM@) (Behaviors.Terminates E0 (Int.repr @VALUE@)) /\\
  (forall beh, Behaviors.program_behaves (Asm.semantics @ASM@) beh -> beh = Behaviors.Terminates E0 (Int.repr @VALUE@)).
Proof.
  intros R3 F W0 D0. split.
  - exact (RowCClight_@M@.row_release_C_at_false W0).
  - exact (export_behaves_rowC_at_false R3 F W0 D0).
Qed.
"""

# E30 `-`: the file proves Make(Row)'s equation itself (CallChain's text)
E30THM_OWN = """(** K42 AT THE RELEASE ROW'S INSTANCE: Make(Row) = Endpoint_@M@.RowC sends ccomp's export to
    [asm13]. *)
Theorem e30_at_rowC :
  RowC.Compiler.transf_clight_program HelperExports.@EXPORT@.prog = Errors.OK asm13.
Proof.
  exact (eq_rect _ (fun p => RowC.Compiler.transf_clight_program p = Errors.OK asm13)
    RowCClight_@M@.clight_asm_eq _
    (eq_refl : @STAGE@.prog = HelperExports.@EXPORT@.prog)).
Qed.

"""
E30DOC_OWN = """    - [e30_at_rowC]: Make(Row)'s equation at RowC for ccomp's export
      (HelperExports.@EXPORT@.prog), from rows/RowCClight_@M@.v's [clight_asm_eq] at the stage's copy
      @STAGE@.prog (the same Clight program, by conversion): K42 at @STAGE@, at this one instance."""
# E30 a theorem: the file uses it (see the usage)
E30DOC_NAMED = """    - [@E30@] (the table's E30; this file states no e30_at_rowC):
      Make(Row)'s equation at RowC for ccomp's export (HelperExports.@EXPORT@.prog), the one theorem
      that states it (K42 at @STAGE@, at this one instance); the statements name the assembly
      program [RowVal_@M@.asm13]."""


class Refused(Exception):
    pass


PARAMS = os.path.join(AUDIT, "bridge", "certify", "params")
ENTRYBACK = os.path.join(HERE, "EntryBack.v")
# the statement of EntryBack.entry_back_asm_behaves that BackAsm_<M>.v applies (backasm_checked)
ENTRYBACK_STMT = [
    "Corollary entry_back_asm_behaves (e : Bridge.ImportStep.BridgeGeneralEntry_Entry) (Eall Ern E E2 : Clight.program)",
    "  (mt m : list (AST.ident * AST.ident)) (tp : Asm.program) :",
    "  Bridge.EvalExpr.Box (Bridge.ImportStep.BridgeGeneralEntry_Entry_Runs e) ->",
    "  FrontendEntry.entry_check_b e = true -> FrontendEntry.entry_chain_b e Eall = true ->",
    "  Tags.check_tags mt Eall Ern = true -> Globals.check_rn m Ern E = true ->",
    "  Inject.side_b Ern Ern && TransportCheck.noext_b Ern = true ->",
    "  SimplLocals.transf_program E = Errors.OK E2 ->",
    "  ClightBackendSemantics.back_program E2 = Errors.OK tp ->",
    "  program_behaves (Asm.semantics tp) (Terminates Events.E0 (FrontendEntry.entry_word e)) /\\",
    "  (forall beh, program_behaves (Asm.semantics tp) beh ->",
    "   beh = Terminates Events.E0 (FrontendEntry.entry_word e)).",
]

BACKASM_TEMPLATE = """\
(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(* Generated by audit/bridge/compose/semkrowc.py backasm-gen from the certify row @M@ (its line of
   audit/bridge/certify/entries.txt, @MODULE@ @FUNCTION@ = @WORD@, and its line of
   params/rowgen/rows.txt); do not edit (`semkrowc.py backasm-gen` writes it, `semkrowc.py
   backasm-check` compares it). *)

(** * The certify row @M@ at assembly through CompCert's own passes

    [@TAG@_back_asm]: the row's program, c4.sh's [Compare@X@.E] (ccomp's export of the row's C
    program, the release route's E), compiled by CompCert 3.18's own passes: SimplLocals to [E2],
    then CompCert's Clight compiler after SimplLocals to [tp]
    ([ClightBackendSemantics.back_program E2 = OK tp]).  Then [tp] terminates with the empty trace
    and the Lean program's value @VALUE@ (the row's [entry_word], Entry@ROWID@.v's [@TAG@_word]),
    and that is its only behaviour: compose/EntryBack.v's [entry_back_asm_behaves] at the row's
    Lean Entry, its programs E_all, E_rn and E (Compare@X@.v) and its five Rocq checks
    (Entry@ROWID@.v, each Qed).  Its premises, each a hypothesis of the theorem:
    - [runs], the row's Box: [Box Runs] of the row's Lean Entry @CONST@ (PREMISES R1: the Lean
      theorem, whose proof Rocq does not import);
    - SimplLocals' equation at E: it holds at a computed [E2] ([@TAG@_back_nv]);
    - CompCert's passes after SimplLocals at [E2] (PREMISES K59, OPEN as K55: no Rocq proof gives it,
      since the passes run Allocation, whose solver is sealed).
    K55-K58 (the allocator model's link and its separate compilation) and K48 and K38 (the runtime's
    externals) do not arise: the row's program calls no external function (its [noext] check).
    At SimplLocals' [E2], K59 is ccomp's equation [Compiler.transf_clight_program Compare@X@.E = OK tp]
    (PREMISES R2, release.py's hypothesis compiles), both ways ([ClightBackendSemantics.back_iff_clight]).

    What is available at this row, and what is not.  Available: the five checked side conditions
    (Entry@ROWID@.v, each Qed); SimplLocals' witness, an [E2] that SimplLocals computes from E
    ([@TAG@_back_nv], no premise); and the simulation premise of [EntryBack.entry_back_behaves]
    under the row's recorded flags only: [@TAG@_back_nv] assumes [Archi.win64 = @WIN64@] and
    [Compopts.debug tt = @DEBUG@] and then gives a forward simulation from [Clight.semantics2 E2] to
    Make(Row)'s assembly program [RowVal_@M@.asm13] (BackRow@M@'s [back_correct_at], a build artifact
    of compose/back-asm.sh, clightback.py gen-at at Endpoint_@M@.RowAB, at
    RowCClight_@M@.clight_asm_eq).  Open: the Box [runs] (R1), which no Rocq proof here gives; and
    K59, which has no satisfiability proof (as K55-K58): [RowVal_@M@.asm13] is Make(Row)'s output,
    not a [tp] with [ClightBackendSemantics.back_program E2 = OK tp].  So [@TAG@_back_nv] does not
    show that the premises of [EntryBack.entry_back_behaves] or of [@TAG@_back_asm] hold together
    at this row.

    What separates [@TAG@_back_asm] from the release theorem at the row
    (params/release/ReleaseRow_@M@.v's [@TAG@_release_checked], ReleaseMake.ReleaseAt(P, AB)'s
    [release_checked] at Make(Row) = Endpoint_@M@.RowC):
    1. the Box: [runs] here; link 3's premises in its place there (Lean's Entry.check and
       Entry.check_sound, the row's certificate and the check's answer);
    2. the backend: CompCert's own passes here, K59 OPEN at every [tp]; Make(Row)'s computed equation
       at [RowVal_@M@.asm13] there (RowCClight_@M@.clight_asm_eq, Qed), which the artifact check ties
       to the pinned ccomp's .s (link 2);
    3. W, [Archi.win64 = false] (TRUST): no premise here (CompCert's passes and its Asm semantics
       read Archi.win64 alike), a premise there (Make(Row) reads the recorded win64).
    Scope: one row, one program, every [E2] and [tp] as above. *)
From compcert Require Import Coqlib Errors Smallstep Behaviors.
From compcert Require Clight Asm Archi Compopts Events Integers SimplLocals.
From LeanImport Require Lean. Require Bridge.ImportStep Bridge.EvalExpr.
From Bridge Require ClightBackendSemantics.
From Frontend Require FrontendEntry Compare@X@ Entry@ROWID@.
From LeanCodegenParams Require Endpoint_@M@ RowVal_@M@ RowCClight_@M@.
From CertLink Require CompareEq_@M@.
From CertBack Require EntryBack BackRow@M@.

(** THE ROW AT ASSEMBLY THROUGH COMPCERT'S OWN PASSES: every [E2] that SimplLocals gives from the
    row's E and every [tp] that CompCert's passes after SimplLocals give from [E2] (K59) terminate
    with the Lean program's value @VALUE@, and that is [tp]'s only behaviour. *)
Theorem @TAG@_back_asm
  (runs : Bridge.EvalExpr.Box Bridge.ImportStep.@ENTRY@_Runs)
  (E2 : Clight.program) (tp : Asm.program) :
  SimplLocals.transf_program Compare@X@.E = Errors.OK E2 ->
  ClightBackendSemantics.back_program E2 = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr @VALUE@)) /\\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
   beh = Terminates Events.E0 (Integers.Int.repr @VALUE@)).
Proof.
  intros S P.
  rewrite <- Entry@ROWID@.@TAG@_word.
  exact (EntryBack.entry_back_asm_behaves Entry@ROWID@.entry
    Compare@X@.E_all Compare@X@.E_rn Compare@X@.E E2
    Compare@X@.rn_pairs Compare@X@.rn_pairs tp runs
    Entry@ROWID@.@TAG@_entry_check
    Entry@ROWID@.@TAG@_chain
    Entry@ROWID@.@TAG@_tags
    Entry@ROWID@.@TAG@_rn
    Entry@ROWID@.@TAG@_noext S P).
Qed.

(** SIMPLLOCALS' WITNESS AND THE SIMULATION UNDER THE RECORDED FLAGS: SimplLocals computes an [E2]
    from the row's E (no premise: the head of its result is computed, at either value of the
    Parameter [Compopts.debug]), and under the hypotheses [Archi.win64 = @WIN64@] and
    [Compopts.debug tt = @DEBUG@] (the row's recorded Parameters, assumed here) Make(Row)'s assembly
    program [RowVal_@M@.asm13] has a forward simulation from [Clight.semantics2 E2].  It gives
    neither the row's Box nor K59. *)
Lemma @TAG@_back_nv :
  exists E2, SimplLocals.transf_program Compare@X@.E = Errors.OK E2 /\\
  (Archi.win64 = @WIN64@ -> Compopts.debug tt = @DEBUG@ ->
   forward_simulation (Clight.semantics2 E2) (Asm.semantics RowVal_@M@.asm13)).
Proof.
  destruct (SimplLocals.transf_program Compare@X@.E) as [E2|msg] eqn:S.
  - exists E2. split; [reflexivity|]. intros W0 D0.
    exact (BackRow@M@.BackRow@M@.back_correct_at
      (eq_trans W0 (eq_refl : @WIN64@ = Endpoint_@M@.Row.win64))
      (eq_trans D0 (eq_refl : @DEBUG@ = Endpoint_@M@.Row.debug tt))
      Compare@X@.E E2 RowVal_@M@.asm13 S
      (eq_rect _ (fun p => Endpoint_@M@.RowC.Compiler.transf_clight_program p = Errors.OK RowVal_@M@.asm13)
         RowCClight_@M@.clight_asm_eq _ CompareEq_@M@.compare_eq_@M@)).
  - assert (OKB : match SimplLocals.transf_program Compare@X@.E with
                  | Errors.OK _ => true | Errors.Error _ => false end = true) by (vm_compute; reflexivity).
    rewrite S in OKB. discriminate OKB.
Qed.
"""

SEMKEXPORT = os.path.join(HERE, "SemKExport.v")
ALLOCMODEL = os.path.join(AUDIT, "compcert", "AllocModel.v")
CBS = os.path.join(AUDIT, "compcert", "ClightBackendSemantics.v")
# the statements BackAsm_<M>.v of a semkrowc.txt line applies (backasm_calls_checked); @P@, @EXPORT@,
# @BOX@ and @VALUE@ are the line's
CALLS_EXPORT_STMT = [
    "Theorem @P@_export_behaves_back_on :",
    "  alloc_ctor_externals_on external_functions_sem ->",
    "  Bridge.EvalExpr.Box @BOX@ ->",
    "  forall tp, (forall E2, SimplLocals.transf_program HelperExports.@EXPORT@.prog = OK E2 ->",
    "    Smallstep.forward_simulation (Clight.semantics2 E2) (Asm.semantics tp)) ->",
    "  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr @VALUE@)) /\\",
    "  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr @VALUE@)).",
]
CALLS_K38_STMT = [
    "Theorem alloc_ctor_externals_satisfiable:",
    "  exists ES : String.string -> signature -> extcall_sem,",
    "    (forall name sg, extcall_properties (ES name sg) sg) /\\ alloc_ctor_externals ES.",
]
CALLS_K48_STMT = [
    "Theorem alloc_ctor_externals_on_satisfiable: exists ES: string -> signature -> extcall_sem,",
    "  (forall name sg, extcall_properties (ES name sg) sg) /\\ alloc_ctor_externals_on ES.",
]
CALLS_CBS_STMT = [
    "Theorem back_program_correct (p2: Clight.program) (tp: Asm.program) :",
    "  back_program p2 = OK tp ->",
    "  forward_simulation (Clight.semantics2 p2) (Asm.semantics tp).",
]

BACKASM_CALLS_TEMPLATE = """\
(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(* Generated by audit/bridge/compose/semkrowc.py backasm-gen from the line @M@ of
   audit/bridge/compose/semkrowc.txt (HelperExports.@EXPORT@, the Box @BOX@, the value @VALUE@)
   and its line of params/rowgen/rows.txt; do not edit (`semkrowc.py backasm-gen` writes it,
   `semkrowc.py backasm-check` compares it). *)

(** * The runtime-calling row @M@ at assembly through CompCert's own passes

    The row's program is ccomp's export of @STAGE@.c, [HelperExports.@EXPORT@.prog].  It calls the
    Lean runtime: its [noext] check fails ([@TAG@_calls]), so compose/EntryBack.v's theorems, whose
    premise that check is, do not apply, and the runtime's external functions are premises here.

    [@TAG@_back_asm_on]: every [E2] that SimplLocals gives from the export and every [tp] that
    CompCert 3.18's passes after SimplLocals give from [E2]
    ([ClightBackendSemantics.back_program E2 = OK tp]) terminate with the empty trace and the
    value @VALUE@, and that is [tp]'s only behaviour: compose/SemKExport.v's
    [@P@_export_behaves_back_on] with its simulation premise from
    [ClightBackendSemantics.back_program_correct].  Its premises, each a hypothesis of the theorem:
    - [k48], PREMISES K48 ([alloc_ctor_externals_on external_functions_sem], the three true
      externals inside [lean_alloc_ctor]'s body, [mi_malloc] at the sizes the body passes it):
      SATISFIABLE, [@TAG@_k48_nv] (AllocModel.v's [alloc_ctor_externals_on_satisfiable]: a concrete
      semantics with [extcall_properties] at every name and signature that meets it);
    - [runs], the row's Box [Box @BOXNAME@] (PREMISES @BOXID@, SATISFIABLE: the Lean theorem, whose
      proof Rocq does not import);
    - SimplLocals' equation at the export: it holds at a computed [E2] ([@TAG@_back_nv]);
    - K59 at [E2] (OPEN, as at the 14 rows of certify's table: no Rocq proof can show it, since the
      passes run Allocation, whose solver is sealed; no satisfiability proof, nothing here
      constructs a [tp]).
    [@TAG@_back_asm]: the same with PREMISES K38 ([alloc_ctor_externals external_functions_sem],
    [mi_malloc] at every size from [lean_object_size] up) in place of K48, by
    [alloc_ctor_externals_on_of]; K38 is SATISFIABLE, [@TAG@_k38_nv] (SemKExport.v's
    [alloc_ctor_externals_satisfiable], a concrete semantics with [extcall_properties] at every
    name and signature).

    What is available at this row, and what is not.  Available: a concrete semantics meeting K48
    and one meeting K38 (not CompCert's [external_functions_sem] itself); SimplLocals' witness, an
    [E2] that SimplLocals computes from the export ([@TAG@_back_nv], no premise); and, under the
    row's recorded flags only ([@TAG@_back_nv] assumes [Archi.win64 = @WIN64@] and
    [Compopts.debug tt = @DEBUG@]), a forward simulation from [Clight.semantics2 E2] to Make(Row)'s
    assembly program [RowVal_@M@.asm13] (BackRow@M@'s [back_correct_at] at [@E30@]).  Open: K48
    and K38 at [external_functions_sem] (the runtime's actual externals), the Box, and K59
    ([RowVal_@M@.asm13] is Make(Row)'s output, not a [tp] with [back_program E2 = OK tp]).  So
    [@TAG@_back_nv] does not show that the premises of [@TAG@_back_asm_on] hold together at this
    row.  Scope: one program, the export of @STAGE@.c; every [E2] and [tp] as above. *)
From Stdlib Require String.
From compcert Require Import Coqlib Errors Smallstep Behaviors.
From compcert Require Clight Asm Archi Compopts Events Integers SimplLocals AST.
Require Bridge.HelperCtor Bridge.EvalExpr Bridge.ClightBackendSemantics Bridge.SemKExport Bridge.AllocModel.
Require Bridge.BackRow@M@ @E30MOD@ @BOXMOD@ HelperExports.@EXPORT@.
From Frontend Require TransportCheck.
From LeanCodegenParams Require Endpoint_@M@ RowVal_@M@.

(** THE ROW CALLS THE RUNTIME: TransportCheck.v's [noext] check (no reachable external function and no
    builtin) fails at the export, by evaluation. *)
Lemma @TAG@_calls : TransportCheck.noext_b HelperExports.@EXPORT@.prog = false.
Proof. vm_compute. reflexivity. Qed.

(** THE ROW AT ASSEMBLY THROUGH COMPCERT'S OWN PASSES, UNDER K48: every [E2] that SimplLocals gives
    from the export and every [tp] that CompCert's passes after SimplLocals give from [E2] (K59)
    terminate with the value @VALUE@, and that is [tp]'s only behaviour. *)
Theorem @TAG@_back_asm_on
  (k48 : Bridge.HelperCtor.alloc_ctor_externals_on Events.external_functions_sem)
  (runs : Bridge.EvalExpr.Box @BOX@)
  (E2 : Clight.program) (tp : Asm.program) :
  SimplLocals.transf_program HelperExports.@EXPORT@.prog = Errors.OK E2 ->
  Bridge.ClightBackendSemantics.back_program E2 = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr @VALUE@)) /\\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
   beh = Terminates Events.E0 (Integers.Int.repr @VALUE@)).
Proof.
  intros S P.
  apply (Bridge.SemKExport.@P@_export_behaves_back_on k48 runs tp).
  intros E2' S'. assert (E : E2' = E2) by congruence. subst E2'.
  exact (Bridge.ClightBackendSemantics.back_program_correct E2 tp P).
Qed.

(** THE SAME UNDER K38 ([mi_malloc] at every size from [lean_object_size] up), by
    [alloc_ctor_externals_on_of]. *)
Theorem @TAG@_back_asm
  (k38 : Bridge.HelperCtor.alloc_ctor_externals Events.external_functions_sem)
  (runs : Bridge.EvalExpr.Box @BOX@)
  (E2 : Clight.program) (tp : Asm.program) :
  SimplLocals.transf_program HelperExports.@EXPORT@.prog = Errors.OK E2 ->
  Bridge.ClightBackendSemantics.back_program E2 = Errors.OK tp ->
  program_behaves (Asm.semantics tp) (Terminates Events.E0 (Integers.Int.repr @VALUE@)) /\\
  (forall beh, program_behaves (Asm.semantics tp) beh ->
   beh = Terminates Events.E0 (Integers.Int.repr @VALUE@)).
Proof.
  exact (@TAG@_back_asm_on (Bridge.HelperCtor.alloc_ctor_externals_on_of _ k38) runs E2 tp).
Qed.

(** SIMPLLOCALS' WITNESS AND THE SIMULATION UNDER THE RECORDED FLAGS: SimplLocals computes an [E2]
    from the export (no premise), and under the hypotheses [Archi.win64 = @WIN64@] and
    [Compopts.debug tt = @DEBUG@] (the row's recorded Parameters, assumed here) Make(Row)'s assembly
    program [RowVal_@M@.asm13] has a forward simulation from [Clight.semantics2 E2].  It gives
    neither the row's Box nor K59, nor K48 or K38 at [external_functions_sem]. *)
Lemma @TAG@_back_nv :
  exists E2, SimplLocals.transf_program HelperExports.@EXPORT@.prog = Errors.OK E2 /\\
  (Archi.win64 = @WIN64@ -> Compopts.debug tt = @DEBUG@ ->
   forward_simulation (Clight.semantics2 E2) (Asm.semantics RowVal_@M@.asm13)).
Proof.
  destruct (SimplLocals.transf_program HelperExports.@EXPORT@.prog) as [E2|msg] eqn:S.
  - exists E2. split; [reflexivity|]. intros W0 D0.
    exact (Bridge.BackRow@M@.BackRow@M@.back_correct_at
      (eq_trans W0 (eq_refl : @WIN64@ = Endpoint_@M@.Row.win64))
      (eq_trans D0 (eq_refl : @DEBUG@ = Endpoint_@M@.Row.debug tt))
      HelperExports.@EXPORT@.prog E2 RowVal_@M@.asm13 S @E30@).
  - assert (OKB : match SimplLocals.transf_program HelperExports.@EXPORT@.prog with
                  | Errors.OK _ => true | Errors.Error _ => false end = true) by (vm_compute; reflexivity).
    rewrite S in OKB. discriminate OKB.
Qed.

(** NON-VACUITY OF K48: a concrete semantics with CompCert's [extcall_properties] at every name and
    signature meets [alloc_ctor_externals_on] (AllocModel.v's allocator model). *)
Lemma @TAG@_k48_nv :
  exists ES : String.string -> AST.signature -> Events.extcall_sem,
    (forall name sg, Events.extcall_properties (ES name sg) sg) /\\ Bridge.HelperCtor.alloc_ctor_externals_on ES.
Proof. exact Bridge.AllocModel.alloc_ctor_externals_on_satisfiable. Qed.

(** NON-VACUITY OF K38: the same for [alloc_ctor_externals] (SemKExport.v, at the joint witness [es_store nil]). *)
Lemma @TAG@_k38_nv :
  exists ES : String.string -> AST.signature -> Events.extcall_sem,
    (forall name sg, Events.extcall_properties (ES name sg) sg) /\\ Bridge.HelperCtor.alloc_ctor_externals ES.
Proof. exact Bridge.SemKExport.alloc_ctor_externals_satisfiable. Qed.
"""


def has_lines(path, lines):
    t = open(path, encoding="utf-8").read().split("\n")
    return any(t[i:i + len(lines)] == lines for i in range(len(t)))


def backasm_calls_checked(row, certify):
    """The substitutions of BackAsm_<M>.v at a line of semkrowc.txt (checked(row) first)."""
    m, export, stage, thm, box, value, e30 = checked(row)
    if m in certify:
        raise Refused(f"semkrowc.txt row {m}: also a row of certify's table (one BackAsm_{m}.v)")
    if not thm.endswith("_export_behaves_narrow_at_on") or not IDENT.fullmatch(thm[:-len("_export_behaves_narrow_at_on")]):
        raise Refused(f"semkrowc.txt row {m}: THEOREM {thm} is not <tag>_export_behaves_narrow_at_on")
    p = thm[:-len("_export_behaves_narrow_at_on")]
    rec = [ln.split() for ln in open(ROWS, encoding="utf-8") if ln.strip() and not ln.startswith("#")]
    rec = [w for w in rec if w[0] == m]
    if len(rec) != 1 or len(rec[0]) < 3 or rec[0][1] not in ("true", "false") or rec[0][2] not in ("true", "false"):
        raise Refused(f"semkrowc.txt row {m}: its line of params/rowgen/rows.txt has no boolean win64 and debug")
    st = [ln.replace("@P@", p).replace("@EXPORT@", export).replace("@VALUE@", value) for ln in CALLS_EXPORT_STMT]
    forms = [box]
    if box.startswith("Bridge.ImportStep.") and "Module L := Bridge.ImportStep." in open(SEMKEXPORT, encoding="utf-8").read().split("\n"):
        forms.append("L." + box[len("Bridge.ImportStep."):])
    if not any(has_lines(SEMKEXPORT, [ln.replace("@BOX@", f) for ln in st]) for f in forms):
        raise Refused(f"semkrowc.txt row {m}: compose/SemKExport.v does not state {p}_export_behaves_back_on as BackAsm_{m}.v applies it")
    for path, lines, what in [(SEMKEXPORT, CALLS_K38_STMT, "alloc_ctor_externals_satisfiable"),
                              (ALLOCMODEL, CALLS_K48_STMT, "alloc_ctor_externals_on_satisfiable"),
                              (CBS, CALLS_CBS_STMT, "back_program_correct")]:
        if not has_lines(path, lines):
            raise Refused(f"semkrowc.txt row {m}: {os.path.relpath(path, AUDIT)} does not state {what} as BackAsm_{m}.v uses it")
    own = e30 == "-"
    return [("@E30MOD@", f"Bridge.SemKRowC_{m}" if own else e30.rsplit(".", 1)[0]),
            ("@E30@", f"Bridge.SemKRowC_{m}.e30_at_rowC" if own else e30),
            ("@BOXID@", BOX_IDS[box]), ("@BOXMOD@", box.rsplit(".", 1)[0]), ("@BOXNAME@", box.rsplit(".", 1)[1]),
            ("@BOX@", box), ("@EXPORT@", export), ("@STAGE@", stage), ("@VALUE@", value),
            ("@WIN64@", rec[0][1]), ("@DEBUG@", rec[0][2]), ("@TAG@", p), ("@P@", p), ("@M@", m)]


def backasm_calls_text(row, certify):
    t = BACKASM_CALLS_TEMPLATE
    for k, v in backasm_calls_checked(row, certify):
        t = t.replace(k, v)
    if re.search(r"@[A-Z0-9]+@", t):
        raise Refused(f"semkrowc.txt row {row[0]}: a placeholder is left")
    return t


def backasm_rows():
    """Certify's table (rowgen.py's certify_rows, entries.txt in its order) with each row's recorded line
    of params/rowgen/rows.txt; a row without that line is refused."""
    if os.environ.get("ROWGEN_SET", "certify") != "certify" or os.environ.get("ROWGEN_TABLE") or os.environ.get("ROWGEN_ENTRIES"):
        raise Refused("ROWGEN_SET, ROWGEN_TABLE or ROWGEN_ENTRIES is set: BackAsm_<M>.v is at certify's own table")
    sys.path.insert(0, PARAMS)
    import rowgen  # noqa: E402  (audit/bridge/certify/params/rowgen.py: certify_rows, release_rows, table)
    rec, crows = rowgen.table(), rowgen.certify_rows()
    ms, missing = rowgen.release_rows(rec, crows)
    if missing:
        raise Refused("; ".join(rowgen.missing_msg(m) for m in missing))
    if not ms:
        raise Refused("certify's table has no row")
    return [(m, crows[m], rec[m]) for m in ms]


def backasm_checked(m, c, r):
    if c["const"] != f"BridgeCertifyEntry.{m}" or c["x"] != f"{m}Wrap":
        raise Refused(f"row {m}: its row of entries.txt names {c['const']} and {c['x']}, not BridgeCertifyEntry.{m} at {m}Wrap")
    for k in ("win64", "debug"):
        if r[k] not in ("true", "false"):
            raise Refused(f"row {m}: its recorded {k} {r[k]!r} in params/rowgen/rows.txt is not true or false")
    for k in ("rowid", "tag"):
        if not IDENT.fullmatch(c[k]):
            raise Refused(f"row {m}: its {k} {c[k]!r} is not an identifier")
    if not re.fullmatch(r"-?[0-9]+|\(-[0-9]+\)", c["value_text"]):
        raise Refused(f"row {m}: its value {c['value_text']!r} is not an integer literal")
    rc = os.path.join(ROWDIR, f"RowCClight_{m}.v")
    want = f"Theorem clight_asm_eq : RowC.Compiler.transf_clight_program {m}Wrap.prog = OK asm13."
    if not os.path.isfile(rc) or want not in open(rc, encoding="utf-8").read().split("\n"):
        raise Refused(f"row {m}: params/rows/RowCClight_{m}.v has no line {want!r}")
    et = open(ENTRYBACK, encoding="utf-8").read().split("\n")
    if not any(et[i:i + len(ENTRYBACK_STMT)] == ENTRYBACK_STMT for i in range(len(et))):
        raise Refused("compose/EntryBack.v does not state entry_back_asm_behaves as BackAsm_<M>.v applies it")


def backasm_text(m, c, r):
    backasm_checked(m, c, r)
    t = BACKASM_TEMPLATE
    for k, v in [("@MODULE@", c["module"]), ("@FUNCTION@", c["function"]), ("@WORD@", c["word"]),
                 ("@CONST@", c["const"]), ("@ENTRY@", c["const"].replace(".", "_")), ("@ROWID@", c["rowid"]),
                 ("@TAG@", c["tag"]), ("@X@", c["x"]), ("@VALUE@", c["value_text"]),
                 ("@WIN64@", r["win64"]), ("@DEBUG@", r["debug"]), ("@M@", m)]:
        t = t.replace(k, v)
    if re.search(r"@[A-Z0-9]+@", t):
        raise Refused(f"row {m}: a placeholder is left")
    return t


def table():
    out = []
    for n, ln in enumerate(open(TABLE, encoding="utf-8"), 1):
        ln = ln.split("#", 1)[0].strip()
        if not ln:
            continue
        w = ln.split()
        if len(w) != 7:
            raise Refused(f"semkrowc.txt:{n}: {len(w)} fields (expected 7: M EXPORT STAGE THEOREM BOX VALUE E30)")
        m, export, stage, thm, box, value, e30 = w
        for x, what in [(m, "M"), (export, "EXPORT"), (stage, "STAGE"), (thm, "THEOREM")]:
            if not IDENT.fullmatch(x):
                raise Refused(f"semkrowc.txt:{n}: {what} {x!r} is not an identifier")
        if not PATH.fullmatch(box) or not re.fullmatch(r"[0-9]+", value):
            raise Refused(f"semkrowc.txt:{n}: BOX {box!r} is not a qualified name or VALUE {value!r} not a number")
        if box not in BOX_IDS:
            raise Refused(f"semkrowc.txt:{n}: BOX {box} has no PREMISES.md.in row in semkrowc.py's BOX_IDS")
        if e30 != "-" and not (PATH.fullmatch(e30) and e30.startswith("Bridge.") and e30.count(".") == 2):
            raise Refused(f"semkrowc.txt:{n}: E30 {e30!r} is neither - nor a name Bridge.<file>.<theorem>")
        if any(r[0] == m for r in out):
            raise Refused(f"semkrowc.txt:{n}: row {m} twice")
        out.append((m, export, stage, thm, box, value, e30))
    return out


def checked(row):
    m, export, stage, thm, box, value, e30 = row
    recorded = [ln.split()[0] for ln in open(ROWS, encoding="utf-8") if ln.strip() and not ln.startswith("#")]
    if m not in recorded:
        raise Refused(f"row {m}: no line in params/rowgen/rows.txt")
    rc = os.path.join(ROWDIR, f"RowCClight_{m}.v")
    if not os.path.isfile(rc):
        raise Refused(f"row {m}: no params/rows/RowCClight_{m}.v")
    rct = open(rc, encoding="utf-8").read()
    for want in [f"Theorem clight_asm_eq : RowC.Compiler.transf_clight_program {stage}.prog = OK asm13.",
                 "Corollary row_release_C_at_false : Archi.win64 = false ->",
                 f"  forward_simulation (Clight.semantics1 {stage}.prog) (Asm.semantics asm13)."]:
        if want not in rct.split("\n"):
            raise Refused(f"row {m}: params/rows/RowCClight_{m}.v has no line {want!r}")
    s = open(SEMKAT, encoding="utf-8").read()
    i, j = s.find("\nModule SemKAt (PARAMS"), s.find("\nEnd SemKAt.")
    k = s.find(f"\nTheorem {thm} :\n", i)
    if not (0 <= i < k < j):
        raise Refused(f"row {m}: no theorem {thm} in SemKAt.v's functor SemKAt")
    stmt = s[k:s.find("\nProof.", k)].split("\n")[2:]
    want = ["  Bridge.HelperCtor.alloc_ctor_externals_on external_functions_sem ->",
            f"  Bridge.EvalExpr.Box {box} ->",
            "  Archi.win64 = PARAMS.win64 -> Compopts.debug tt = PARAMS.debug tt ->",
            f"  forall tp, BA.M.Compiler.transf_clight_program HelperExports.{export}.prog = OK tp ->",
            f"  Behaviors.program_behaves (Asm.semantics tp) (Behaviors.Terminates E0 (Int.repr {value})) /\\",
            f"  (forall beh, Behaviors.program_behaves (Asm.semantics tp) beh -> beh = Behaviors.Terminates E0 (Int.repr {value}))."]
    if stmt != want:
        raise Refused(f"row {m}: SemKAt.{thm}'s statement is not the one SemKRowC_{m}.v uses:\n  " + "\n  ".join(stmt))
    if e30 != "-":
        _, f, name = e30.split(".")
        where = [os.path.join(d, f + ".v") for d in E30_DIRS if os.path.isfile(os.path.join(d, f + ".v"))]
        if len(where) != 1:
            raise Refused(f"row {m}: E30 {e30}: {len(where)} files {f}.v in compose/ and certify/params/at/ (expected 1)")
        et = open(where[0], encoding="utf-8").read().split("\n")
        stmt = [f"Theorem {name} :",
                f"  RowC.Compiler.transf_clight_program HelperExports.{export}.prog = Errors.OK asm13."]
        if f"From LeanCodegenParams Require Import Endpoint_{m} RowVal_{m}." not in et:
            raise Refused(f"row {m}: E30 {e30}: {f}.v does not import Endpoint_{m} RowVal_{m}")
        if not any(et[i:i + 2] == stmt for i in range(len(et))):
            raise Refused(f"row {m}: E30 {e30}: {f}.v has no {stmt[0]!r} followed by {stmt[1]!r}")
    return row


def text(row):
    m, export, stage, thm, box, value, e30 = checked(row)
    t = TEMPLATE
    own = e30 == "-"
    for k, v in [("@E30DOC@", E30DOC_OWN if own else E30DOC_NAMED), ("@E30THM@", E30THM_OWN if own else ""),
                 ("@E30REQ@", "" if own else "\nRequire " + e30.rsplit(".", 1)[0] + "."),
                 ("@BACKBY@", "compose/semk-rowc.sh" if own else "the block that compiles " + e30.rsplit(".", 1)[0]),
                 ("@E30@", "e30_at_rowC" if own else e30), ("@ASM@", "asm13" if own else f"RowVal_{m}.asm13"),
                 ("@BOXID@", BOX_IDS[box]), ("@M@", m), ("@EXPORT@", export), ("@STAGE@", stage), ("@THEOREM@", thm),
                 ("@BOXMOD@", box.rsplit(".", 1)[0]), ("@BOXNAME@", box.rsplit(".", 1)[1]), ("@BOX@", box),
                 ("@VALUE@", value)]:
        t = t.replace(k, v)
    if "@" in t:
        raise Refused(f"row {m}: a placeholder is left")
    return t


def main(argv):
    if len(argv) != 2 or argv[1] not in ("gen", "check", "rows", "backrows", "e30mods",
                                         "backasm-gen", "backasm-check", "backasm-rows", "backasm-calls"):
        print(__doc__.strip().split("\n\n")[1], file=sys.stderr)
        return 2
    try:
        if argv[1].startswith("backasm-"):
            return backasm_main(argv[1])
        rows = table()
        if argv[1] == "rows":
            print(" ".join(r[0] for r in rows))
            return 0
        if argv[1] == "backrows":
            print(" ".join(r[0] for r in rows if r[6] == "-"))
            return 0
        if argv[1] == "e30mods":
            print(" ".join(f"{r[0]}:{r[6].split('.')[1]}" for r in rows if r[6] != "-"))
            return 0
        want = {f"SemKRowC_{r[0]}.v": text(r) for r in rows}
        if argv[1] == "gen":
            for f, t in want.items():
                with open(os.path.join(HERE, f), "w", encoding="utf-8") as fh:
                    fh.write(t)
            print(f"semkrowc: wrote {len(want)} file(s): {' '.join(want)}")
            return 0
        have = sorted(f for f in os.listdir(HERE) if re.fullmatch(r"SemKRowC_\w+\.v", f))
        extra = [f for f in have if f not in want]
        bad = [f for f in want if not os.path.isfile(os.path.join(HERE, f))
               or open(os.path.join(HERE, f), encoding="utf-8").read() != want[f]]
        for f in bad:
            print(f"semkrowc: FAIL {f} is not the generator's text for its line of semkrowc.txt")
        for f in extra:
            print(f"semkrowc: FAIL {f} has no line in semkrowc.txt")
        if bad or extra:
            return 1
        print(f"semkrowc: ok, {len(rows)} row(s) ({' '.join(r[0] for r in rows)}), {len(want)} file(s): 0 differ, 0 extra")
        return 0
    except Refused as e:
        print(f"semkrowc: FAILED: {e}")
        return 1


def backasm_main(mode):
    if mode == "backasm-calls":
        print(" ".join(r[0] for r in table()))
        return 0
    rows = backasm_rows()
    if mode == "backasm-rows":
        print(" ".join(m for m, _, _ in rows))
        return 0
    want = {f"BackAsm_{m}.v": backasm_text(m, c, r) for m, c, r in rows}
    calls = table()
    want.update({f"BackAsm_{r[0]}.v": backasm_calls_text(r, [m for m, _, _ in rows]) for r in calls})
    if mode == "backasm-gen":
        for f, t in want.items():
            with open(os.path.join(HERE, f), "w", encoding="utf-8") as fh:
                fh.write(t)
        print(f"semkrowc backasm: wrote {len(want)} file(s): {' '.join(want)}")
        return 0
    have = sorted(f for f in os.listdir(HERE) if re.fullmatch(r"BackAsm_\w+\.v", f))
    extra = [f for f in have if f not in want]
    bad = [f for f in want if not os.path.isfile(os.path.join(HERE, f))
           or open(os.path.join(HERE, f), encoding="utf-8").read() != want[f]]
    for f in bad:
        print(f"semkrowc backasm: FAIL {f} is not the generator's text for its row of certify's table or semkrowc.txt")
    for f in extra:
        print(f"semkrowc backasm: FAIL {f} has no row in certify's table or semkrowc.txt")
    if bad or extra:
        return 1
    print(f"semkrowc backasm: ok, {len(rows)} row(s) of certify's table ({' '.join(m for m, _, _ in rows)}) "
          f"and {len(calls)} of semkrowc.txt ({' '.join(r[0] for r in calls)}), {len(want)} file(s): 0 differ, 0 extra")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

(* Copyright (c) 2026 Robert Joseph George. All rights reserved.
   SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert
   Authors: Robert Joseph George *)

(** * A concrete instance of the condition of [SetterMain.setters_internal_of]

  compose/SetterMain.v constructs, from a Clight program [cq] and identifiers [k], the program
  [SetterMain.setters_of k cq] ([cq] with the definition at each setter's symbol replaced by
  its body before SimplLocals), and proves [SetterMain.setters_internal_of]:
  [setters_internal (fun _ => true) cq (setters_of k cq)] (all nine setters internal) wherever
  the boolean [SetterMain.setters_cond k cq] is [true].  This file gives a program and
  identifiers where [setters_cond] is [true], so the premise of [setters_internal_of] is
  satisfiable:

  - [k_export]: the identifiers of [CheckSetters1.setters_export1_ok] (ccomp-cert's Clight
    export of Setters.c, [ExportSetters.prog]) in the order of [SetterMain.setter_ids];
  - [setters_cond_export]: [setters_cond k_export export_cq = true] by evaluation, where
    [SetterMain.export_cq] is the export with the nine setters as externals of their
    signatures ([CallsAdmitted.ext_prog]);
  - [setters_of_export_internal]: [setters_internal (fun _ => true) export_cq (setters_of
    k_export export_cq)] ([setters_internal_of] at [setters_cond_export]);
  - [setters_of_export_not_volatile]: the constructed program has no volatile global variable
    (the other premise of [SetterMain.main_runs_terminates_setters] on [cq']), by evaluation;
  - [setters_of_export_defs]: the constructed program has the definitions of the export, by
    evaluation (the construction gives back the export's bodies);
  - [setters_cond_satisfiable]: the condition, the setters internal and the volatile check at
    one program and identifiers.

  Scope: one program, [export_cq], which is not a translation of a Lean program.  At a
  translation [setters_cond k cq] is [false]: a translation has neither lean.h's composites
  nor the setters' callees [lean_ctor_obj_cptr], [lean_to_ctor] and [lean_to_closure], which
  [setters1_ok] asks for in [setters_of k cq].  At a translation the premise of
  [main_runs_terminates_setters] is met by the selection of the setters a run calls instead
  ([SetterMain.wrapof_setters_internal] at wrapOf's field entry). *)

From compcert Require Import Coqlib AST Ctypes Clight.
Require Import Bridge.HelperSetters Bridge.HelperSetters1.
Require Bridge.ExportSetters Bridge.CheckSetters Bridge.ContractEntry Bridge.SetterMain.

(** The identifiers of [CheckSetters1.setters_export1_ok], in the order of the fields of
    [SetterMain.setter_ids]. *)
Definition k_export : SetterMain.setter_ids :=
  SetterMain.mk_setter_ids ExportSetters._o ExportSetters._t'1 ExportSetters.__884 ExportSetters.__891
    ExportSetters.__899 ExportSetters._m_rc ExportSetters._m_cs_sz ExportSetters._m_other ExportSetters._m_tag
    ExportSetters._m_header ExportSetters._m_header ExportSetters._m_fun ExportSetters._m_arity
    ExportSetters._m_num_fixed ExportSetters._m_objs ExportSetters._lean_ctor_obj_cptr
    ExportSetters._lean_to_closure ExportSetters._lean_to_ctor ExportSetters._o ExportSetters._t'1
    (map entry_ids CheckSetters.exported).

(** THE CONDITION HOLDS AT THE EXPORT: [setters_cond k_export export_cq] is [true], by
    evaluation ([setters1_ok] at the constructed program, each setter's symbol of [export_cq]
    the setter's external of the body's type, distinct names, and no other definition an
    external of a setter).  One program. *)
Lemma setters_cond_export : SetterMain.setters_cond k_export SetterMain.export_cq = true.
Proof. vm_compute. reflexivity. Qed.

(** [setters_internal_of] at the export: the constructed program has the nine setters
    internal.  One program. *)
Theorem setters_of_export_internal :
  SetterMain.setters_internal (fun _ => true) SetterMain.export_cq
    (SetterMain.setters_of k_export SetterMain.export_cq).
Proof. exact (SetterMain.setters_internal_of k_export SetterMain.export_cq setters_cond_export). Qed.

(** The constructed program has no volatile global variable, by evaluation.  One program. *)
Lemma setters_of_export_not_volatile :
  forallb ContractEntry.globdef_not_volatile
    (Ctypes.prog_defs (SetterMain.setters_of k_export SetterMain.export_cq)) = true.
Proof. vm_compute. reflexivity. Qed.

(** The constructed program has the definitions of ccomp-cert's export: at each setter's
    symbol [setters_of] puts back the export's own body, by evaluation.  One program. *)
Lemma setters_of_export_defs :
  Ctypes.prog_defs (SetterMain.setters_of k_export SetterMain.export_cq) = Ctypes.prog_defs ExportSetters.prog.
Proof. vm_compute. reflexivity. Qed.

(** NON-VACUITY OF [setters_internal_of]: at one program and identifiers the condition holds,
    and the constructed program has the nine setters internal and no volatile global variable
    (the two premises of [main_runs_terminates_setters] on [cq'], at the selection of all nine
    setters).  The program is the export with the setters external, not a translation. *)
Theorem setters_cond_satisfiable : exists k cq,
  SetterMain.setters_cond k cq = true /\
  SetterMain.setters_internal (fun _ => true) cq (SetterMain.setters_of k cq) /\
  forallb ContractEntry.globdef_not_volatile (Ctypes.prog_defs (SetterMain.setters_of k cq)) = true.
Proof.
  exists k_export, SetterMain.export_cq.
  exact (conj setters_cond_export (conj setters_of_export_internal setters_of_export_not_volatile)).
Qed.

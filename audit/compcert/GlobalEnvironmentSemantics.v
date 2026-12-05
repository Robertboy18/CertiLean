(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  CompCert 3.18 audit lemmas for generated function resolution.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
*)

Require Import Coqlib.
Require Import Maps.
Require Import Integers.
Require Import AST.
Require Import Globalenvs.
Require Import Values.
Require Import Memory.
Require Import Ctypes.
Require Import Clight.

(**
  Any Clight function definition is dereferenced by reference at its exact
  function type, yielding the canonical zero-offset function pointer.
*)
Lemma lean_fundef_dereference:
  forall (f: fundef) (m: mem) (b: block),
  deref_loc (type_of_fundef f) m b Ptrofs.zero Full
    (Vptr b Ptrofs.zero).
Proof.
  intros [f | ef args result convention] m b;
    simpl;
    apply deref_loc_reference;
    reflexivity.
Qed.

(**
  Membership in a duplicate-free program definition list determines the
  global symbol and function lookup used by Clight expression and call
  evaluation.
*)
Lemma lean_function_definition_resolution:
  forall (p: program) (id: ident) (f: fundef) (m: mem),
  list_norepet (prog_defs_names p) ->
  In (id, Gfun f) (prog_defs p) ->
  exists b,
    Genv.find_symbol (Genv.globalenv p) id = Some b /\
    deref_loc (type_of_fundef f) m b Ptrofs.zero Full
      (Vptr b Ptrofs.zero) /\
    Genv.find_funct (Genv.globalenv p) (Vptr b Ptrofs.zero) =
      Some f.
Proof.
  intros p id f m Hnames Hmember.
  pose proof
    (prog_defmap_norepet p id (Gfun f)
      Hnames Hmember) as Hmap.
  apply Genv.find_def_symbol in Hmap.
  destruct Hmap as (b & Hsymbol & Hdefinition).
  exists b.
  split.
  - exact Hsymbol.
  - split.
    + apply lean_fundef_dereference.
    + rewrite Genv.find_funct_find_funct_ptr.
      apply Genv.find_funct_ptr_iff.
      exact Hdefinition.
Qed.

(**
  The exact three-field package consumed by Lean's
  [ProgramGlobalEnvironmentLaws].
*)
Record lean_program_global_environment_laws (p: program) : Prop := {
  lean_program_function_definition_resolution:
    forall (id: ident) (f: fundef),
    list_norepet (prog_defs_names p) ->
    In (id, Gfun f) (prog_defs p) ->
    exists b,
      Genv.find_symbol (Genv.globalenv p) id = Some b /\
      Genv.find_funct_ptr (Genv.globalenv p) b =
        Some f;

  lean_program_fundef_dereference:
    forall (f: fundef) (m: mem) (b: block),
    deref_loc (type_of_fundef f) m b Ptrofs.zero Full
      (Vptr b Ptrofs.zero);

  lean_program_find_function_at_zero:
    forall (b: block),
    Genv.find_funct (Genv.globalenv p) (Vptr b Ptrofs.zero) =
      Genv.find_funct_ptr (Genv.globalenv p) b
}.

Theorem lean_program_global_environment_laws_checked:
  forall p, lean_program_global_environment_laws p.
Proof.
  intro p.
  constructor.
  - intros id f Hnames Hmember.
    pose proof
      (prog_defmap_norepet p id (Gfun f)
        Hnames Hmember) as Hmap.
    apply Genv.find_def_symbol in Hmap.
    destruct Hmap as (b & Hsymbol & Hdefinition).
    exists b.
    split.
    + exact Hsymbol.
    + apply Genv.find_funct_ptr_iff.
      exact Hdefinition.
  - intros.
    apply lean_fundef_dereference.
  - intros.
    apply Genv.find_funct_find_funct_ptr.
Qed.

(**
  Membership of a variable in a duplicate-free program definition list
  determines both its global symbol and its exact [globvar] metadata.
*)
Lemma lean_variable_definition_resolution:
  forall (p: program) (id: ident) (v: globvar type),
  list_norepet (prog_defs_names p) ->
  In (id, Gvar v) (prog_defs p) ->
  exists b,
    Genv.find_symbol (Genv.globalenv p) id = Some b /\
    Genv.find_var_info (Genv.globalenv p) b = Some v.
Proof.
  intros p id v Hnames Hmember.
  pose proof
    (prog_defmap_norepet p id (Gvar v)
      Hnames Hmember) as Hmap.
  apply Genv.find_def_symbol in Hmap.
  destruct Hmap as (b & Hsymbol & Hdefinition).
  exists b.
  split.
  - exact Hsymbol.
  - apply Genv.find_var_info_iff.
    exact Hdefinition.
Qed.

(**
  The global-variable lookup package corresponding to assembled Clight
  definition membership.
*)
Record lean_program_global_variable_environment_laws
    (p: program) : Prop := {
  lean_program_variable_definition_resolution:
    forall (id: ident) (v: globvar type),
    list_norepet (prog_defs_names p) ->
    In (id, Gvar v) (prog_defs p) ->
    exists b,
      Genv.find_symbol (Genv.globalenv p) id = Some b /\
      Genv.find_var_info (Genv.globalenv p) b = Some v
}.

Theorem lean_program_global_variable_environment_laws_checked:
  forall p, lean_program_global_variable_environment_laws p.
Proof.
  intro p.
  constructor.
  intros id v Hnames Hmember.
  apply lean_variable_definition_resolution;
    assumption.
Qed.

Print Assumptions lean_program_global_environment_laws_checked.
Print Assumptions
  lean_program_global_variable_environment_laws_checked.

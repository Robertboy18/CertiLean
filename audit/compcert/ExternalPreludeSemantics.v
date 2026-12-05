(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  Structural compiler laws for a prefix of external declarations.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
    target: x86_64-linux
*)

From Coq Require Import List String.
Require Import Errors AST RTL ValueAnalysis.

Import ListNotations.
Local Open Scope error_monad_scope.

Definition external_globdefs
    (Language: Type)
    (prelude: list (ident * external_function)) :
    list (ident * globdef (AST.fundef Language) unit) :=
  List.map
    (fun '(identifier, external) =>
      (identifier, Gfun (External external)))
    prelude.

Definition external_program
    (Language: Type)
    (prelude: list (ident * external_function))
    (public: list ident)
    (main_identifier: ident)
    (main_function: Language) :
    AST.program (AST.fundef Language) unit :=
  mkprogram
    (external_globdefs Language prelude ++
      [(main_identifier, Gfun (Internal main_function))])
    public
    main_identifier.

Section ExternalPrelude.

Variable F G: Type.

Lemma map_external_globdefs:
  forall
    (transf: AST.fundef F -> AST.fundef G)
    (preserves_external:
      forall external,
        transf (External external) = External external)
    prelude,
  List.map (transform_program_globdef transf)
    (external_globdefs F prelude) =
  external_globdefs G prelude.
Proof.
  intros transf preserves_external prelude.
  induction prelude as [| [identifier external] tail IH];
    simpl.
  - reflexivity.
  - rewrite preserves_external, IH.
    reflexivity.
Qed.

Theorem transform_program_external:
  forall
    (transf: AST.fundef F -> AST.fundef G)
    (preserves_external:
      forall external,
        transf (External external) = External external)
    prelude public main_identifier main_function target_function,
  transf (Internal main_function) = Internal target_function ->
  transform_program transf
    (external_program F
      prelude public main_identifier main_function) =
  external_program G
    prelude public main_identifier target_function.
Proof.
  intros transf preserves_external prelude public main_identifier
    main_function target_function transforms_main.
  unfold transform_program, external_program.
  simpl.
  rewrite List.map_app.
  rewrite map_external_globdefs by exact preserves_external.
  simpl.
  rewrite transforms_main.
  reflexivity.
Qed.

Lemma transf_globdefs_external:
  forall
    (transf: AST.fundef F -> res (AST.fundef G))
    (preserves_external:
      forall external,
        transf (External external) = OK (External external))
    prelude tail,
  transf_globdefs
      (fun _ definition => transf definition)
      (fun _ variable => OK variable)
      (external_globdefs F prelude ++ tail) =
  do transformed_tail <-
    transf_globdefs
      (fun _ definition => transf definition)
      (fun _ variable => OK variable)
      tail;
  OK (external_globdefs G prelude ++ transformed_tail).
Proof.
  intros transf preserves_external prelude.
  induction prelude as [| [identifier external] rest IH];
    intros tail; simpl.
  - destruct
      (transf_globdefs
        (fun _ definition => transf definition)
        (fun _ variable => OK variable)
        tail);
      reflexivity.
  - rewrite preserves_external.
    simpl.
    rewrite IH.
    destruct
      (transf_globdefs
        (fun _ definition => transf definition)
        (fun _ variable => OK variable)
        tail);
      reflexivity.
Qed.

Theorem transform_partial_program_external:
  forall
    (transf: AST.fundef F -> res (AST.fundef G))
    (preserves_external:
      forall external,
        transf (External external) = OK (External external))
    prelude public main_identifier main_function target_function,
  transf (Internal main_function) = OK (Internal target_function) ->
  transform_partial_program transf
    (external_program F
      prelude public main_identifier main_function) =
  OK
    (external_program G
      prelude public main_identifier target_function).
Proof.
  intros transf preserves_external prelude public main_identifier
    main_function target_function transforms_main.
  unfold transform_partial_program, transform_partial_program2,
    external_program.
  change
    ((match
      transf_globdefs
        (fun _ definition => transf definition)
        (fun _ variable => OK variable)
        (external_globdefs F prelude ++
          [(main_identifier, Gfun (Internal main_function))])
     with
     | OK transformed_definitions =>
         OK (mkprogram transformed_definitions public main_identifier)
     | Error message => Error message
     end) =
    OK
      (mkprogram
        (external_globdefs G prelude ++
          [(main_identifier, Gfun (Internal target_function))])
        public
        main_identifier)).
  rewrite
    (transf_globdefs_external
      transf preserves_external prelude
      [(main_identifier, Gfun (Internal main_function))]).
  simpl.
  rewrite transforms_main.
  reflexivity.
Qed.

Theorem transform_partial_program_external_error:
  forall
    (transf: AST.fundef F -> res (AST.fundef G))
    (preserves_external:
      forall external,
        transf (External external) = OK (External external))
    prelude public main_identifier main_function message,
  transf (Internal main_function) = Error message ->
  exists transformed_message,
  transform_partial_program transf
    (external_program F
      prelude public main_identifier main_function) =
  Error transformed_message.
Proof.
  intros transf preserves_external prelude public main_identifier
    main_function message transforms_main.
  unfold transform_partial_program, transform_partial_program2,
    external_program.
  exists
    (MSG "In function " ::
      CTX main_identifier ::
      MSG ": " ::
      message).
  change
    ((match
      transf_globdefs
        (fun _ definition => transf definition)
        (fun _ variable => OK variable)
        (external_globdefs F prelude ++
          [(main_identifier, Gfun (Internal main_function))])
     with
     | OK transformed_definitions =>
         OK (mkprogram transformed_definitions public main_identifier)
     | Error error_message => Error error_message
     end) =
    Error
      (MSG "In function " ::
        CTX main_identifier ::
        MSG ": " ::
        message)).
  rewrite
    (transf_globdefs_external
      transf preserves_external prelude
      [(main_identifier, Gfun (Internal main_function))]).
  simpl.
  rewrite transforms_main.
  reflexivity.
Qed.

End ExternalPrelude.

Lemma fold_external_globdefs_romem_empty:
  forall prelude,
  List.fold_left
      ValueAnalysis.alloc_global
      (external_globdefs RTL.function prelude)
      (Maps.PTree.empty ValueDomain.ablock) =
    Maps.PTree.empty ValueDomain.ablock.
Proof.
  intros prelude.
  induction prelude as [| [identifier external] rest IH];
    simpl.
  - reflexivity.
  - exact IH.
Qed.

Theorem rtl_external_program_romem_empty:
  forall prelude public main_identifier main_function,
  ValueAnalysis.romem_for
      (external_program RTL.function
        prelude public main_identifier main_function) =
    Maps.PTree.empty ValueDomain.ablock.
Proof.
  intros prelude public main_identifier main_function.
  change
    (List.fold_left
      ValueAnalysis.alloc_global
      (external_globdefs RTL.function prelude ++
        [(main_identifier, Gfun (Internal main_function))])
      (Maps.PTree.empty ValueDomain.ablock) =
    Maps.PTree.empty ValueDomain.ablock).
  rewrite List.fold_left_app.
  rewrite fold_external_globdefs_romem_empty.
  simpl.
  reflexivity.
Qed.

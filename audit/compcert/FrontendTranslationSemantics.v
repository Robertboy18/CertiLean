(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  Reusable per-definition composition for CompCert 3.18's
  Clight-to-Csharpminor and Csharpminor-to-Cminor translations.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
    target: x86_64-linux
*)

Require Import Errors AST Ctypes Clight Csharpminor Cminor.
Require Import Cshmgen Cminorgen.
Require Import BackendInvocationSemantics.

Inductive cshmgen_program_trace
    (composites : Ctypes.composite_env) :
    list (AST.ident * AST.globdef Clight.fundef Ctypes.type) ->
    list (AST.ident * AST.globdef Csharpminor.fundef unit) ->
    Prop :=
  | cshmgen_trace_nil :
      cshmgen_program_trace composites nil nil
  | cshmgen_trace_internal :
      forall identifier source target source_rest target_rest,
        Cshmgen.transl_function composites source =
          OK target ->
        cshmgen_program_trace
          composites
          source_rest
          target_rest ->
        cshmgen_program_trace
          composites
          ((identifier, AST.Gfun (Ctypes.Internal source)) ::
            source_rest)
          ((identifier, AST.Gfun (AST.Internal target)) ::
            target_rest)
  | cshmgen_trace_external :
      forall identifier external arguments result convention
        source_rest target_rest,
        AST.ef_sig external =
          Ctypes.signature_of_type
            arguments
            result
            convention ->
        cshmgen_program_trace
          composites
          source_rest
          target_rest ->
        cshmgen_program_trace
          composites
          ((identifier,
              AST.Gfun
                (Ctypes.External
                  external
                  arguments
                  result
                  convention)) ::
            source_rest)
          ((identifier, AST.Gfun (AST.External external)) ::
            target_rest)
  | cshmgen_trace_variable :
      forall identifier variable source_rest target_rest,
        cshmgen_program_trace
          composites
          source_rest
          target_rest ->
        cshmgen_program_trace
          composites
          ((identifier, AST.Gvar variable) :: source_rest)
          ((identifier,
              AST.Gvar
                (AST.mkglobvar
                  tt
                  variable.(AST.gvar_init)
                  variable.(AST.gvar_readonly)
                  variable.(AST.gvar_volatile))) ::
            target_rest).

Lemma cshmgen_program_trace_sound:
    forall composites source target,
      cshmgen_program_trace composites source target ->
      AST.transf_globdefs
          (Cshmgen.transl_fundef composites)
          Cshmgen.transl_globvar
          source =
        OK target.
Proof.
  intros composites source target trace.
  induction trace as
      [
      | identifier source target source_rest target_rest
          equation trace induction_hypothesis
      | identifier external arguments result convention
          source_rest target_rest signature trace induction_hypothesis
      | identifier variable source_rest target_rest
          trace induction_hypothesis
      ].
  - reflexivity.
  - cbn.
    rewrite equation.
    rewrite induction_hypothesis.
    reflexivity.
  - cbn.
    destruct
      (AST.signature_eq
        (AST.ef_sig external)
        (Ctypes.signature_of_type arguments result convention))
      as [equal | unequal].
    + rewrite induction_hypothesis.
      reflexivity.
    + exact (False_rect _ (unequal signature)).
  - cbn.
    rewrite induction_hypothesis.
    reflexivity.
Qed.

Theorem cshmgen_program_of_trace:
    forall (source : Clight.program) target_definitions,
      cshmgen_program_trace
        source.(Ctypes.prog_comp_env)
        source.(AST.prog_defs)
        target_definitions ->
      Cshmgen.transl_program source =
        OK
          (AST.mkprogram
            target_definitions
            source.(AST.prog_public)
            source.(AST.prog_main)).
Proof.
  intros
    [ source_definitions
      source_public
      source_main
      source_types
      source_composites
      source_composites_equation
    ]
    target_definitions
    trace.
  cbn in trace |- *.
  unfold Cshmgen.transl_program.
  unfold AST.transform_partial_program2.
  change
    (bind
      (AST.transf_globdefs
        (Cshmgen.transl_fundef source_composites)
        Cshmgen.transl_globvar
        source_definitions)
      (fun translated_definitions =>
        OK
          (AST.mkprogram
            translated_definitions
            source_public
            source_main)) =
      OK
        (AST.mkprogram
          target_definitions
          source_public
          source_main)).
  rewrite
    (cshmgen_program_trace_sound
      source_composites
      source_definitions
      target_definitions
      trace).
  reflexivity.
Qed.

Theorem cminorgen_program_of_trace:
    forall (source : Csharpminor.program) target_definitions,
      partial_fundef_program_trace
        Cminorgen.transl_function
        source.(AST.prog_defs)
        target_definitions ->
      Cminorgen.transl_program source =
        OK
          (AST.mkprogram
            target_definitions
            source.(AST.prog_public)
            source.(AST.prog_main)).
Proof.
  intros source target_definitions trace.
  unfold Cminorgen.transl_program, Cminorgen.transl_fundef.
  apply transform_partial_program_of_trace.
  exact trace.
Qed.

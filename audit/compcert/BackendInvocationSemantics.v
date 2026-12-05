(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  Reusable composition lemmas for the externally implemented helpers in
  CompCert 3.18's RTL-to-Linear backend.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
    target: x86_64-linux
*)

Require Import Errors AST RTLtyping Allocation Linearize.

Local Open Scope error_monad_scope.

Section PARTIAL_FUNDEF_PROGRAM_TRACE.

Context {A B V : Type}.
Variable transf : A -> res B.

Inductive partial_fundef_program_trace :
    list (ident * globdef (fundef A) V) ->
    list (ident * globdef (fundef B) V) ->
    Prop :=
  | partial_fundef_trace_nil :
      partial_fundef_program_trace nil nil
  | partial_fundef_trace_internal :
      forall identifier source target source_rest target_rest,
        transf source = OK target ->
        partial_fundef_program_trace source_rest target_rest ->
        partial_fundef_program_trace
          ((identifier, Gfun (Internal source)) :: source_rest)
          ((identifier, Gfun (Internal target)) :: target_rest)
  | partial_fundef_trace_external :
      forall identifier external source_rest target_rest,
        partial_fundef_program_trace source_rest target_rest ->
        partial_fundef_program_trace
          ((identifier, Gfun (External external)) :: source_rest)
          ((identifier, Gfun (External external)) :: target_rest)
  | partial_fundef_trace_variable :
      forall identifier variable source_rest target_rest,
        partial_fundef_program_trace source_rest target_rest ->
        partial_fundef_program_trace
          ((identifier, Gvar variable) :: source_rest)
          ((identifier, Gvar variable) :: target_rest).

Lemma partial_fundef_program_trace_sound:
    forall source target,
      partial_fundef_program_trace source target ->
      transf_globdefs
          (fun _ definition =>
            transf_partial_fundef transf definition)
          (fun _ variable => OK variable)
          source =
        OK target.
Proof.
  intros source target trace.
  induction trace.
  - reflexivity.
  - cbn.
    rewrite H.
    rewrite IHtrace.
    reflexivity.
  - cbn.
    rewrite IHtrace.
    reflexivity.
  - destruct variable.
    cbn.
    rewrite IHtrace.
    reflexivity.
Qed.

Lemma transform_partial_program_of_trace:
    forall (source : program (fundef A) V) target_definitions,
      partial_fundef_program_trace
        source.(prog_defs)
        target_definitions ->
      transform_partial_program
          (transf_partial_fundef transf)
          source =
        OK
          (mkprogram
            target_definitions
            source.(prog_public)
            source.(prog_main)).
Proof.
  intros source target_definitions trace.
  unfold transform_partial_program, transform_partial_program2.
  rewrite
    (partial_fundef_program_trace_sound
      source.(prog_defs)
      target_definitions
      trace).
  reflexivity.
Qed.

End PARTIAL_FUNDEF_PROGRAM_TRACE.

Record allocation_function_invocation
    (source : RTL.function) : Type := {
  allocation_target : LTL.function;
  allocation_environment : RTLtyping.regenv;
  allocation_analysis : Maps.PMap.t Allocation.LEq.t;
  allocation_type_function_eq :
    RTLtyping.type_function source =
      OK allocation_environment;
  allocation_regalloc_eq :
    Allocation.regalloc source =
      OK allocation_target;
  allocation_analyze_eq :
    Allocation.analyze
        source
        allocation_environment
        (Allocation.pair_codes source allocation_target) =
      Some allocation_analysis;
  allocation_check_entrypoints_eq :
    Allocation.check_entrypoints
        source
        allocation_target
        allocation_environment
        (Allocation.pair_codes source allocation_target)
        allocation_analysis =
      OK tt
}.

Arguments allocation_target {source} _.

Lemma allocation_function_invocation_sound:
    forall source
      (invocation : allocation_function_invocation source),
      Allocation.transf_function source =
        OK invocation.(allocation_target).
Proof.
  intros source invocation.
  destruct invocation as
    [target environment analysis
      Htype Hregalloc Hanalyze Hentrypoints].
  cbn.
  unfold Allocation.transf_function.
  rewrite Htype.
  rewrite Hregalloc.
  unfold Allocation.check_function.
  rewrite Hanalyze.
  rewrite Hentrypoints.
  reflexivity.
Qed.

Inductive allocation_program_invocations :
    list (ident * globdef RTL.fundef unit) ->
    list (ident * globdef LTL.fundef unit) ->
    Prop :=
  | allocation_invocations_nil :
      allocation_program_invocations nil nil
  | allocation_invocations_internal :
      forall identifier source
        (invocation : allocation_function_invocation source)
        source_rest target_rest,
        allocation_program_invocations source_rest target_rest ->
        allocation_program_invocations
          ((identifier, Gfun (Internal source)) :: source_rest)
          ((identifier,
              Gfun
                (Internal
                  invocation.(allocation_target))) ::
            target_rest)
  | allocation_invocations_external :
      forall identifier external source_rest target_rest,
        allocation_program_invocations source_rest target_rest ->
        allocation_program_invocations
          ((identifier, Gfun (External external)) :: source_rest)
          ((identifier, Gfun (External external)) :: target_rest)
  | allocation_invocations_variable :
      forall identifier variable source_rest target_rest,
        allocation_program_invocations source_rest target_rest ->
        allocation_program_invocations
          ((identifier, Gvar variable) :: source_rest)
          ((identifier, Gvar variable) :: target_rest).

Lemma allocation_program_invocations_trace:
    forall source target,
      allocation_program_invocations source target ->
      partial_fundef_program_trace
        Allocation.transf_function
        source
        target.
Proof.
  intros source target invocations.
  induction invocations.
  - constructor.
  - apply partial_fundef_trace_internal.
    + apply allocation_function_invocation_sound.
    + exact IHinvocations.
  - apply partial_fundef_trace_external.
    exact IHinvocations.
  - apply partial_fundef_trace_variable.
    exact IHinvocations.
Qed.

Theorem allocation_program_of_invocations:
    forall (source : RTL.program) target_definitions,
      allocation_program_invocations
        source.(prog_defs)
        target_definitions ->
      Allocation.transf_program source =
        OK
          (mkprogram
            target_definitions
            source.(prog_public)
            source.(prog_main)).
Proof.
  intros source target_definitions invocations.
  unfold Allocation.transf_program, Allocation.transf_fundef.
  apply transform_partial_program_of_trace.
  exact
    (allocation_program_invocations_trace
      source.(prog_defs)
      target_definitions
      invocations).
Qed.

Record linearize_function_invocation
    (source : LTL.function) : Type := {
  linearize_reachability : Maps.PMap.t bool;
  linearize_enumeration : list LTL.node;
  linearize_nodes : Linearize.Nodeset.t;
  linearize_reachable_aux_eq :
    Linearize.reachable_aux source =
      Some linearize_reachability;
  linearize_enumerate_aux_eq :
    Linearize.enumerate_aux
        source
        linearize_reachability =
      linearize_enumeration;
  linearize_nodeset_of_list_eq :
    Linearize.nodeset_of_list
        linearize_enumeration
        Linearize.Nodeset.empty =
      OK linearize_nodes;
  linearize_check_reachable_eq :
    Linearize.check_reachable
        source
        linearize_reachability
        linearize_nodes =
      true
}.

Arguments linearize_reachability {source} _.
Arguments linearize_enumeration {source} _.
Arguments linearize_nodes {source} _.

Definition linearize_invocation_target
    (source : LTL.function)
    (invocation : linearize_function_invocation source) :
    Linear.function :=
  Linear.mkfunction
    source.(LTL.fn_sig)
    source.(LTL.fn_stacksize)
    (Linearize.add_branch
      source.(LTL.fn_entrypoint)
      (Linearize.linearize_body
        source
        invocation.(linearize_enumeration))).

Lemma linearize_function_invocation_sound:
    forall source
      (invocation : linearize_function_invocation source),
      Linearize.transf_function source =
        OK (linearize_invocation_target source invocation).
Proof.
  intros source invocation.
  destruct invocation as
    [reachability enumeration nodes
      Hreachable Henumerate Hnodes Hcheck].
  unfold linearize_invocation_target.
  cbn.
  unfold Linearize.transf_function, Linearize.enumerate.
  unfold Linearize.reachable.
  rewrite Hreachable.
  rewrite Henumerate.
  rewrite Hnodes.
  cbn [Errors.bind].
  rewrite Hcheck.
  reflexivity.
Qed.

Inductive linearize_program_invocations :
    list (ident * globdef LTL.fundef unit) ->
    list (ident * globdef Linear.fundef unit) ->
    Prop :=
  | linearize_invocations_nil :
      linearize_program_invocations nil nil
  | linearize_invocations_internal :
      forall identifier source
        (invocation : linearize_function_invocation source)
        source_rest target_rest,
        linearize_program_invocations source_rest target_rest ->
        linearize_program_invocations
          ((identifier, Gfun (Internal source)) :: source_rest)
          ((identifier,
              Gfun
                (Internal
                  (linearize_invocation_target
                    source
                    invocation))) ::
            target_rest)
  | linearize_invocations_external :
      forall identifier external source_rest target_rest,
        linearize_program_invocations source_rest target_rest ->
        linearize_program_invocations
          ((identifier, Gfun (External external)) :: source_rest)
          ((identifier, Gfun (External external)) :: target_rest)
  | linearize_invocations_variable :
      forall identifier variable source_rest target_rest,
        linearize_program_invocations source_rest target_rest ->
        linearize_program_invocations
          ((identifier, Gvar variable) :: source_rest)
          ((identifier, Gvar variable) :: target_rest).

Lemma linearize_program_invocations_trace:
    forall source target,
      linearize_program_invocations source target ->
      partial_fundef_program_trace
        Linearize.transf_function
        source
        target.
Proof.
  intros source target invocations.
  induction invocations.
  - constructor.
  - apply partial_fundef_trace_internal.
    + apply linearize_function_invocation_sound.
    + exact IHinvocations.
  - apply partial_fundef_trace_external.
    exact IHinvocations.
  - apply partial_fundef_trace_variable.
    exact IHinvocations.
Qed.

Theorem linearize_program_of_invocations:
    forall (source : LTL.program) target_definitions,
      linearize_program_invocations
        source.(prog_defs)
        target_definitions ->
      Linearize.transf_program source =
        OK
          (mkprogram
            target_definitions
            source.(prog_public)
            source.(prog_main)).
Proof.
  intros source target_definitions invocations.
  unfold Linearize.transf_program, Linearize.transf_fundef.
  apply transform_partial_program_of_trace.
  exact
    (linearize_program_invocations_trace
      source.(prog_defs)
      target_definitions
      invocations).
Qed.

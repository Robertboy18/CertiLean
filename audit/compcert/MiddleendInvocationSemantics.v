(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(*
  Reusable invocation composition for CompCert 3.18 instruction selection
  and RTL generation.

  This file is tested against:

    tag:    v3.18
    commit: 14d616046360a0b2611ebdfc2f98368af402e1f7
    Rocq:   9.2.0
    target: x86_64-linux
*)

Require Import Coqlib Maps Errors AST Cminor CminorSel RTL.
Require Import SplitLong Selection RTLgen.
Require Import BackendInvocationSemantics.

Inductive selection_helper_globdef_relation :
    AST.globdef Cminor.fundef unit ->
    AST.globdef Cminor.fundef unit ->
    Prop :=
  | selection_helper_internal :
      forall left right,
        selection_helper_globdef_relation
          (AST.Gfun (AST.Internal left))
          (AST.Gfun (AST.Internal right))
  | selection_helper_external :
      forall external,
        selection_helper_globdef_relation
          (AST.Gfun (AST.External external))
          (AST.Gfun (AST.External external))
  | selection_helper_variable :
      forall left right,
        selection_helper_globdef_relation
          (AST.Gvar left)
          (AST.Gvar right).

Definition selection_helper_filter
    (definition : option (AST.globdef Cminor.fundef unit)) :
    option (AST.globdef Cminor.fundef unit) :=
  match definition with
  | Some definition =>
      if Selection.globdef_of_interest definition
      then Some definition
      else None
  | None => None
  end.

Lemma selection_record_globdefs_get:
    forall definitions identifier,
      (Selection.record_globdefs definitions)!identifier =
        selection_helper_filter (definitions!identifier).
Proof.
  intros definitions identifier.
  unfold Selection.record_globdefs.
  set
    (step :=
      fun selected key definition =>
        if Selection.globdef_of_interest definition
        then Maps.PTree.set key definition selected
        else selected).
  set
    (invariant :=
      fun source selected =>
        forall key,
          selected!key =
            selection_helper_filter (source!key)).
  assert
    (holds :
      invariant
        definitions
        (Maps.PTree.fold
          step
          definitions
          (Maps.PTree.empty
            (AST.globdef Cminor.fundef unit)))).
  {
    apply Maps.PTree_Properties.fold_rec.
    - unfold invariant.
      intros source equivalent selected equivalence hypothesis key.
      transitivity (selection_helper_filter (source!key)).
      + apply hypothesis.
      + apply f_equal.
        apply equivalence.
    - unfold invariant.
      intro key.
      rewrite ! Maps.PTree.gempty.
      reflexivity.
    - unfold invariant.
      intros source selected key definition missing present hypothesis query.
      unfold step.
      destruct (Selection.globdef_of_interest definition) eqn:interesting.
      + rewrite ! Maps.PTree.gsspec.
        destruct (peq query key) as [same | different].
        * subst query.
          unfold selection_helper_filter.
          rewrite interesting.
          reflexivity.
        * apply hypothesis.
      + rewrite Maps.PTree.gsspec.
        destruct (peq query key) as [same | different].
        * subst query.
          transitivity (selection_helper_filter (source!key)).
          -- apply hypothesis.
          -- transitivity (selection_helper_filter None).
             ++ apply f_equal.
                exact missing.
             ++ unfold selection_helper_filter.
                rewrite interesting.
                reflexivity.
        * apply hypothesis.
  }
  exact (holds identifier).
Qed.

Lemma selection_helper_globdef_relation_interest:
    forall left right,
      selection_helper_globdef_relation left right ->
      selection_helper_filter (Some left) =
        selection_helper_filter (Some right).
Proof.
  intros left right relation.
  destruct relation.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma selection_record_globdefs_related:
    forall left right,
      Coqlib.list_forall2
        (fun left_definition right_definition =>
          fst left_definition = fst right_definition /\
          selection_helper_globdef_relation
            (snd left_definition)
            (snd right_definition))
        left
        right ->
      Selection.record_globdefs
          (Maps.PTree_Properties.of_list left) =
        Selection.record_globdefs
          (Maps.PTree_Properties.of_list right).
Proof.
  intros left right relation.
  apply Maps.PTree.extensionality.
  intro identifier.
  rewrite ! selection_record_globdefs_get.
  pose proof
    (Maps.PTree_Properties.of_list_related
      (A := AST.globdef Cminor.fundef unit)
      (B := AST.globdef Cminor.fundef unit)
      selection_helper_globdef_relation
      identifier
      relation) as definitions_relation.
  destruct
      ((Maps.PTree_Properties.of_list left)!identifier)
      as [left_definition |] eqn:left_lookup;
    destruct
      ((Maps.PTree_Properties.of_list right)!identifier)
      as [right_definition |] eqn:right_lookup;
    inversion definitions_relation; subst.
  - transitivity
      (selection_helper_filter (Some left_definition)).
    + apply f_equal.
      exact left_lookup.
    + transitivity
        (selection_helper_filter (Some right_definition)).
      * apply selection_helper_globdef_relation_interest.
        assumption.
      * symmetry.
        apply f_equal.
        exact right_lookup.
  - transitivity (selection_helper_filter None).
    + apply f_equal.
      exact left_lookup.
    + symmetry.
      apply f_equal.
      exact right_lookup.
Qed.

Definition selection_helper_shallow_fundef
    {A : Type}
    (replacement : Cminor.function)
    (definition : AST.fundef A) :
    Cminor.fundef :=
  match definition with
  | AST.Internal _ => AST.Internal replacement
  | AST.External external => AST.External external
  end.

Definition selection_helper_shallow_program
    {A : Type}
    (replacement : Cminor.function)
    (source : AST.program (AST.fundef A) unit) :
    Cminor.program :=
  AST.transform_program
    (selection_helper_shallow_fundef replacement)
    source.

Lemma partial_fundef_trace_selection_helper_relation:
    forall (A : Type)
      (translation : A -> Errors.res Cminor.function)
      source target
      (replacement : Cminor.function),
      partial_fundef_program_trace translation source target ->
      Coqlib.list_forall2
        (fun target_definition shallow_definition =>
          fst target_definition = fst shallow_definition /\
          selection_helper_globdef_relation
            (snd target_definition)
            (snd shallow_definition))
        target
        (List.map
          (AST.transform_program_globdef
            (selection_helper_shallow_fundef replacement))
          source).
Proof.
  intros A translation source target replacement trace.
  induction trace.
  - constructor.
  - cbn.
    constructor.
    + split.
      * reflexivity.
      * constructor.
    + exact IHtrace.
  - cbn.
    constructor.
    + split.
      * reflexivity.
      * constructor.
    + exact IHtrace.
  - cbn.
    constructor.
    + split.
      * reflexivity.
      * constructor.
    + exact IHtrace.
Qed.

Theorem selection_get_helpers_of_trace:
    forall (A : Type)
      (translation : A -> Errors.res Cminor.function)
      (source : AST.program (AST.fundef A) unit)
      target_definitions
      (replacement : Cminor.function),
      partial_fundef_program_trace
        translation
        source.(AST.prog_defs)
        target_definitions ->
      Selection.get_helpers
          (AST.prog_defmap
            (AST.mkprogram
              target_definitions
              source.(AST.prog_public)
              source.(AST.prog_main))) =
        Selection.get_helpers
          (AST.prog_defmap
            (selection_helper_shallow_program replacement source)).
Proof.
  intros A translation source target_definitions replacement trace.
  assert
    (recorded_definitions :
      Selection.record_globdefs
          (AST.prog_defmap
            (AST.mkprogram
              target_definitions
              source.(AST.prog_public)
              source.(AST.prog_main))) =
        Selection.record_globdefs
          (AST.prog_defmap
            (selection_helper_shallow_program replacement source))).
  {
    change
      (Selection.record_globdefs
          (Maps.PTree_Properties.of_list target_definitions) =
        Selection.record_globdefs
          (Maps.PTree_Properties.of_list
            (List.map
              (AST.transform_program_globdef
                (selection_helper_shallow_fundef replacement))
              source.(AST.prog_defs)))).
    apply selection_record_globdefs_related.
    exact
      (partial_fundef_trace_selection_helper_relation
        A
        translation
        source.(AST.prog_defs)
        target_definitions
        replacement
        trace).
  }
  unfold Selection.get_helpers.
  rewrite recorded_definitions.
  reflexivity.
Qed.

Record selection_program_invocation
    (source : Cminor.program) : Type := {
  selection_helpers : SplitLong.helper_functions;
  selection_helpers_eq :
    Selection.get_helpers (AST.prog_defmap source) =
      Errors.OK selection_helpers;
  selection_target_definitions :
    list (AST.ident * AST.globdef CminorSel.fundef unit);
  selection_definitions_trace :
    partial_fundef_program_trace
      (Selection.sel_function
        (AST.prog_defmap source)
        selection_helpers)
      source.(AST.prog_defs)
      selection_target_definitions
}.

Arguments selection_target_definitions {source} _.

Theorem selection_program_of_invocation:
    forall source
      (invocation : selection_program_invocation source),
      Selection.sel_program source =
        Errors.OK
          (AST.mkprogram
            invocation.(selection_target_definitions)
            source.(AST.prog_public)
            source.(AST.prog_main)).
Proof.
  intros source invocation.
  destruct invocation as
    [helpers helpers_equation target_definitions trace].
  cbn.
  unfold Selection.sel_program.
  rewrite helpers_equation.
  unfold Selection.sel_fundef.
  apply transform_partial_program_of_trace.
  exact trace.
Qed.

Theorem rtlgen_program_of_trace:
    forall (source : CminorSel.program) target_definitions,
      partial_fundef_program_trace
        RTLgen.transl_function
        source.(AST.prog_defs)
        target_definitions ->
      RTLgen.transl_program source =
        Errors.OK
          (AST.mkprogram
            target_definitions
            source.(AST.prog_public)
            source.(AST.prog_main)).
Proof.
  intros source target_definitions trace.
  unfold RTLgen.transl_program, RTLgen.transl_fundef.
  apply transform_partial_program_of_trace.
  exact trace.
Qed.

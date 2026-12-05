(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** (B1) Four fields of [CheckAtTwins] (audit/bridge/h/b1/CheckB.v:125) over the generated twins, each
    with its relation PROVED.

    The twins are the generated row twins [hrow2/B1HC19.v] (the generator's output, md5 ebb8a1853a6a), through
    [BoxT19.v]: the dependency-closure extract of B1HC19.v (320 of its 4107 definition groups, in
    B1HC19.v's order, every group with B1HC19.v's text) for 21 roots: the 11 relations and decoders this file
    uses, [CheckedProgram.input__R] (whose closure brings [Clight.ProgramInput__B] and its decoder, the [PInputB] of
    [CheckAtTwins]), and the 9 twins that b1/BoxCheckAt.v's [progInB] uses ([Program.assembled],
    [HeaderBoundary.withoutDefined], [LoweredTranslationUnit.definitions], [Evaluation.lowered],
    [Evaluation.Valid.strings], [lp64Helpers], [Closing.Input.inlineClosure] and [filtered], the decoder of
    [HeaderBoundary]).  The generator's LCNF Alt/FunDecl/Cases/Code Inductive takes its proof-field helpers over the
    earlier fields only, so no group needs another text.  The
    extract [BoxT9.v] (of B1HC9.v) is compiled by run.sh boxtw.

    Fields given here, for every argument (every program, not a row):
    - [routeB] = the generated [Certificate.route__B] (a projection of the twin certificate), [routeB__R] = the generated
      [Certificate.route__R];
    - [routeCheckAtB] = the generated [routeCheckAt__B], [routeCheckAtB__R] = the generated [routeCheckAt__R] at the field's
      map [CheckB_listmap] (the same body as the generated [List_inst1__map]).  Its body cases on the twin route;
      both branches compute the imported checks at DECODED arguments (the fragment branch through the generated
      [inputCheckAt__B], whose body calls [Closing.Input.checkWithoutNumbers] at the decoded input; the
      module branch [moduleCheck], [typedCheck], [memberCheck] and [Input.program] at [dec input]), so its
      relation is proved but it computes no faster than [routeCheckAt] itself;
    - [identB] and [fnB], written here: [Closing.Input.identifier] and [Closing.Input.function]
      (LeanCodegen/EndToEnd/Closing.lean:153-178) are [sourceIdentifier (FunctionDefinition.name
      (FunctionEvaluation.definition fe))] and [LoweredFunction.function (FunctionEvaluation.lowered fe)] at
      [fe := evaluation.definitions[index]'index_lt] ([Closing.Input.functionEvaluation]).  The generator
      refuses [functionEvaluation] (List.brecOn with a dependent motive, ref9.json); [BoxT_fe] is it over the
      twins: the imported [GetElem.getElem] of the twin list [definitions__B (evaluation__B iB)] at
      [lit (index__B iB)], with the bound transported from the decoded input's [index_lt] along the generated
      [index__R], [evaluation__R] and [definitions__R].  [BoxT_fe__R] is its relation, from [BoxT_getElem_map]
      (decoding commutes with indexing, for every list and index).  [fnB] is projections of [BoxT_fe iB];
      [identB] applies the generated [sourceIdentifier__B], whose body decodes the name ([dec__String]).

    Not given here: [inputB] ([Certificate.input?] is [inputOf] over [evaluate], which reaches
    [EnvironmentRecord.toEmitEnvironment], a function value built from a table; the generator refuses it) and
    [progInB].  b1/BoxCheckAt.v builds [progInB] over the generated twins for every pair of header twins and proves its
    relation, and states the three missing twins ([inputB] and the header constants [lp64Header] and
    [lp64InlineClosureHeader], whose generated text the generator refuses at its size bound) as the exact goals of
    a Module Type; its functor turns any instance of them into a [CheckAtTwins] module.

    No axiom, no Parameter, no [vm_compute], no [native_compute]. *)
From LeanImport Require Import Lean.
From Stdlib Require Import NArith.
Require Import HB1.Lit.
Require Import HRow.H1.
Require Import HB1.CheckB.
Require Import HB1.BoxT19.
Local Close Scope lean_scope.
Unset Primitive Projections.
Unset Asymmetric Patterns.
Set Printing Width 200.

(** Abbreviations (no new constant). *)
Local Notation FE := LeanCodegen_EndToEnd_FunctionEvaluation.
Local Notation FEB := LeanCodegen_EndToEnd_FunctionEvaluation__B.
Local Notation decFE := dec__LeanCodegen_EndToEnd_FunctionEvaluation.
Local Notation InB := LeanCodegen_EndToEnd_Closing_Input__B.
Local Notation decIn := dec__LeanCodegen_EndToEnd_Closing_Input.
Local Notation evB := LeanCodegen_EndToEnd_Closing_Input_evaluation__B.
Local Notation idxB := LeanCodegen_EndToEnd_Closing_Input_index__B.
Local Notation defsB := LeanCodegen_EndToEnd_Evaluation_definitions__B.
Local Notation ltN a b := (@LT_lt_inst1 Nat instLTNat a b).

(** The imported [GetElem.getElem] of a list at an index below its length ([xs[i]'h]). *)
Definition BoxT_get (A : Type) (l : @List_inst1 A) (k : Nat) (h : ltN k (@List_length_inst1 A l)) : A :=
  @GetElem_getElem_inst7 (@List_inst1 A) Nat A (fun (v_as : @List_inst1 A) (v_i : Nat) => ltN v_i (@List_length_inst1 A v_as))
    (@List_instGetElemNatLtLength_inst1 A) l k h.

(** Mapping keeps the length, for every list. *)
Fixpoint BoxT_length_map (A B : Type) (f : A -> B) (l : @List_inst1 A) {struct l} :
    Logic.eq (@List_length_inst1 B (List_inst1__map A B f l)) (@List_length_inst1 A l) :=
  match l return Logic.eq (@List_length_inst1 B (List_inst1__map A B f l)) (@List_length_inst1 A l) with
  | @List_nil_inst1 _ => Logic.eq_refl
  | @List_cons_inst1 _ _ t => Logic.f_equal Nat_succ (BoxT_length_map A B f t)
  end.

(** Mapping commutes with indexing, for every list, index and bounds. *)
Lemma BoxT_getElem_map : forall (A B : Type) (f : A -> B) (l : @List_inst1 A) (k : Nat) (h : ltN k (@List_length_inst1 A l))
    (h2 : ltN k (@List_length_inst1 B (List_inst1__map A B f l))),
    Logic.eq (f (BoxT_get A l k h)) (BoxT_get B (List_inst1__map A B f l) k h2).
Proof.
  fix IH 4. intros A B f l k h h2. destruct l as [|y t].
  - destruct (@Nat_not_lt_zero k h).
  - destruct k as [|j].
    + reflexivity.
    + exact (IH A B f t j (@Nat_le_of_succ_le_succ _ _ h) (@Nat_le_of_succ_le_succ _ _ h2)).
Qed.

(** Indexing equal lists at equal indices gives equal elements (the bounds are proofs of a [SProp]). *)
Definition BoxT_getElem_congr (A : Type) (l l' : @List_inst1 A) (k k' : Nat) (el : Logic.eq l l')
    (ek : Logic.eq k k') :
    forall (h : ltN k (@List_length_inst1 A l)) (h' : ltN k' (@List_length_inst1 A l')), Logic.eq (BoxT_get A l k h) (BoxT_get A l' k' h') :=
  match el in Logic.eq _ l1
    return forall (h : ltN k (@List_length_inst1 A l)) (h' : ltN k' (@List_length_inst1 A l1)), Logic.eq (BoxT_get A l k h) (BoxT_get A l1 k' h')
  with
  | Logic.eq_refl =>
      match ek in Logic.eq _ k1
        return forall (h : ltN k (@List_length_inst1 A l)) (h' : ltN k1 (@List_length_inst1 A l)), Logic.eq (BoxT_get A l k h) (BoxT_get A l k1 h')
      with
      | Logic.eq_refl => fun _ _ => Logic.eq_refl
      end
  end.

(** A bound moves along equalities of both sides. *)
Definition BoxT_ltT (a a' b b' : Nat) (ea : Logic.eq a a') (eb : Logic.eq b b') (h : ltN a b) : ltN a' b' :=
  match ea in Logic.eq _ x return ltN x b' with
  | Logic.eq_refl => match eb in Logic.eq _ y return ltN a y with Logic.eq_refl => h end
  end.

(** The length of the decoded input's definitions is the length of the twin list. *)
Definition BoxT_len (iB : InB) :
    Logic.eq (@List_length_inst1 FE (LeanCodegen_EndToEnd_Evaluation_definitions (LeanCodegen_EndToEnd_Closing_Input_evaluation (decIn iB))))
      (@List_length_inst1 FEB (defsB (evB iB))) :=
  Logic.eq_trans
    (Logic.f_equal (fun x => @List_length_inst1 FE (LeanCodegen_EndToEnd_Evaluation_definitions x))
       (Logic.eq_sym (LeanCodegen_EndToEnd_Closing_Input_evaluation__R iB)))
    (Logic.eq_trans
       (Logic.f_equal (@List_length_inst1 FE) (Logic.eq_sym (LeanCodegen_EndToEnd_Evaluation_definitions__R (evB iB))))
       (BoxT_length_map FEB FE (fun z : FEB => decFE z) (defsB (evB iB)))).

(** The twin index is below the twin list's length (the decoded input's [index_lt], transported). *)
Definition BoxT_lt (iB : InB) : ltN (HB1.Lit.lit (idxB iB)) (@List_length_inst1 FEB (defsB (evB iB))) :=
  BoxT_ltT _ _ _ _ (Logic.eq_sym (LeanCodegen_EndToEnd_Closing_Input_index__R iB)) (BoxT_len iB)
    (LeanCodegen_EndToEnd_Closing_Input_index_lt (decIn iB)).

(** [Closing.Input.functionEvaluation] over the twins, and its relation, for every twin input. *)
Definition BoxT_fe (iB : InB) : FEB := BoxT_get FEB (defsB (evB iB)) (HB1.Lit.lit (idxB iB)) (BoxT_lt iB).

Lemma BoxT_fe__R (iB : InB) :
  Logic.eq (decFE (BoxT_fe iB)) (LeanCodegen_EndToEnd_Closing_Input_functionEvaluation (decIn iB)).
Proof.
  pose (h2 := BoxT_ltT _ _ _ _ Logic.eq_refl
     (Logic.eq_sym (BoxT_length_map FEB FE (fun z : FEB => decFE z) (defsB (evB iB)))) (BoxT_lt iB)).
  exact (Logic.eq_trans
    (BoxT_getElem_map FEB FE (fun z : FEB => decFE z) (defsB (evB iB)) (HB1.Lit.lit (idxB iB)) (BoxT_lt iB) h2)
    (BoxT_getElem_congr FE _ _ _ _
       (Logic.eq_trans (LeanCodegen_EndToEnd_Evaluation_definitions__R (evB iB))
          (Logic.f_equal LeanCodegen_EndToEnd_Evaluation_definitions (LeanCodegen_EndToEnd_Closing_Input_evaluation__R iB)))
       (LeanCodegen_EndToEnd_Closing_Input_index__R iB) h2
       (LeanCodegen_EndToEnd_Closing_Input_index_lt (decIn iB)))).
Qed.

(** The four fields, in [CheckAtTwins]'s forms (CheckB.v:145-157) at the twin types and decoders:
    [CertB], [RouteB], [InputB], [ScalarB], [UInt32B], [FnB] are the generated [Certificate__B], [Route__B],
    [Closing.Input__B], [Scalar__B], [UInt32__B], [Clight.Function__B], with their [dec__] decoders. *)
Definition BoxT_routeB (cB : LeanCodegen_EndToEnd_EntryCheck_Certificate__B) : LeanCodegen_EndToEnd_EntryCheck_Route__B :=
  LeanCodegen_EndToEnd_EntryCheck_Certificate_route__B cB.

Lemma BoxT_routeB__R (cB : LeanCodegen_EndToEnd_EntryCheck_Certificate__B) :
  Logic.eq (dec__LeanCodegen_EndToEnd_EntryCheck_Route (BoxT_routeB cB))
    (LeanCodegen_EndToEnd_EntryCheck_Certificate_route (dec__LeanCodegen_EndToEnd_EntryCheck_Certificate cB)).
Proof. exact (LeanCodegen_EndToEnd_EntryCheck_Certificate_route__R cB). Qed.

Definition BoxT_routeCheckAtB (e : LeanCodegen_CompCert_V318_Clight_Ident) (aB : @List_inst1 LeanCodegen_Runtime_Scalar__B)
    (rB : LeanCodegen_Runtime_Scalar__B) (wB : UInt32__B) (iB : InB) (tB : LeanCodegen_EndToEnd_EntryCheck_Route__B) : Bool :=
  LeanCodegen_EndToEnd_EntryCheck_routeCheckAt__B e aB rB wB iB tB.

Lemma BoxT_routeCheckAtB__R (e : LeanCodegen_CompCert_V318_Clight_Ident) (aB : @List_inst1 LeanCodegen_Runtime_Scalar__B)
    (rB : LeanCodegen_Runtime_Scalar__B) (wB : UInt32__B) (iB : InB) (tB : LeanCodegen_EndToEnd_EntryCheck_Route__B) :
  Logic.eq (BoxT_routeCheckAtB e aB rB wB iB tB)
    (LeanCodegen_EndToEnd_EntryCheck_routeCheckAt e
       (CheckB_listmap LeanCodegen_Runtime_Scalar__B LeanCodegen_Runtime_Scalar dec__LeanCodegen_Runtime_Scalar aB)
       (dec__LeanCodegen_Runtime_Scalar rB) (dec__UInt32 wB) (decIn iB) (dec__LeanCodegen_EndToEnd_EntryCheck_Route tB)).
Proof. exact (LeanCodegen_EndToEnd_EntryCheck_routeCheckAt__R e aB rB wB iB tB). Qed.

Definition BoxT_identB (iB : InB) : LeanCodegen_CompCert_V318_Clight_Ident :=
  LeanCodegen_EmitC_LP64ClightContext_sourceIdentifier__B
    (LeanCodegen_EmitC_Surface_FunctionDefinition_name__B (LeanCodegen_EndToEnd_FunctionEvaluation_definition__B (BoxT_fe iB))).

Lemma BoxT_identB__R (iB : InB) :
  Logic.eq (BoxT_identB iB) (LeanCodegen_EndToEnd_Closing_Input_identifier (decIn iB)).
Proof.
  exact (Logic.eq_trans (LeanCodegen_EmitC_LP64ClightContext_sourceIdentifier__R
      (LeanCodegen_EmitC_Surface_FunctionDefinition_name__B (LeanCodegen_EndToEnd_FunctionEvaluation_definition__B (BoxT_fe iB))))
    (Logic.f_equal LeanCodegen_EmitC_LP64ClightContext_sourceIdentifier
       (Logic.eq_trans (LeanCodegen_EmitC_Surface_FunctionDefinition_name__R (LeanCodegen_EndToEnd_FunctionEvaluation_definition__B (BoxT_fe iB)))
          (Logic.f_equal LeanCodegen_EmitC_Surface_FunctionDefinition_name
             (Logic.eq_trans (LeanCodegen_EndToEnd_FunctionEvaluation_definition__R (BoxT_fe iB))
                (Logic.f_equal LeanCodegen_EndToEnd_FunctionEvaluation_definition (BoxT_fe__R iB))))))).
Qed.

Definition BoxT_fnB (iB : InB) : LeanCodegen_CompCert_V318_Clight_Function__B :=
  LeanCodegen_EmitC_ToClight_LoweredFunction_function__B (LeanCodegen_EndToEnd_FunctionEvaluation_lowered__B (BoxT_fe iB)).

Lemma BoxT_fnB__R (iB : InB) :
  Logic.eq (dec__LeanCodegen_CompCert_V318_Clight_Function (BoxT_fnB iB)) (LeanCodegen_EndToEnd_Closing_Input_function (decIn iB)).
Proof.
  exact (Logic.eq_trans (LeanCodegen_EmitC_ToClight_LoweredFunction_function__R (LeanCodegen_EndToEnd_FunctionEvaluation_lowered__B (BoxT_fe iB)))
    (Logic.f_equal LeanCodegen_EmitC_ToClight_LoweredFunction_function
       (Logic.eq_trans (LeanCodegen_EndToEnd_FunctionEvaluation_lowered__R (BoxT_fe iB))
          (Logic.f_equal LeanCodegen_EndToEnd_FunctionEvaluation_lowered (BoxT_fe__R iB))))).
Qed.

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.Direct

/-!
# Inversion of the self-tail-call emitter

`emitTailCall_decompose` inverts a successful `Direct.emitTailCall`: the call is a
full application whose arguments match the current parameters, the non-void
parameters and arguments are lowered, and the statements are the direct or buffered
assignment prefix (`TailCallPrefixEmission`) followed by `goto _start`. The facts
the emitter's statements satisfy (no labels, the rendered text, no code before a
declaration, the declared names) are proved from this one decomposition.
-/

@[expose] public section

namespace CertiLean.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

/--
The two exact statement-prefix forms produced by `Direct.emitTailCall`.
The buffered branch is selected when direct left-to-right assignments would
overwrite a parameter value still needed by a later argument.
-/
inductive TailCallPrefixEmission
    (parameters : List (Param .impure))
    (arguments : List (Arg .impure))
    (triples : List ConstructorCorrespondence.TailCallTriple)
    (assignments : List Surface.Statement) :
    List Surface.Statement → Prop where
  | direct
      (hoverwrite :
        Direct.overwritesLaterParameter parameters arguments = false) :
      TailCallPrefixEmission parameters arguments triples assignments
        assignments
  | buffered
      (declarations copies : List Surface.Statement)
      (hoverwrite :
        Direct.overwritesLaterParameter parameters arguments = true)
      (hdeclarations :
        triples.zipIdx.filterMapM
            ConstructorCorrespondence.emitTailDeclaration =
          .ok declarations)
      (hcopies :
        triples.zipIdx.filterMapM
            ConstructorCorrespondence.emitTailCopy =
          .ok copies) :
      TailCallPrefixEmission parameters arguments triples assignments
        [.block (declarations ++ copies)]

/--
Decomposition of one successful call to the self-tail-call
emitter. All filtered parameters, lowered arguments, assignment filtering,
overwrite handling, and the final `_start` jump remain explicit.
-/
structure TailCallEmission
    (context : Direct.Context)
    (declaration : LetDecl .impure)
    (statements : List Surface.Statement) : Type where
  functionName : Name
  argumentArray : Array (Arg .impure)
  pairs : List (Param .impure × Arg .impure)
  parameters : List (Param .impure)
  arguments : List (Arg .impure)
  surfaceArguments : List Surface.Expr
  triples : List ConstructorCorrespondence.TailCallTriple
  assignments : List Surface.Statement
  prefixStatements : List Surface.Statement
  declarationValue :
    declaration.value = .fap functionName argumentArray
  arity :
    context.currentParameters.toList.length =
      argumentArray.toList.length
  pairs_eq :
    pairs =
      (context.currentParameters.toList.zip argumentArray.toList).filter
        fun (parameter, _) => !parameter.type.isVoid
  parameters_eq :
    parameters = pairs.map Prod.fst
  arguments_eq :
    arguments = pairs.map Prod.snd
  surfaceArgumentsEmission :
    arguments.mapM (Direct.emitArg context) = .ok surfaceArguments
  triples_eq :
    triples = (parameters.zip arguments).zip surfaceArguments
  assignmentsEmission :
    triples.filterMapM
        ConstructorCorrespondence.emitTailAssignment =
      .ok assignments
  prefixEmission :
    TailCallPrefixEmission parameters arguments triples assignments
      prefixStatements
  statements_eq :
    statements =
      prefixStatements ++ [Surface.Statement.goto "_start"]

/--
Every successful tail-call emission has the exact decomposition
recorded by `TailCallEmission`.
-/
def emitTailCall_decompose
    {context : Direct.Context}
    {declaration : LetDecl .impure}
    {statements : List Surface.Statement}
    (hemitted :
      Direct.emitTailCall context declaration = .ok statements) :
    TailCallEmission context declaration statements := by
  cases hvalue : declaration.value with
  | lit literal =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | erased =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | proj _ _ _ purity =>
      cases purity
  | const _ _ _ purity =>
      cases purity
  | fvar functionId arguments =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | ctor info arguments purity =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | oproj index fvarId purity =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | uproj index fvarId purity =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | sproj wordIndex offset fvarId purity =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | fap functionName argumentArray purity =>
      let originalParameters := context.currentParameters.toList
      let originalArguments := argumentArray.toList
      by_cases harity :
          originalParameters.length = originalArguments.length
      · have harityBoolean :
            (originalParameters.length !=
                originalArguments.length) = false := by
          simp [harity]
        let pairs :=
          (originalParameters.zip originalArguments).filter
            fun (parameter, _) => !parameter.type.isVoid
        let parameters := pairs.map Prod.fst
        let arguments := pairs.map Prod.snd
        cases hsurface :
            arguments.mapM (Direct.emitArg context) with
        | error error =>
            simp only [Direct.emitTailCall, EmitC.Utf8.Expr.bytesIsVoid_eq, hvalue,
              originalParameters, originalArguments, harityBoolean,
              Bool.false_eq_true, ↓reduceIte, pairs,
              arguments, hsurface, Bind.bind, Except.bind] at hemitted
            cases hemitted
        | ok surfaceArguments =>
            let triples :=
              (parameters.zip arguments).zip surfaceArguments
            cases hassignments :
                triples.filterMapM
                  ConstructorCorrespondence.emitTailAssignment with
            | error error =>
                simp only [Direct.emitTailCall, EmitC.Utf8.Expr.bytesIsVoid_eq, hvalue,
                  originalParameters, originalArguments,
                  harityBoolean, Bool.false_eq_true, ↓reduceIte,
                  pairs, arguments, hsurface,
                  Bind.bind, Except.bind] at hemitted
                erw [hassignments] at hemitted
                cases hemitted
            | ok assignments =>
                by_cases hoverwrite :
                    Direct.overwritesLaterParameter
                        parameters arguments = true
                · cases hdeclarations :
                      triples.zipIdx.filterMapM
                        ConstructorCorrespondence.emitTailDeclaration with
                  | error error =>
                      simp only [Direct.emitTailCall, EmitC.Utf8.Expr.bytesIsVoid_eq, hvalue,
                        originalParameters, originalArguments,
                        harityBoolean, Bool.false_eq_true, ↓reduceIte,
                        pairs, arguments, hsurface,
                        Bind.bind, Except.bind] at hemitted
                      erw [hassignments, hoverwrite] at hemitted
                      simp only [↓reduceIte] at hemitted
                      erw [hdeclarations] at hemitted
                      cases hemitted
                  | ok declarations =>
                      cases hcopies :
                          triples.zipIdx.filterMapM
                            ConstructorCorrespondence.emitTailCopy with
                      | error error =>
                          simp only [Direct.emitTailCall, EmitC.Utf8.Expr.bytesIsVoid_eq, hvalue,
                            originalParameters, originalArguments,
                            harityBoolean, Bool.false_eq_true,
                            ↓reduceIte, pairs, arguments,
                            hsurface, Bind.bind, Except.bind]
                            at hemitted
                          erw [hassignments, hoverwrite] at hemitted
                          simp only [↓reduceIte] at hemitted
                          erw [hdeclarations] at hemitted
                          simp only
                            at hemitted
                          erw [hcopies] at hemitted
                          cases hemitted
                      | ok copies =>
                          simp only [Direct.emitTailCall, EmitC.Utf8.Expr.bytesIsVoid_eq, hvalue,
                            originalParameters, originalArguments,
                            harityBoolean, Bool.false_eq_true,
                            ↓reduceIte, pairs, arguments,
                            hsurface, Bind.bind, Except.bind]
                            at hemitted
                          erw [hassignments, hoverwrite] at hemitted
                          simp only [↓reduceIte] at hemitted
                          erw [hdeclarations] at hemitted
                          simp only
                            at hemitted
                          erw [hcopies] at hemitted
                          simp only
                            at hemitted
                          injection hemitted with statements_eq
                          refine {
                            functionName := functionName
                            argumentArray := argumentArray
                            pairs := pairs
                            parameters := parameters
                            arguments := arguments
                            surfaceArguments := surfaceArguments
                            triples := triples
                            assignments := assignments
                            prefixStatements :=
                              [.block (declarations ++ copies)]
                            declarationValue := hvalue
                            arity := harity
                            pairs_eq := rfl
                            parameters_eq := rfl
                            arguments_eq := rfl
                            surfaceArgumentsEmission := hsurface
                            triples_eq := rfl
                            assignmentsEmission := hassignments
                            prefixEmission := .buffered declarations copies
                              hoverwrite hdeclarations hcopies
                            statements_eq := ?_
                          }
                          exact statements_eq.symm
                · have hoverwriteFalse :
                      Direct.overwritesLaterParameter
                          parameters arguments = false := by
                    cases h :
                        Direct.overwritesLaterParameter
                          parameters arguments <;> simp_all
                  simp only [Direct.emitTailCall, EmitC.Utf8.Expr.bytesIsVoid_eq, hvalue,
                    originalParameters, originalArguments,
                    harityBoolean, Bool.false_eq_true, ↓reduceIte,
                    pairs, arguments, hsurface,
                    Bind.bind, Except.bind] at hemitted
                  erw [hassignments, hoverwriteFalse] at hemitted
                  simp only [Bool.false_eq_true, ↓reduceIte] at hemitted
                  injection hemitted with statements_eq
                  refine {
                    functionName := functionName
                    argumentArray := argumentArray
                    pairs := pairs
                    parameters := parameters
                    arguments := arguments
                    surfaceArguments := surfaceArguments
                    triples := triples
                    assignments := assignments
                    prefixStatements := assignments
                    declarationValue := hvalue
                    arity := harity
                    pairs_eq := rfl
                    parameters_eq := rfl
                    arguments_eq := rfl
                    surfaceArgumentsEmission := hsurface
                    triples_eq := rfl
                    assignmentsEmission := hassignments
                    prefixEmission := .direct hoverwriteFalse
                    statements_eq := ?_
                  }
                  exact statements_eq.symm
      · have harityBoolean :
            (originalParameters.length !=
                originalArguments.length) = true := by
          simpa using harity
        simp only [Direct.emitTailCall, EmitC.Utf8.Expr.bytesIsVoid_eq, hvalue,
          originalParameters, originalArguments, harityBoolean,
          ite_true] at hemitted
        cases hemitted
  | pap functionName arguments purity =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | reset objectFields fvarId purity =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | reuse fvarId info updateHeader arguments purity =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | box type fvarId purity =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | unbox fvarId purity =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted
  | isShared fvarId purity =>
      simp only [Direct.emitTailCall, hvalue] at hemitted
      cases hemitted

end CertiLean.EmitC.SemanticBridge

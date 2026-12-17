/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Block.Prefix
import CertiLean.ToClight.Emitted

/-!
# Labels and basic-block simulations

Certificates that locate generated labels and execute jumps to them, and the simulation
records built on them. `StartLabelPlacement` fixes the position of the outer entry label
`_start` of a lowered generated function, the target of self tail calls, and
`StartTargetExecution` executes a self-tail-call prefix followed by its `goto`.
`JumpLabelPlacement` does the same for join labels nested in the code block,
`ResolvedLabelPlacement` keeps only the CompCert `find_label` result so that it applies
to labels at any nesting, and `JumpTargetExecution` executes a jump's assignments and
`goto`. Both placements are derived from checked lowering of the complete function.

`BasicBlockSimulation` is the reusable simulation certificate for one impure LCNF basic
block, `SelfTailCallBodyRefinement` the whole-body obligation after a self tail jump,
and `GeneratedCodeBodySimulation` the lowering of a complete emitted body around a
basic-block simulation, with its body shape and final automatic variables.
`GeneratedCodeBodySimulation.execution_of_prefix` runs the simulated body after every Clight
prefix that reaches it.
-/

namespace CertiLean.EmitC.SemanticBridge

open Lean

open Lean.Compiler.LCNF

open CertiLean.CompCert.V318

/--
Position of the outer entry label in a lowered Lean-generated function.
This is the target of the self-tail-call `goto "_start"`.
-/
structure StartLabelPlacement
    (model : ClightSemantics.Model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (label : Clight.Ident)
    (bodyStatements : List Clight.Statement) : Type where
  outerBefore : List Clight.Statement
  outerAfter : List Clight.Statement
  functionBody :
    function.body =
      Clight.Statement.sourceSeq
        (outerBefore ++
          Clight.Statement.label label
              (Clight.Statement.sourceSeq bodyStatements) ::
            outerAfter)
  outerLabelsAbsent :
    ∀ statement ∈ outerBefore,
      ∀ (nextContinuation :
        ClightSemantics.Continuation model),
        ClightSemantics.findLabel label statement
            nextContinuation =
          none

/-- The start-label placement of `label` in a function whose body is the source sequence of `outerBefore` followed by
`label` on `bodyStatements`, when no statement of `outerBefore` contains `label`. -/
def StartLabelPlacement.ofGeneratedFunctionBody
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {label : Clight.Ident}
    {outerBefore bodyStatements : List Clight.Statement}
    (hfunctionBody :
      function.body =
        Clight.Statement.sourceSeq
          (outerBefore ++
            [Clight.Statement.label label
              (Clight.Statement.sourceSeq bodyStatements)]))
    (houterLabels :
      ∀ statement ∈ outerBefore,
        ∀ (nextContinuation :
          ClightSemantics.Continuation model),
          ClightSemantics.findLabel label statement
              nextContinuation =
            none) :
    StartLabelPlacement model function continuation label
      bodyStatements where
  outerBefore := outerBefore
  outerAfter := []
  functionBody := by
    simpa only [List.append_nil] using hfunctionBody
  outerLabelsAbsent := houterLabels

/--
Derive the executable outer entry-label placement directly from checked
lowering of the complete generated Surface-C function.
-/
def StartLabelPlacement.ofLoweredGeneratedFunction
    {model : ClightSemantics.Model}
    {context : ToClight.Context}
    {definition : Surface.FunctionDefinition}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {stringTable : ToClight.StringTable}
    {parameters : List (Clight.Ident × Clight.CType)}
    {parameterState bodyInitialState bodyFinalState : ToClight.State}
    {codeStatement : Surface.Statement}
    {surfaceOuterBefore : List Surface.Statement}
    {entryName : String}
    {entryLabel : Clight.Ident}
    {clightOuterBefore clightBody : List Clight.Statement}
    (hdefinitionBody :
      definition.body =
        surfaceOuterBefore ++
          [Surface.Statement.label entryName [codeStatement]])
    (hparameters :
      (definition.parameters.mapM
        (ToClight.addParameter context)).run
          { stringTable := stringTable } =
        .ok (parameters, parameterState))
    (hentryIdentifier :
      context.identifier entryName = some entryLabel)
    (houterBefore :
      (ToClight.lowerStatements context surfaceOuterBefore).run
          parameterState =
        .ok (clightOuterBefore, bodyInitialState))
    (hbody :
      (ToClight.lowerStatements context [codeStatement]).run
          bodyInitialState =
        .ok (clightBody, bodyFinalState))
    (hlowered :
      ToClight.lowerFunction context definition stringTable =
        .ok lowered)
    (houterLabels :
      ∀ statement ∈ clightOuterBefore,
        ∀ (nextContinuation :
          ClightSemantics.Continuation model),
          ClightSemantics.findLabel entryLabel statement
              nextContinuation =
            none) :
    StartLabelPlacement model lowered.function continuation entryLabel
      clightBody :=
  StartLabelPlacement.ofGeneratedFunctionBody
    (lowerFunction_generatedStart_body hdefinitionBody hparameters
      hentryIdentifier houterBefore hbody hlowered)
    houterLabels

/-- Under a start-label placement, `ClightSemantics.findLabel label` finds in the function body the sequence of
`bodyStatements`, continued by the outer statements after it and the call continuation. -/
theorem StartLabelPlacement.lookup
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {label : Clight.Ident}
    {bodyStatements : List Clight.Statement}
    (placement :
      StartLabelPlacement model function continuation label
        bodyStatements) :
    ClightSemantics.findLabel label function.body
        continuation.callContinuation =
      some
        (Clight.Statement.sourceSeq bodyStatements,
          ClightSemantics.Continuation.afterSourceSeq
            placement.outerAfter continuation.callContinuation) := by
  rw [placement.functionBody]
  exact ClightSemantics.findLabel_sourceSeq_insert
    label (Clight.Statement.sourceSeq bodyStatements)
    placement.outerBefore placement.outerAfter
    continuation.callContinuation placement.outerLabelsAbsent

/--
Checked lowering and execution of a self-tail-call prefix followed
by its resolved `goto` to the generated outer entry label.
-/
structure StartTargetExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (initialLoweringState finalLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation bodyContinuation :
      ClightSemantics.Continuation model)
    (initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model)
    (initialTemps finalTemps :
      ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (surfacePrefix : List Surface.Statement)
    (surfaceLabel : String)
    (sourceTail : List Clight.Statement)
    (bodyStatements targetStatements : List Clight.Statement) : Type where
  label : Clight.Ident
  prefixExecution :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      finalLocals finalTemps finalMemory
      surfacePrefix
      (Clight.Statement.goto label :: sourceTail)
  labelResolution :
    clightContext.identifier surfaceLabel = some label
  placement :
    StartLabelPlacement model function continuation label bodyStatements
  bodyShape :
    Clight.Statement.sourceSeq bodyStatements =
      Clight.Statement.sourceSeq targetStatements
  bodyContinuation_eq :
    bodyContinuation =
      ClightSemantics.Continuation.afterSourceSeq
        placement.outerAfter continuation.callContinuation

/-- The checked lowering of the surface prefix followed by `goto surfaceLabel` is the prefix's Clight statements
followed by `goto execution.label`, ending in `finalLoweringState`. -/
theorem StartTargetExecution.lowering
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfacePrefix : List Surface.Statement}
    {surfaceLabel : String}
    {sourceTail : List Clight.Statement}
    {bodyStatements targetStatements : List Clight.Statement}
    (execution :
      StartTargetExecution model clightContext
        initialLoweringState finalLoweringState
        functionEntry function continuation bodyContinuation
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfacePrefix surfaceLabel sourceTail
        bodyStatements targetStatements) :
    (ToClight.lowerStatements clightContext
        (surfacePrefix ++
          [Surface.Statement.goto surfaceLabel])).run
        initialLoweringState =
      .ok
        (execution.prefixExecution.clightStatements ++
          [Clight.Statement.goto execution.label],
          finalLoweringState) := by
  exact ToClight.lowerStatements_append clightContext
    surfacePrefix [Surface.Statement.goto surfaceLabel]
    initialLoweringState finalLoweringState finalLoweringState
    execution.prefixExecution.clightStatements
    [Clight.Statement.goto execution.label]
    execution.prefixExecution.lowering
    (lowerStatements_goto execution.labelResolution)

/--
Position of a lowered join label in the Clight shape produced from a
Lean-generated function. The join label is nested under the generated entry
label and the emitted code block.
-/
structure JumpLabelPlacement
    (model : ClightSemantics.Model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (label : Clight.Ident)
    (bodyStatements : List Clight.Statement) : Type where
  entryLabel : Clight.Ident
  outerBefore : List Clight.Statement
  outerAfter : List Clight.Statement
  codeBefore : List Clight.Statement
  codeAfter : List Clight.Statement
  functionBody :
    function.body =
      Clight.Statement.sourceSeq
        (outerBefore ++
          Clight.Statement.label entryLabel
              (Clight.Statement.sourceSeq
                [Clight.Statement.sourceSeq
                  (codeBefore ++
                    Clight.Statement.label label
                        (Clight.Statement.sourceSeq bodyStatements) ::
                      codeAfter)]) ::
            outerAfter)
  entryLabel_ne :
    entryLabel ≠ label
  outerLabelsAbsent :
    ∀ statement ∈ outerBefore,
      ∀ (nextContinuation :
        ClightSemantics.Continuation model),
        ClightSemantics.findLabel label statement
            nextContinuation =
          none
  codeLabelsAbsent :
    ∀ statement ∈ codeBefore,
      ∀ (nextContinuation :
        ClightSemantics.Continuation model),
        ClightSemantics.findLabel label statement
            nextContinuation =
          none

/-- The jump-label placement of `label` in a function body whose entry label `entryLabel ≠ label` wraps a code block
with `label` on `bodyStatements`, when no statement of `outerBefore` or `codeBefore` contains `label`. -/
def JumpLabelPlacement.ofGeneratedFunctionBody
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {entryLabel label : Clight.Ident}
    {outerBefore codeBefore codeAfter bodyStatements :
      List Clight.Statement}
    (hfunctionBody :
      function.body =
        Clight.Statement.sourceSeq
          (outerBefore ++
            [Clight.Statement.label entryLabel
              (Clight.Statement.sourceSeq
                [Clight.Statement.sourceSeq
                  (codeBefore ++
                    Clight.Statement.label label
                        (Clight.Statement.sourceSeq bodyStatements) ::
                      codeAfter)])]))
    (hentryLabel :
      entryLabel ≠ label)
    (houterLabels :
      ∀ statement ∈ outerBefore,
        ∀ (nextContinuation :
          ClightSemantics.Continuation model),
          ClightSemantics.findLabel label statement
              nextContinuation =
            none)
    (hcodeLabels :
      ∀ statement ∈ codeBefore,
        ∀ (nextContinuation :
          ClightSemantics.Continuation model),
          ClightSemantics.findLabel label statement
              nextContinuation =
            none) :
    JumpLabelPlacement model function continuation label
      bodyStatements where
  entryLabel := entryLabel
  outerBefore := outerBefore
  outerAfter := []
  codeBefore := codeBefore
  codeAfter := codeAfter
  functionBody := by
    simpa only [List.append_nil] using hfunctionBody
  entryLabel_ne := hentryLabel
  outerLabelsAbsent := houterLabels
  codeLabelsAbsent := hcodeLabels

/--
Derive the executable join-label placement directly from checked lowering of
the complete generated Surface-C function.
-/
def JumpLabelPlacement.ofLoweredGeneratedFunction
    {model : ClightSemantics.Model}
    {context : ToClight.Context}
    {directContext : Direct.Context}
    {target : FunDecl .impure}
    {definition : Surface.FunctionDefinition}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation model}
    {stringTable : ToClight.StringTable}
    {parameters : List (Clight.Ident × Clight.CType)}
    {parameterState codeInitialState codeBeforeState codeBodyState
      codeFinalState : ToClight.State}
    {codeStatement body : Surface.Statement}
    {surfaceOuterBefore surfaceCodeBefore surfaceCodeAfter :
      List Surface.Statement}
    {entryName : String}
    {entryLabel targetLabel : Clight.Ident}
    {clightOuterBefore clightCodeBefore clightBody clightCodeAfter :
      List Clight.Statement}
    (placement :
      SurfaceCodeJoinPlacement directContext target codeStatement
        body surfaceCodeBefore surfaceCodeAfter)
    (hdefinitionBody :
      definition.body =
        surfaceOuterBefore ++
          [Surface.Statement.label entryName [codeStatement]])
    (hparameters :
      (definition.parameters.mapM
        (ToClight.addParameter context)).run
          { stringTable := stringTable } =
        .ok (parameters, parameterState))
    (hentryIdentifier :
      context.identifier entryName = some entryLabel)
    (htargetIdentifier :
      context.identifier
          (Direct.binderName target.binderName) =
        some targetLabel)
    (houterBefore :
      (ToClight.lowerStatements context surfaceOuterBefore).run
          parameterState =
        .ok (clightOuterBefore, codeInitialState))
    (hcodeBefore :
      (ToClight.lowerStatements context surfaceCodeBefore).run
          codeInitialState =
        .ok (clightCodeBefore, codeBeforeState))
    (hbody :
      (ToClight.lowerStatements context [body]).run
          codeBeforeState =
        .ok (clightBody, codeBodyState))
    (hcodeAfter :
      (ToClight.lowerStatements context surfaceCodeAfter).run
          codeBodyState =
        .ok (clightCodeAfter, codeFinalState))
    (hlowered :
      ToClight.lowerFunction context definition stringTable =
        .ok lowered)
    (hentryLabel :
      entryLabel ≠ targetLabel)
    (houterLabels :
      ∀ statement ∈ clightOuterBefore,
        ∀ (nextContinuation :
          ClightSemantics.Continuation model),
          ClightSemantics.findLabel targetLabel statement
              nextContinuation =
            none)
    (hcodeLabels :
      ∀ statement ∈ clightCodeBefore,
        ∀ (nextContinuation :
          ClightSemantics.Continuation model),
          ClightSemantics.findLabel targetLabel statement
              nextContinuation =
            none) :
    JumpLabelPlacement model lowered.function continuation targetLabel
      clightBody :=
  JumpLabelPlacement.ofGeneratedFunctionBody
    (lowerFunction_generatedJoin_body placement hdefinitionBody
      hparameters hentryIdentifier htargetIdentifier houterBefore
      hcodeBefore hbody hcodeAfter hlowered)
    hentryLabel houterLabels hcodeLabels

/-- Under a jump-label placement, `ClightSemantics.findLabel label` finds in the function body the sequence of
`bodyStatements`, continued by the code-block statements after it, the outer statements after that, and the call
continuation. -/
theorem JumpLabelPlacement.lookup
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {label : Clight.Ident}
    {bodyStatements : List Clight.Statement}
    (placement :
      JumpLabelPlacement model function continuation label bodyStatements) :
    ClightSemantics.findLabel label function.body
        continuation.callContinuation =
      some
        (Clight.Statement.sourceSeq bodyStatements,
          ClightSemantics.Continuation.afterSourceSeq
            placement.codeAfter
            (ClightSemantics.Continuation.afterSourceSeq
              placement.outerAfter
              continuation.callContinuation)) := by
  rw [placement.functionBody]
  apply ClightSemantics.findLabel_sourceSeq_insert_statement
    placement.outerBefore placement.outerAfter
    continuation.callContinuation placement.outerLabelsAbsent
  simp only [ClightSemantics.findLabel,
    ite_eq_right placement.entryLabel_ne]
  have hcode :=
    ClightSemantics.findLabel_sourceSeq_insert
      label (Clight.Statement.sourceSeq bodyStatements)
      placement.codeBefore placement.codeAfter
      (ClightSemantics.Continuation.afterSourceSeq
        placement.outerAfter continuation.callContinuation)
      placement.codeLabelsAbsent
  generalize hstatement :
      Clight.Statement.sourceSeq
        (placement.codeBefore ++
          Clight.Statement.label label
              (Clight.Statement.sourceSeq bodyStatements) ::
            placement.codeAfter) =
        statement at hcode ⊢
  cases statement <;>
    simpa [Clight.Statement.sourceSeq,
      Clight.Statement.sourceSequence] using hcode

/--
The semantic core of a resolved generated label.

Unlike `JumpLabelPlacement`, this certificate does not prescribe a particular
syntactic path from the function root to the label. It therefore applies
equally to labels in the outer generated code block, selected case bodies,
and recursively emitted join bodies.
-/
structure ResolvedLabelPlacement
    (model : ClightSemantics.Model)
    (function : Clight.Function)
    (continuation bodyContinuation :
      ClightSemantics.Continuation model)
    (label : Clight.Ident)
    (bodyStatements : List Clight.Statement) : Prop where
  lookup :
    ClightSemantics.findLabel label function.body
        continuation.callContinuation =
      some
        (Clight.Statement.sourceSeq bodyStatements,
          bodyContinuation)

/--
Forget the outer/code-block decomposition of a generated join label while
retaining its exact CompCert `find_label` result.
-/
theorem JumpLabelPlacement.toResolved
    {model : ClightSemantics.Model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {label : Clight.Ident}
    {bodyStatements : List Clight.Statement}
    (placement :
      JumpLabelPlacement model function continuation label bodyStatements)
    (bodyContinuation_eq :
      bodyContinuation =
        ClightSemantics.Continuation.afterSourceSeq
          placement.codeAfter
          (ClightSemantics.Continuation.afterSourceSeq
            placement.outerAfter continuation.callContinuation)) :
    ResolvedLabelPlacement model function continuation bodyContinuation
      label bodyStatements where
  lookup := by
    simpa only [bodyContinuation_eq] using placement.lookup

/--
Checked lowering and execution of a jump's assignment prefix and
resolved `goto`. The label certificate records the exact lookup result without
restricting the generated join body to one particular nesting shape.
-/
structure JumpTargetExecution
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (initialLoweringState finalLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation bodyContinuation :
      ClightSemantics.Continuation model)
    (initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model)
    (initialTemps finalTemps :
      ClightSemantics.TempEnvironment model)
    (initialMemory finalMemory : model.Memory)
    (surfaceAssignments : List Surface.Statement)
    (surfaceLabel : String)
    (sourceTail : List Clight.Statement)
    (bodyStatements targetStatements : List Clight.Statement) : Type where
  label : Clight.Ident
  assignments :
    StatementPrefixExecution model clightContext
      initialLoweringState finalLoweringState
      functionEntry function continuation
      initialLocals initialTemps initialMemory
      finalLocals finalTemps finalMemory
      surfaceAssignments
      (Clight.Statement.goto label :: sourceTail)
  labelResolution :
    clightContext.identifier surfaceLabel = some label
  placement :
    ResolvedLabelPlacement model function continuation bodyContinuation
      label bodyStatements
  bodyShape :
    Clight.Statement.sourceSeq bodyStatements =
      Clight.Statement.sourceSeq targetStatements

/-- The checked lowering of the surface jump assignments followed by `goto surfaceLabel` is the assignments' Clight
statements followed by `goto execution.label`, ending in `finalLoweringState`. -/
theorem JumpTargetExecution.lowering
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceAssignments : List Surface.Statement}
    {surfaceLabel : String}
    {sourceTail : List Clight.Statement}
    {bodyStatements targetStatements : List Clight.Statement}
    (execution :
      JumpTargetExecution model clightContext
        initialLoweringState finalLoweringState
        functionEntry function continuation bodyContinuation
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceAssignments surfaceLabel
        sourceTail bodyStatements targetStatements) :
    (ToClight.lowerStatements clightContext
        (surfaceAssignments ++
          [Surface.Statement.goto surfaceLabel])).run
        initialLoweringState =
      .ok
        (execution.assignments.clightStatements ++
          [Clight.Statement.goto execution.label],
          finalLoweringState) := by
  exact ToClight.lowerStatements_append clightContext
    surfaceAssignments [Surface.Statement.goto surfaceLabel]
    initialLoweringState finalLoweringState finalLoweringState
    execution.assignments.clightStatements
    [Clight.Statement.goto execution.label]
    execution.assignments.lowering
    (lowerStatements_goto execution.labelResolution)

/-- The Clight jump assignments followed by `goto execution.label` and `sourceTail` step, with the assignments' traces,
to the execution of `targetStatements` in the body continuation with the final locals, temporaries and memory. -/
theorem JumpTargetExecution.targetExecution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfaceAssignments : List Surface.Statement}
    {surfaceLabel : String}
    {sourceTail : List Clight.Statement}
    {bodyStatements targetStatements : List Clight.Statement}
    (execution :
      JumpTargetExecution model clightContext
        initialLoweringState finalLoweringState
        functionEntry function continuation bodyContinuation
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfaceAssignments surfaceLabel
        sourceTail bodyStatements targetStatements) :
    ClightSemantics.Steps model functionEntry
      (.executing function
        (Clight.Statement.sourceSeq
          ((execution.assignments.clightStatements ++
              [Clight.Statement.goto execution.label]) ++
            sourceTail))
        continuation initialLocals initialTemps initialMemory)
      (execution.assignments.traces ++
        ClightSemantics.sourceSeqHeadTraces model sourceTail
          [model.emptyTrace])
      (.executing function
        (Clight.Statement.sourceSeq targetStatements)
        bodyContinuation finalLocals finalTemps finalMemory) := by
  have hgoto :=
    ClightSemantics.Steps.sourceSeq_head
      function
      (Clight.Statement.goto execution.label)
      sourceTail continuation finalLocals finalTemps finalMemory
      [model.emptyTrace]
      (.executing function
        (Clight.Statement.sourceSeq targetStatements)
        bodyContinuation finalLocals finalTemps finalMemory)
      (by
        intro hequality
        cases hequality)
      (by
        have hlookup :
            ClightSemantics.findLabel execution.label function.body
                (ClightSemantics.Continuation.afterSourceSeq
                  sourceTail continuation).callContinuation =
              some
                (Clight.Statement.sourceSeq bodyStatements,
                  bodyContinuation) := by
          simpa only [
            ClightSemantics.Continuation.callContinuation_afterSourceSeq] using
              execution.placement.lookup
        simpa only [execution.bodyShape] using
          (ClightSemantics.Steps.goto
            (functionEntry := functionEntry) hlookup))
  simpa only [List.append_assoc, List.singleton_append] using
    execution.assignments.execution.trans hgoto

/--
A start-label target execution as a jump target execution: the prefix is the jump's assignment
prefix, and the start label resolves to the body under the continuation fixed by
`bodyContinuation_eq`.
-/
def StartTargetExecution.toJumpTargetExecution
    {model : ClightSemantics.Model} {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model} {function : Clight.Function}
    {continuation bodyContinuation : ClightSemantics.Continuation model}
    {initialLocals finalLocals : ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps : ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory} {surfacePrefix : List Surface.Statement}
    {surfaceLabel : String} {sourceTail : List Clight.Statement}
    {bodyStatements targetStatements : List Clight.Statement}
    (execution :
      StartTargetExecution model clightContext initialLoweringState finalLoweringState
        functionEntry function continuation bodyContinuation initialLocals finalLocals
        initialTemps finalTemps initialMemory finalMemory surfacePrefix surfaceLabel sourceTail
        bodyStatements targetStatements) :
    JumpTargetExecution model clightContext initialLoweringState finalLoweringState
      functionEntry function continuation bodyContinuation initialLocals finalLocals
      initialTemps finalTemps initialMemory finalMemory surfacePrefix surfaceLabel sourceTail
      bodyStatements targetStatements where
  label := execution.label
  assignments := execution.prefixExecution
  labelResolution := execution.labelResolution
  placement := ⟨by simpa only [← execution.bodyContinuation_eq] using execution.placement.lookup⟩
  bodyShape := execution.bodyShape

/-- The Clight prefix statements followed by `goto execution.label` and `sourceTail` step, with the prefix traces, to
the execution of `targetStatements` in the body continuation with the final locals, temporaries and memory. -/
theorem StartTargetExecution.targetExecution
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {initialLoweringState finalLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation bodyContinuation :
      ClightSemantics.Continuation model}
    {initialLocals finalLocals :
      ClightSemantics.LocalEnvironment model}
    {initialTemps finalTemps :
      ClightSemantics.TempEnvironment model}
    {initialMemory finalMemory : model.Memory}
    {surfacePrefix : List Surface.Statement}
    {surfaceLabel : String}
    {sourceTail : List Clight.Statement}
    {bodyStatements targetStatements : List Clight.Statement}
    (execution :
      StartTargetExecution model clightContext
        initialLoweringState finalLoweringState
        functionEntry function continuation bodyContinuation
        initialLocals finalLocals initialTemps finalTemps
        initialMemory finalMemory surfacePrefix surfaceLabel sourceTail
        bodyStatements targetStatements) :
    ClightSemantics.Steps model functionEntry
      (.executing function
        (Clight.Statement.sourceSeq
          ((execution.prefixExecution.clightStatements ++
              [Clight.Statement.goto execution.label]) ++
            sourceTail))
        continuation initialLocals initialTemps initialMemory)
      (execution.prefixExecution.traces ++
        ClightSemantics.sourceSeqHeadTraces model sourceTail
          [model.emptyTrace])
      (.executing function
        (Clight.Statement.sourceSeq targetStatements)
        bodyContinuation finalLocals finalTemps finalMemory) :=
  execution.toJumpTargetExecution.targetExecution

/--
A reusable simulation certificate for one impure-LCNF basic block.
It records the actual emitted Surface statements, their checked Clight
lowering, the source execution, the target execution, and their result
relation.
-/
structure BasicBlockSimulation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    (directContext : Direct.Context)
    (clightContext : ToClight.Context)
    (initialLoweringState : ToClight.State)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (continuation : ClightSemantics.Continuation model)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory)
    (sourceJoins : JoinEnv)
    (sourceState : rt.State)
    (code : Code .impure)
    (sourceResult : ExecResult rt)
    (clightTail : List Clight.Statement := []) : Type where
  surfaceStatements : List Surface.Statement
  clightStatements : List Clight.Statement
  finalLoweringState : ToClight.State
  traces : List model.Trace
  targetState : ClightSemantics.State model
  emission :
    Direct.emitBasicBlock directContext code =
      .ok surfaceStatements
  lowering :
    (ToClight.lowerStatements clightContext surfaceStatements).run
        initialLoweringState =
      .ok (clightStatements, finalLoweringState)
  sourceExecution :
    Exec rt sourceJoins sourceState code sourceResult
  targetExecution :
    ClightSemantics.Steps model functionEntry
      (.executing function
        (Clight.Statement.sourceSeq
          (clightStatements ++ clightTail))
        continuation targetLocals targetTemps targetMemory)
      traces targetState
  resultRelated :
    resultRelation sourceResult targetState

/--
The explicit whole-body refinement obligation after a generated self-tail
jump has rebound the C parameters and resumed the actual emitted function
body.
-/
structure SelfTailCallBodyRefinement
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    (resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop)
    {directContext : Direct.Context}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {surfaceStatements : List Surface.Statement}
    {emission :
      SelfTailCallBasicBlockEmission directContext declaration next
        surfaceStatements}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    (sourceExecution :
      SelfTailCallSourceExecution rt directContext declaration next
        surfaceStatements emission sourceJoins sourceState)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (function : Clight.Function)
    (bodyContinuation : ClightSemantics.Continuation model)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (targetMemory : model.Memory)
    (bodyStatements : List Clight.Statement) : Type where
  traces : List model.Trace
  targetState : ClightSemantics.State model
  bodyExecution :
    ClightSemantics.Steps model functionEntry
      (.executing function
        (Clight.Statement.sourceSeq bodyStatements)
        bodyContinuation targetLocals targetTemps targetMemory)
      traces targetState
  resultRelated :
    resultRelation
      (.returned sourceExecution.result
        (rt.write sourceExecution.callState declaration.fvarId
          sourceExecution.result))
      targetState

/--
The exact checked lowering of the complete `emitCode` body around a recursive
basic-block simulation. It records the declaration prefix and
nested join suffix, while the simulation supplies the basic block
itself.
-/
structure GeneratedCodeBodySimulation
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    (simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult bodyTail) : Type where
  body : Surface.Statement
  labelBodyStatements : List Clight.Statement
  bodyInitialLoweringState : ToClight.State
  bodyFinalLoweringState : ToClight.State
  surfaceDeclarations : List Surface.Statement
  surfaceJoins : List Surface.Statement
  clightDeclarations : List Clight.Statement
  joinsFinalLoweringState : ToClight.State
  bodyEmission :
    Direct.emitCode directContext code = .ok body
  bodyLowering :
    (ToClight.lowerStatements clightContext [body]).run
        bodyInitialLoweringState =
      .ok (labelBodyStatements, bodyFinalLoweringState)
  declarationsEmission :
    Direct.declareVariables directContext code =
      .ok surfaceDeclarations
  declarationsLowering :
    (ToClight.lowerStatements clightContext surfaceDeclarations).run
        bodyInitialLoweringState =
      .ok (clightDeclarations, basicInitialLoweringState)
  joinsEmission :
    Direct.emitJoinPoints directContext code =
      .ok surfaceJoins
  joinsLowering :
    (ToClight.lowerStatements clightContext surfaceJoins).run
        simulation.finalLoweringState =
      .ok (bodyTail, joinsFinalLoweringState)

/--
The actual lowered generated body is the same executable Clight sequence as
the recursive basic-block simulation followed by its nested join labels.
-/
theorem GeneratedCodeBodySimulation.bodyShape
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult bodyTail}
    (generated :
      GeneratedCodeBodySimulation simulation) :
    Clight.Statement.sourceSeq generated.labelBodyStatements =
      Clight.Statement.sourceSeq
        (simulation.clightStatements ++ bodyTail) :=
  lower_emitCode_body_shape generated.bodyLowering
    generated.bodyEmission generated.declarationsEmission
    simulation.emission generated.joinsEmission
    generated.declarationsLowering simulation.lowering
    generated.joinsLowering

/--
Every Clight execution from `start` that reaches the lowered body of a generated code body
simulation, in the simulation's environments, continuation and memory, extends to the
simulation's target state: the lowered body is the basic block followed by its join suffix
(`bodyShape`), which the simulation executes.
-/
theorem GeneratedCodeBodySimulation.execution_of_prefix
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation :
      ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {basicInitialLoweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {code : Code .impure}
    {sourceResult : ExecResult rt}
    {bodyTail : List Clight.Statement}
    {simulation :
      BasicBlockSimulation resultRelation directContext clightContext
        basicInitialLoweringState functionEntry function continuation
        targetLocals targetTemps targetMemory
        sourceJoins sourceState code sourceResult bodyTail}
    (generated :
      GeneratedCodeBodySimulation simulation)
    {start : ClightSemantics.State model} {prefixTraces : List model.Trace}
    (prefixExecution :
      ClightSemantics.Steps model functionEntry start prefixTraces
        (.executing function
          (Clight.Statement.sourceSeq generated.labelBodyStatements)
          continuation targetLocals targetTemps targetMemory)) :
    ∃ traces,
      ClightSemantics.Steps model functionEntry start traces simulation.targetState :=
  ⟨prefixTraces ++ simulation.traces,
    prefixExecution.trans (by rw [generated.bodyShape]; exact simulation.targetExecution)⟩

end CertiLean.EmitC.SemanticBridge

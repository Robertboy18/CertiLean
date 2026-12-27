/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Passes.Boxing.Preservation
public import CertiLean.Passes.ElimDead.Sound
public import Lean.Compiler.LCNF.ExplicitBoxing

import all Lean.Compiler.LCNF.ExplicitBoxing

/-!
# Translation validation of the exported `explicitBoxing` pass

Certificates that connect one actual run of the `explicitBoxing` pass to the
semantic results of `Passes.Boxing.Preservation`. `ExplicitBoxingPassRun` records a
successful run of `explicitBoxing` in `CompilerM` over `CoreM` on given input and output
arrays, with the contexts, states and world token. The wrapper signatures use the compiler's
`ImpureType.Lean.Expr.boxed` directly.

The pass runs `elimDeadVars` on each boxed body. `ExplicitDeadEliminationCertificate` covers
that stage with a `DeadCodeTrace` from the empty used-local set and evidence that is either
a checked protected certificate or general semantic resources.
`ExplicitDeadEliminationCertificate.simulate` shows that a result related to a reference result by `ExplicitExecResultsRelated` stays
related after elimination.

`ExplicitBoxingOutputLayout` describes the whole output array: a primary prefix
(`ExplicitBoxingPrimaryLayout`) holding, for each input, either the unchanged extern
declaration or the generated auxiliary constants (`ExplicitBoxingAuxiliaryDecl`: a literal
or nullary call, a box and a return) followed by the translated declaration
(`ExplicitBoxingCodeTranslation`), and then a suffix of boxed wrappers
(`ExplicitBoxingWrapperDecl`). `ExplicitBoxingWrapperLayout` records which primary
declarations have a wrapper; that this matches the compiler's private decision is not
proved here. `ExplicitBoxingCodeTranslation.semanticPreservation` shows that every source
execution of a translated body has a target execution of the final body with a related
result. `ExplicitBoxingOutputCodeMember.semanticPreservation` adds that the target
declaration is in the returned array; `ExplicitBoxingOutputAuxiliaryMember.exec` and
`ExplicitBoxingOutputWrapperMember.exec` show the same membership and execute the stored
auxiliary and wrapper bodies from given primitive steps. `ExplicitBoxingValidatedDecl`
locates one translated declaration by array index, and
`ExplicitBoxingValidatedDecl.semanticPreservation` gives its related target execution.
No instance of `ExplicitBoxingPassRun`, and so of `ExplicitBoxingOutputLayout`, exists in the
repository: one needs an actual run of Lean's `explicitBoxing` in `CompilerM`. The certificates
that consumed them (`Program.Passes`) had no instance either and were removed.
-/

@[expose] public section

namespace CertiLean

open Lean
open Lean.Compiler.LCNF

namespace Runtime

/-- Lean hides the definition of `explicitBoxing` from module clients. Its input
and output phases both reduce to impure LCNF in the pinned compiler. -/
theorem explicitBoxing_run_type :
    (Array (Decl explicitBoxing.phase.toPurity) →
      CompilerM (Array (Decl explicitBoxing.phaseOut.toPurity))) =
    (Array (Decl .impure) → CompilerM (Array (Decl .impure))) := by
  rfl

/--
An exact successful execution of Lean 4.37's exported
`explicitBoxing` pass.

The relation retains both state layers and the real-world token so that it
describes the actual `CompilerM` computation rather than a copied pure
transformer.
-/
structure ExplicitBoxingPassRun
    (sourceDecls targetDecls : Array (Decl .impure)) where
  compilerContext : CompilerM.Context
  compilerState : CompilerM.State
  finalCompilerState : CompilerM.State
  coreContext : Core.Context
  coreState : Core.State
  finalCoreState : Core.State
  ioState : ST.Internal.Void IO.RealWorld
  finalIOState : ST.Internal.Void IO.RealWorld
  run_eq :
    (((cast explicitBoxing_run_type explicitBoxing.run sourceDecls compilerContext).run
          compilerState)
        |>.run coreContext coreState) ioState =
      EST.Out.ok
        ((targetDecls, finalCompilerState), finalCoreState)
        finalIOState

/--
Proof-carrying validation of the mandatory `elimDeadVars` stage.

The trace starts from the empty used-local set, exactly as
`Decl.elimDeadVars` does. Semantic resources are indexed by the structural
plan extracted from that trace, so the final target cannot be paired with an
unrelated dead-local rewrite.
-/
inductive ExplicitDeadEliminationEvidence
    (primitives : Primitives)
    {source target : Code .impure}
    {finish : UsedLocalDecls}
    (trace : DeadCodeTrace {} source finish target) : Type where
  | checked
      (laws : Primitives.ReferenceEffectObservation primitives)
      (certificate :
        DeadCodeTrace.ProtectedCertificate (fun _ => False) trace) :
      ExplicitDeadEliminationEvidence primitives trace
  | general
      (resources : DeadCodeTrace.Resources primitives trace) :
      ExplicitDeadEliminationEvidence primitives trace

namespace ExplicitDeadEliminationEvidence

/--
For every trace `trace` from `source` to `target`, evidence
`ExplicitDeadEliminationEvidence primitives trace` of either kind gives
`DeadEliminationRefinement primitives source target`.
-/
theorem refinement
    {primitives : Primitives}
    {source target : Code .impure}
    {finish : UsedLocalDecls}
    {trace : DeadCodeTrace {} source finish target} :
    ExplicitDeadEliminationEvidence primitives trace →
      DeadEliminationRefinement primitives source target
  | .checked laws certificate =>
      DeadCodeTrace.ProtectedObservation.refinement
        (DeadCodeTrace.ProtectedCertificate.observation
          primitives laws certificate)
  | .general resources =>
      DeadCodeTrace.Resources.refinement resources

end ExplicitDeadEliminationEvidence

/--
A certificate for the `elimDeadVars` stage from `source` to `target`: a final used-local set
`finish`, a dead-code trace `trace` from the empty used-local set that rewrites `source` to `target`
and ends at `finish`, and `ExplicitDeadEliminationEvidence` for `trace`.
-/
structure ExplicitDeadEliminationCertificate
    (primitives : Primitives)
    (source target : Code .impure) : Type where
  finish : UsedLocalDecls
  trace :
    DeadCodeTrace {} source finish target
  evidence :
    ExplicitDeadEliminationEvidence primitives trace

/--
A proof-carrying liveness certificate supplies the refinement
interface used by the exported boxing-pass validator.
-/
theorem ExplicitDeadEliminationCertificate.simulate
    {primitives : Primitives}
    {source target : Code .impure}
    (certificate :
      ExplicitDeadEliminationCertificate primitives source target)
    {joins : JoinEnv} {state : State}
    {referenceResult sourceResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hrelated :
      ExplicitExecResultsRelated primitives
        referenceResult sourceResult)
    (hsource :
      Exec (model primitives.withConcreteBoxing)
        joins state source sourceResult) :
    ∃ targetResult,
      Exec (model primitives.withConcreteBoxing)
          joins state target targetResult ∧
        ExplicitExecResultsRelated primitives
          referenceResult targetResult :=
  (ExplicitDeadEliminationEvidence.refinement certificate.evidence).simulate
    hrelated hsource

/--
The closed source expression admitted by the auxiliary-constant
path.
-/
inductive ExplicitBoxingAuxiliarySource :
    LetValue .impure → Prop where
  | literal (value : LitValue) :
      ExplicitBoxingAuxiliarySource (.lit value)
  | nullaryApply (functionName : Name) :
      ExplicitBoxingAuxiliarySource (.fap functionName #[])

/--
Structural validation of one auxiliary declaration generated while boxing an
expensive constant.

The declaration contains the exact two-let body emitted by `mkCast`: evaluate
the closed source value, box it, and return the boxed local.
-/
structure ExplicitBoxingAuxiliaryDecl
    (decl : Decl .impure) : Type where
  sourceDecl : LetDecl .impure
  boxedDecl : LetDecl .impure
  sourceReady :
    ExplicitBoxingAuxiliarySource sourceDecl.value
  sourceBinder :
    sourceDecl.binderName = .anonymous
  boxedBinder :
    boxedDecl.binderName = .anonymous
  boxedValue :
    boxedDecl.value = .box sourceDecl.type sourceDecl.fvarId
  resultType :
    boxedDecl.type = decl.type
  levelParams :
    decl.levelParams = []
  params :
    decl.params = #[]
  recursive :
    decl.recursive = false
  inlineAttr :
    decl.inlineAttr? = none
  value :
    decl.value =
      .code
        (.let sourceDecl
          (.let boxedDecl (.return boxedDecl.fvarId)))

/--
The body stored in a validated auxiliary declaration executes through the real
semantics once its closed source and boxing primitive steps are
supplied.
-/
theorem ExplicitBoxingAuxiliaryDecl.exec
    {primitives : Primitives}
    {decl : Decl .impure}
    (auxiliary : ExplicitBoxingAuxiliaryDecl decl)
    {state sourceState boxedState : State}
    {sourceValue boxedValue : Value}
    {joins : JoinEnv}
    (hsource :
      EvalLet (model primitives.withConcreteBoxing)
        state auxiliary.sourceDecl.type
        auxiliary.sourceDecl.value sourceState sourceValue)
    (hbox :
      EvalLet (model primitives.withConcreteBoxing)
        (sourceState.write auxiliary.sourceDecl.fvarId sourceValue)
        auxiliary.boxedDecl.type auxiliary.boxedDecl.value
        boxedState boxedValue) :
    ∃ code,
      decl.value = .code code ∧
        Exec (model primitives.withConcreteBoxing) joins state code
          (.returned boxedValue
            (boxedState.write auxiliary.boxedDecl.fvarId boxedValue)) := by
  refine
    ⟨.let auxiliary.sourceDecl
        (.let auxiliary.boxedDecl
          (.return auxiliary.boxedDecl.fvarId)),
      auxiliary.value, ?_⟩
  apply Exec.letStep hsource
  apply Exec.letStep hbox
  apply Exec.return
  simp [model, State.write, State.read]

/-- Pointwise validation of a list of generated auxiliary declarations. -/
inductive ExplicitBoxingAuxiliaryDecls :
    List (Decl .impure) → Type where
  | nil :
      ExplicitBoxingAuxiliaryDecls []
  | cons
      (head : ExplicitBoxingAuxiliaryDecl decl)
      (tail : ExplicitBoxingAuxiliaryDecls decls) :
      ExplicitBoxingAuxiliaryDecls (decl :: decls)

/-- One target parameter generated by `mkBoxedVersion`. -/
structure ExplicitBoxedParam
    (source target : Param .impure) : Prop where
  binderName :
    target.binderName = source.binderName
  type :
    target.type = ImpureType.Lean.Expr.boxed source.type
  borrow :
    target.borrow = false

/-- Pointwise signature relation for generated boxed-wrapper parameters. -/
structure ExplicitBoxedParams
    (source target : Array (Param .impure)) : Prop where
  size :
    target.size = source.size
  lookup :
    ∀ {index : Nat} {sourceParam},
      source[index]? = some sourceParam →
        ∃ targetParam,
          target[index]? = some targetParam ∧
            ExplicitBoxedParam sourceParam targetParam

/--
Structural validation of one declaration appended by `addBoxedVersions`.

The body is the real wrapper shape already covered by
`BoxedWrapperPlan.exec`.
-/
structure ExplicitBoxingWrapperDecl
    (source target : Decl .impure) : Type where
  plan : BoxedWrapperPlan
  name :
    target.name = mkBoxedName source.name
  levelParams :
    target.levelParams = []
  type :
    target.type = ImpureType.Lean.Expr.boxed source.type
  params :
    ExplicitBoxedParams source.params target.params
  safe :
    target.safe = true
  recursive :
    target.recursive = false
  inlineAttr :
    target.inlineAttr? = none
  functionName :
    plan.functionName = source.name
  argumentSources :
    plan.arguments.sourceArgs =
      target.params.toList.map Param.toArg
  argumentTypes :
    plan.arguments.expectedTypes =
      source.params.toList.map (fun param => param.type)
  resultType :
    plan.resultType = source.type
  boxedResultType :
    plan.boxedResultType =
      ImpureType.Lean.Expr.boxed source.type
  value :
    target.value = .code plan.body

/--
The body stored in a validated wrapper declaration has the real
execution supplied by `BoxedWrapperPlan.exec`.
-/
theorem ExplicitBoxingWrapperDecl.exec
    {primitives : Primitives}
    {source target : Decl .impure}
    (wrapper :
      ExplicitBoxingWrapperDecl source target)
    {state argumentState callState finalState : State}
    {values : List Value}
    {callResult output : Value}
    {joins : JoinEnv}
    (harguments :
      ExplicitArgsPlan.Evaluation primitives.byteOrder
        wrapper.plan.arguments state argumentState)
    (hvalues :
      EvalArgs (model primitives.withConcreteBoxing) argumentState
        wrapper.plan.arguments.outputArgs values)
    (hcall :
      (model primitives.withConcreteBoxing).call
        wrapper.plan.functionName values
        argumentState callState callResult)
    (hresult :
      ExplicitCastPlan.Evaluation primitives.byteOrder
        wrapper.plan.resultPlan
        (callState.write wrapper.plan.resultId callResult)
        finalState output) :
    ∃ code,
      target.value = .code code ∧
        Exec (model primitives.withConcreteBoxing) joins state code
          (.returned output finalState) := by
  exact
    ⟨wrapper.plan.body, wrapper.value,
      wrapper.plan.exec harguments hvalues hcall hresult⟩

/--
Semantic translation certificate for one ordinary code declaration before it
is placed into the exported pass output.
-/
structure ExplicitBoxingCodeTranslation
    (primitives : Primitives)
    (source target : Decl .impure) : Type where
  sourceJoins : JoinEnv
  targetJoins : JoinEnv
  sourceState : State
  targetState : State
  context : ExplicitValueContext
  sourceCode : Code .impure
  preElimCode : Code .impure
  targetCode : Code .impure
  sourceValue :
    source.value = .code sourceCode
  targetValue :
    target.value = .code targetCode
  signature :
    target.toSignature = source.toSignature
  recursive :
    target.recursive = source.recursive
  inlineAttr :
    target.inlineAttr? = source.inlineAttr?
  plan :
    ExplicitCodePlan sourceCode preElimCode
  resources :
    ExplicitCodePlan.PreservationResources primitives plan
      sourceJoins targetJoins sourceState targetState context
  deadElimination :
    ExplicitDeadEliminationCertificate primitives
      preElimCode targetCode

/--
A checked code translation has a real execution of the final, dead-local
eliminated declaration body.
-/
theorem ExplicitBoxingCodeTranslation.semanticPreservation
    {primitives : Primitives}
    {source target : Decl .impure}
    (translation :
      ExplicitBoxingCodeTranslation primitives source target)
    {sourceResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hsource :
      Exec (model primitives.withConcreteBoxing)
        translation.sourceJoins translation.sourceState
        translation.sourceCode sourceResult) :
    ∃ targetResult,
      Exec (model primitives.withConcreteBoxing)
          translation.targetJoins translation.targetState
          translation.targetCode targetResult ∧
        ExplicitExecResultsRelated primitives
          sourceResult targetResult := by
  obtain
      ⟨preElimResult, hpreElim, hrelated⟩ :=
    translation.resources.semanticPreservation hsource
  exact
    translation.deadElimination.simulate
      hrelated hpreElim

/--
The declarations produced for one input declaration before boxed wrappers are
appended.
-/
inductive ExplicitBoxingPrimaryEntry
    (primitives : Primitives) :
    Decl .impure → List (Decl .impure) → Type where
  | extern
      (value : ExternAttrData)
      (hvalue : source.value = .extern value) :
      ExplicitBoxingPrimaryEntry primitives source [source]
  | code
      (auxiliary :
        ExplicitBoxingAuxiliaryDecls auxiliaryDecls)
      (translation :
        ExplicitBoxingCodeTranslation primitives source target) :
      ExplicitBoxingPrimaryEntry primitives source
        (auxiliaryDecls ++ [target])

/--
Per-input ordering of the primary output prefix produced before
`addBoxedVersions`.
-/
inductive ExplicitBoxingPrimaryLayout
    (primitives : Primitives) :
    List (Decl .impure) → List (Decl .impure) → Type where
  | nil :
      ExplicitBoxingPrimaryLayout primitives [] []
  | cons
      (entry :
        ExplicitBoxingPrimaryEntry primitives source block)
      (tail :
        ExplicitBoxingPrimaryLayout primitives sources outputs) :
      ExplicitBoxingPrimaryLayout primitives
        (source :: sources) (block ++ outputs)

/--
Order-preserving wrapper suffix appended after the primary output.

The `skip` constructor records declarations for which the actual pass emitted
no wrapper. The theorem that the compiler's private decision procedure chooses
the corresponding constructor is a separate linkage obligation.
-/
inductive ExplicitBoxingWrapperLayout :
    List (Decl .impure) → List (Decl .impure) → Type where
  | nil :
      ExplicitBoxingWrapperLayout [] []
  | skip
      (tail :
        ExplicitBoxingWrapperLayout sources wrappers) :
      ExplicitBoxingWrapperLayout
        (source :: sources) wrappers
  | emit
      (wrapper :
        ExplicitBoxingWrapperDecl source target)
      (tail :
        ExplicitBoxingWrapperLayout sources wrappers) :
      ExplicitBoxingWrapperLayout
        (source :: sources) (target :: wrappers)

/--
Translation-validation certificate for the complete declaration-array shape
returned by one actual exported pass run.
-/
structure ExplicitBoxingOutputLayout
    (primitives : Primitives)
    (sourceDecls targetDecls : Array (Decl .impure)) : Type where
  passRun :
    ExplicitBoxingPassRun sourceDecls targetDecls
  primaryDecls :
    List (Decl .impure)
  wrapperDecls :
    List (Decl .impure)
  targetLayout :
    targetDecls.toList = primaryDecls ++ wrapperDecls
  primary :
    ExplicitBoxingPrimaryLayout primitives
      sourceDecls.toList primaryDecls
  wrappers :
    ExplicitBoxingWrapperLayout primaryDecls wrapperDecls

/--
A selected semantic translation whose source and target declarations occur in
a validated complete pass layout.
-/
structure ExplicitBoxingOutputCodeMember
    {primitives : Primitives}
    {sourceDecls targetDecls : Array (Decl .impure)}
    (layout :
      ExplicitBoxingOutputLayout primitives
        sourceDecls targetDecls) : Type where
  sourceDecl : Decl .impure
  targetDecl : Decl .impure
  translation :
    ExplicitBoxingCodeTranslation primitives
      sourceDecl targetDecl
  sourceMember :
    sourceDecl ∈ sourceDecls.toList
  targetMember :
    targetDecl ∈ layout.primaryDecls

/--
A selected translated declaration in a validated complete output is an actual
member of the returned array and has the checked semantic simulation.
-/
theorem ExplicitBoxingOutputCodeMember.semanticPreservation
    {primitives : Primitives}
    {sourceDecls targetDecls : Array (Decl .impure)}
    {layout :
      ExplicitBoxingOutputLayout primitives
        sourceDecls targetDecls}
    (member :
      ExplicitBoxingOutputCodeMember layout)
    {sourceResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hsource :
      Exec (model primitives.withConcreteBoxing)
        member.translation.sourceJoins
        member.translation.sourceState
        member.translation.sourceCode sourceResult) :
    Nonempty (ExplicitBoxingPassRun sourceDecls targetDecls) ∧
      member.targetDecl ∈ targetDecls.toList ∧
      ∃ targetResult,
        Exec (model primitives.withConcreteBoxing)
            member.translation.targetJoins
            member.translation.targetState
            member.translation.targetCode targetResult ∧
          ExplicitExecResultsRelated primitives
            sourceResult targetResult := by
  refine
    ⟨Nonempty.intro layout.passRun, ?_,
      member.translation.semanticPreservation hsource⟩
  rw [layout.targetLayout]
  exact List.mem_append_left _ member.targetMember

/--
A selected auxiliary declaration occurring in the primary prefix of a
validated complete pass output.
-/
structure ExplicitBoxingOutputAuxiliaryMember
    {primitives : Primitives}
    {sourceDecls targetDecls : Array (Decl .impure)}
    (layout :
      ExplicitBoxingOutputLayout primitives
        sourceDecls targetDecls) : Type where
  decl : Decl .impure
  auxiliary :
    ExplicitBoxingAuxiliaryDecl decl
  targetMember :
    decl ∈ layout.primaryDecls

/--
A selected auxiliary declaration belongs to the actual returned array and
executes its stored two-let body.
-/
theorem ExplicitBoxingOutputAuxiliaryMember.exec
    {primitives : Primitives}
    {sourceDecls targetDecls : Array (Decl .impure)}
    {layout :
      ExplicitBoxingOutputLayout primitives
        sourceDecls targetDecls}
    (member :
      ExplicitBoxingOutputAuxiliaryMember layout)
    {state sourceState boxedState : State}
    {sourceValue boxedValue : Value}
    {joins : JoinEnv}
    (hsource :
      EvalLet (model primitives.withConcreteBoxing)
        state member.auxiliary.sourceDecl.type
        member.auxiliary.sourceDecl.value
        sourceState sourceValue)
    (hbox :
      EvalLet (model primitives.withConcreteBoxing)
        (sourceState.write
          member.auxiliary.sourceDecl.fvarId sourceValue)
        member.auxiliary.boxedDecl.type
        member.auxiliary.boxedDecl.value
        boxedState boxedValue) :
    Nonempty (ExplicitBoxingPassRun sourceDecls targetDecls) ∧
      member.decl ∈ targetDecls.toList ∧
      ∃ code,
        member.decl.value = .code code ∧
          Exec (model primitives.withConcreteBoxing) joins state code
            (.returned boxedValue
              (boxedState.write
                member.auxiliary.boxedDecl.fvarId boxedValue)) := by
  refine
    ⟨Nonempty.intro layout.passRun, ?_,
      member.auxiliary.exec hsource hbox⟩
  rw [layout.targetLayout]
  exact List.mem_append_left _ member.targetMember

/--
A selected boxed wrapper occurring in the suffix of a validated complete pass
output.
-/
structure ExplicitBoxingOutputWrapperMember
    {primitives : Primitives}
    {sourceDecls targetDecls : Array (Decl .impure)}
    (layout :
      ExplicitBoxingOutputLayout primitives
        sourceDecls targetDecls) : Type where
  sourceDecl : Decl .impure
  targetDecl : Decl .impure
  wrapper :
    ExplicitBoxingWrapperDecl sourceDecl targetDecl
  targetMember :
    targetDecl ∈ layout.wrapperDecls

/--
A selected boxed wrapper belongs to the actual returned array and executes its
stored wrapper body.
-/
theorem ExplicitBoxingOutputWrapperMember.exec
    {primitives : Primitives}
    {sourceDecls targetDecls : Array (Decl .impure)}
    {layout :
      ExplicitBoxingOutputLayout primitives
        sourceDecls targetDecls}
    (member :
      ExplicitBoxingOutputWrapperMember layout)
    {state argumentState callState finalState : State}
    {values : List Value}
    {callResult output : Value}
    {joins : JoinEnv}
    (harguments :
      ExplicitArgsPlan.Evaluation primitives.byteOrder
        member.wrapper.plan.arguments state argumentState)
    (hvalues :
      EvalArgs (model primitives.withConcreteBoxing) argumentState
        member.wrapper.plan.arguments.outputArgs values)
    (hcall :
      (model primitives.withConcreteBoxing).call
        member.wrapper.plan.functionName values
        argumentState callState callResult)
    (hresult :
      ExplicitCastPlan.Evaluation primitives.byteOrder
        member.wrapper.plan.resultPlan
        (callState.write member.wrapper.plan.resultId callResult)
        finalState output) :
    Nonempty (ExplicitBoxingPassRun sourceDecls targetDecls) ∧
      member.targetDecl ∈ targetDecls.toList ∧
      ∃ code,
        member.targetDecl.value = .code code ∧
          Exec (model primitives.withConcreteBoxing)
            joins state code (.returned output finalState) := by
  refine
    ⟨Nonempty.intro layout.passRun, ?_,
      member.wrapper.exec harguments hvalues hcall hresult⟩
  rw [layout.targetLayout]
  exact List.mem_append_right _ member.targetMember

/--
Translation-validation certificate for one code declaration returned by an
actual `explicitBoxing` run.

The array membership fields connect the semantic plan to the concrete input
and output arrays. The recursive provider supplies the named runtime
refinement obligations required by the checked code simulation. The separate
dead-elimination field accounts for the mandatory `elimDeadVars` call between
the code transformation and the returned declaration.
-/
structure ExplicitBoxingValidatedDecl
    (primitives : Primitives)
    (sourceDecls targetDecls : Array (Decl .impure))
    (sourceJoins targetJoins : JoinEnv)
    (sourceState targetState : State)
    (context : ExplicitValueContext) : Type where
  passRun : ExplicitBoxingPassRun sourceDecls targetDecls
  sourceIndex : Nat
  targetIndex : Nat
  sourceDecl : Decl .impure
  targetDecl : Decl .impure
  sourceCode : Code .impure
  preElimCode : Code .impure
  targetCode : Code .impure
  source_at :
    sourceDecls[sourceIndex]? = some sourceDecl
  target_at :
    targetDecls[targetIndex]? = some targetDecl
  source_value :
    sourceDecl.value = .code sourceCode
  target_value :
    targetDecl.value = .code targetCode
  plan : ExplicitCodePlan sourceCode preElimCode
  resources :
    ExplicitCodePlan.PreservationResources primitives plan
      sourceJoins targetJoins sourceState targetState context
  deadElimination :
    ExplicitDeadEliminationCertificate primitives
      preElimCode targetCode

/--
A validated declaration from the actual pass output has a real transformed
execution with a related final result.
-/
theorem ExplicitBoxingValidatedDecl.semanticPreservation
    {primitives : Primitives}
    {sourceDecls targetDecls : Array (Decl .impure)}
    {sourceJoins targetJoins : JoinEnv}
    {sourceState targetState : State}
    {context : ExplicitValueContext}
    (certificate :
      ExplicitBoxingValidatedDecl primitives
        sourceDecls targetDecls
        sourceJoins targetJoins
        sourceState targetState context)
    {sourceResult :
      ExecResult (model primitives.withConcreteBoxing)}
    (hsource :
      Exec (model primitives.withConcreteBoxing)
        sourceJoins sourceState
        certificate.sourceCode sourceResult) :
    Nonempty (ExplicitBoxingPassRun sourceDecls targetDecls) ∧
      targetDecls[certificate.targetIndex]? =
        some certificate.targetDecl ∧
      certificate.targetDecl.value =
        .code certificate.targetCode ∧
      ∃ targetResult,
        Exec (model primitives.withConcreteBoxing)
            targetJoins targetState
            certificate.targetCode targetResult ∧
          ExplicitExecResultsRelated primitives
            sourceResult targetResult := by
  refine
    ⟨Nonempty.intro certificate.passRun, certificate.target_at,
      certificate.target_value, ?_⟩
  obtain
      ⟨preElimResult, hpreElim, hrelated⟩ :=
    certificate.resources.semanticPreservation hsource
  exact
    certificate.deadElimination.simulate
      hrelated hpreElim

end Runtime

end CertiLean

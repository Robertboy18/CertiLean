/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Header
import CertiLean.Contract.Closing
import CertiLean.EndToEnd.Closing.Ground
import CertiLeanTest.Certify.Evaluation

/-!
# `Closing.Input` over `Evaluation.DefinedChecks`

A `Closing.Input` holds `Evaluation.DefinedChecks` and a flag `filtered`, and its
program is checked against `Closing.Input.header`: the header of
`Config.lp64WithFacts inlineClosure` without the external declarations that the lowered
definitions define when `filtered`, that header itself otherwise. The input of an evaluation whose
`Evaluation.Checks` hold is `Closing.Input.ofChecks`, whose arguments are the former fields of
`Closing.Input`, in their order.

The examples state the former declarations word for word at those inputs and prove them by the
current ones:

* the projections of the fields (`checks` at every input that is not `filtered`, last);
* `Closing.Input.programCertificate` and `Closing.Input.program`, at the header of
  `Config.lp64WithFacts inlineClosure` (by definition, as `ofChecks` is not `filtered`);
* `Closing.Input.header_mem`, without the premise `filtered = false`;
* `Closing.bodyCertificate` at that header, with `Closing.headerCertificates inlineClosure`;
* `Closing.Input.headerProgram` and `BodyProfile.headerContract` at the inline-closure header;
* `Evaluation.Valid.definedCertificate`, `definedProgram` and `mem_definedProgram` at the
  filtered header (`header_eq := rfl`), for every configuration, recording and evaluation.

The last examples are a `filtered` input: `identity` at the LP64 header without the declarations
its lowered definitions define, with its program, its initial memory and its body boundaries.
Scope: they cover the one example `identity` and the LP64 configuration; no certify verdict moves.
-/

namespace CertiLeanTest.EndToEnd.ClosingInput

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Tactic.EvaluationTests

section OfChecks

variable (recording : Recording) (evaluation : Evaluation) (inlineClosure : Bool)
  (valid : evaluation.Valid (Config.lp64With inlineClosure) recording)
  (checks : evaluation.Checks (Config.lp64WithFacts inlineClosure) recording) (index : Nat)
  (index_lt : index < evaluation.definitions.length)

/-- The former fields of `Closing.Input` are the arguments of `Closing.Input.ofChecks`, which is
not `filtered`. -/
example :
    let input := Closing.Input.ofChecks recording evaluation inlineClosure valid checks index
      index_lt
    input.recording = recording ∧ input.evaluation = evaluation ∧
      input.inlineClosure = inlineClosure ∧ input.index = index ∧ input.filtered = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The former `Closing.Input.programCertificate`: at the header of
`Config.lp64WithFacts input.inlineClosure`. -/
noncomputable example :
    let input := Closing.Input.ofChecks recording evaluation inlineClosure valid checks index
      index_lt
    Program.Certificate input.recording.moduleName input.recording.declarationNames
      (input.evaluation.output input.recording) input.resolved input.runtime
      LP64ClightContext.context (Config.lp64WithFacts input.inlineClosure).header
      Config.lp64.main :=
  (Closing.Input.ofChecks recording evaluation inlineClosure valid checks index
    index_lt).programCertificate

/-- The former `Closing.Input.program` is `Evaluation.Valid.program` at the header of
`Config.lp64WithFacts inlineClosure`. -/
example :
    (Closing.Input.ofChecks recording evaluation inlineClosure valid checks index
      index_lt).program = valid.program (Config.lp64WithFacts inlineClosure) checks :=
  rfl

/-- The former `Closing.Input.header_mem`. -/
example {identifier : Clight.Ident} {definition : Clight.GlobDef}
    (lp64 : inlineClosure = false)
    (lookup : lp64Header.definitions.lookup identifier = some definition) :
    (identifier, definition) ∈
      (Closing.Input.ofChecks recording evaluation inlineClosure valid checks index
        index_lt).program.input.definitions :=
  Closing.Input.header_mem lp64 lookup rfl

/-- The former `Closing.Input.headerProgram`: checked against the inline-closure header
by `EndToEnd.inlineHeader_eq`. -/
example (inline : inlineClosure = true) :
    (Closing.Input.ofChecks recording evaluation inlineClosure valid checks index
      index_lt).headerProgram inline =
      (Closing.Input.ofChecks recording evaluation inlineClosure valid checks index
        index_lt).programCertificate.lp64_headerCheckedProgram [] (inlineHeader_eq inline) :=
  rfl

/-- The former `BodyProfile.headerContract`: at the header of
`Config.lp64WithFacts input.inlineClosure`. -/
noncomputable example (inline : inlineClosure = true) (globals : GlobalInfo)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    let input := Closing.Input.ofChecks recording evaluation inlineClosure valid checks index
      index_lt
    BodyProfile input.program (EndToEnd.headerContractRuntime input.program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (EndToEnd.Config.lp64WithFacts input.inlineClosure).header
      (Source.Model.prims.withPartialApply globals) :=
  BodyProfile.headerContract
    (Closing.Input.ofChecks recording evaluation inlineClosure valid checks index index_lt)
    inline globals entry entryHeap

end OfChecks

section BodyCertificate

open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The former `Closing.bodyCertificate`: at the header of
`Config.lp64WithFacts inlineClosure`, whose boundaries are `Closing.headerCertificates`. -/
example
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {main : Clight.Ident} {inlineClosure : Bool}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context (Config.lp64WithFacts inlineClosure).header
        main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation : ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation} {outerMemory : Memory.State}
    {sourceState : CertiLean.Runtime.State} {code : Code .impure}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code LP64ClightContext.context lowered
        continuation}
    {fragment : Fragment}
    (root :
      LocatedRoot program runtime projectionIds directContext lowered
        continuation entryLocals entryTemps allocation outerMemory JoinEnv.empty sourceState code
        emitted)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (accepts : fragment.accepts directContext code = true)
    (contract : fragment.Contract primitives)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (sourceExecution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty sourceState code sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation program runtime primitives projectionIds
          continuation.callContinuation entryLocals allocation)
        directContext LP64ClightContext.context (Clight1FunctionEntry program runtime) lowered
        continuation entryLocals entryTemps outerMemory JoinEnv.empty sourceState code
        sourceResult emitted) :=
  Closing.bodyCertificate root checkedProgramInput directContext_eq functionNames accepts contract
    sourceTyped sourceExecution (Closing.headerCertificates inlineClosure)

end BodyCertificate

section Defined

variable {cfg : Config} {r : Recording} {e : Evaluation}

/-- The former `Evaluation.Valid.definedCertificate`: at the filtered header itself. -/
noncomputable example (valid : e.Valid cfg r) (facts : cfg.Facts)
    (checks : e.DefinedChecks facts r) :
    Program.Certificate r.moduleName r.declarationNames (e.output r)
      valid.section r.runtime cfg.context (facts.header.withoutDefined e.lowered.definitions)
      cfg.main :=
  valid.definedCertificate facts checks rfl

/-- The former `Evaluation.Valid.definedProgram`: the program of that certificate. (The former
statement of `mem_definedProgram` is its statement at `rfl`.) -/
example (valid : e.Valid cfg r) (facts : cfg.Facts) (checks : e.DefinedChecks facts r) :
    (valid.definedProgram facts checks rfl).input =
      (valid.definedCertificate facts checks rfl).program :=
  rfl

end Defined

/-- `identity` as a `filtered` input: its program is checked against the LP64 header without the
declarations its lowered definitions define (`Closing.Input.header`), it has an initial memory
(`Closing.Input.initialMemory_exists`, the `filtered` case) and its header supplies the
`lean_box` and literal boundaries (`Closing.Input.headerCertificates`). -/
example : ∃ input : Closing.Input, input.filtered = true ∧
    input.evaluation = identityEvaluation ∧
    input.header =
      Config.lp64Facts.header.withoutDefined identityEvaluation.lowered.definitions ∧
    (∃ memory, Global.initialMemory input.program.input = some memory) ∧
    Nonempty
        (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context input.header) ∧
      Nonempty
        (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
          input.header) :=
  let input : Closing.Input :=
    { recording := identity.certified.record
      evaluation := identityEvaluation
      inlineClosure := false
      valid := identityValid
      checks := identityChecks.defined
      filtered := true
      kept := Bool.noConfusion
      clight1 _ := rfl
      definable := identityChecks.definesOnly _ _
      index := 0
      index_lt := by decide +kernel
      whole := Closing.file identityEvaluation false true
      contains := Closing.file_contains_self (filtered := true) identityValid
        identityChecks.defined nofun
      starts := Closing.file_initialMemory_exists (filtered := true) identityValid
        identityChecks.defined nofun fun _ => rfl }
  ⟨input, rfl, rfl, rfl, input.initialMemory_exists, input.headerCertificates⟩

/-- The filtered header of `identity` is the LP64 header: its lowered definitions define no header
declaration (`Evaluation.Checks.withoutDefined_eq`). -/
example :
    Config.lp64Facts.header.withoutDefined identityEvaluation.lowered.definitions =
      Config.lp64Facts.header :=
  identityChecks.withoutDefined_eq

/-- The former projection `Closing.Input.checks`, at every input that is not `filtered` (the
inputs `Closing.Input.ofChecks` of the former fields): `Evaluation.Checks` against
the header of `Config.lp64WithFacts input.inlineClosure`, since that header is its own filtered
header there (`kept`). A `filtered` input has only `Evaluation.DefinedChecks`. -/
example (input : Closing.Input) (unfiltered : input.filtered = false) :
    input.evaluation.Checks (Config.lp64WithFacts input.inlineClosure) input.recording := by
  have same := input.kept unfiltered
  have disjoint := input.checks.disjoint
  have resolved := input.checks.resolved
  rw [same] at disjoint resolved
  exact ⟨input.checks.render_eq, input.checks.own, disjoint, resolved⟩

end CertiLeanTest.EndToEnd.ClosingInput

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Covered.Read
import CertiLeanExamples.FirstExport.Certificate
import CertiLean.Simulation.Concrete.Heap.Covered.ReadModule
import CertiLean.Simulation.Concrete.Heap.PersistentReadModule

/-!
# Instances of the premises of a covered run after reads

* `coveredRead_noTables`: every premise of `CoveredReadReady.countedReturnRecursive` beyond those
  of `CoveredRunReady.countedReturnRecursive` holds at the empty tables, for every program: the
  empty table is placed in every memory (`StaticValues.placed_nil`) and the premises on the
  entries and cells hold vacuously. So the counted simulation of a covered body is the case
  `CoveredReadReady.covered`.
* `coveredRead_warmReads`: the premise `reads` (and `onceReads`) holds for every table at the
  primitives with warm cells that store the values of the table
  (`Primitives.withWarmCells_call_eq`).
* `coveredTablesWarm_noTables`: the premise `CoveredTablesWarm` of
  `CoveredReadReady.countedClightCallReturnAt` holds at the empty tables in every world whose
  reserved blocks are valid, for every program.
* `emptyModule_coveredRead`: the module `[]` with no signatures and empty tables is a
  `CoveredReadModule` at the trivial premise; its closed calls are `CoveredCallRunsAbove`
  (`emptyModule_coveredCallRunsAbove`).
-/

namespace CertiLeanTest.Heap.CoveredRead

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}

/-- The premises of the reads hold at the empty tables: a covered body read through
`CoveredReadReady.covered` has its counted simulation, for every program. -/
theorem coveredRead_noTables {returnType : Expr} {finalHeadroom : Nat}
    {frame : List CertiLean.Runtime.Value}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom headroom owned code)
    (bounded : 1 + headroom < 2 ^ 31) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom (CoveredFact frame owned)
      code :=
  (CoveredReadReady.covered (pointers := []) (cells := []) ready).countedReturnRecursive
    checkedProgramInput directTarget functionNames compatibility runs
    (staticValue := fun _ => .erased) (value := fun _ => .erased)
    (StaticValues.placed_nil _ _ _ _ _) (fun _ member => by cases member)
    (definitionNamesNodup_of certified checkedProgramInput) (fun _ member => by cases member)
    (fun member => by cases member) (fun _ member => by cases member) bounded

/-- The premise `reads` holds for every table at the primitives with warm cells that store the
values of the table. -/
theorem coveredRead_warmReads {pointers : List (Name × Clight.Ident)}
    {staticValue : Name → SourceValue} :
    ∀ entry ∈ pointers, ∀ {arguments state finalState result},
      (primitives.withWarmCells fun name => some (staticValue name)).call entry.1 arguments state
          finalState result →
        finalState = state ∧ result = staticValue entry.1 :=
  fun _ _ _ _ _ _ call => CertiLean.Runtime.Primitives.withWarmCells_call_eq rfl call

/-- The caller premise of the counted call after reads holds at the empty tables in every world
whose reserved blocks are valid. -/
theorem coveredTablesWarm_noTables {input : Clight.ProgramInput} {value : Name → SourceValue}
    {allocation : BlockAllocation} {memory : Memory.State}
    (valid : ∀ block, reserved block → memory.validBlock block) :
    CoveredTablesWarm directContext input [] [] value reserved allocation memory := by
  refine ⟨StaticValues.placed_nil _ _ _ _ _, ?_, valid⟩
  intro _ member
  simp at member

/-- The module `[]` with no signatures and empty tables, at the certificate of
`CertiLean.EndToEnd.FirstExport`, is a `CoveredReadModule` at the trivial premise over every
runtime interface, primitives and values: the trivial premise passes to every world, and every
other field is about a signature, a table entry or a declaration. -/
theorem emptyModule_coveredRead (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) (value : Name → SourceValue) :
    CoveredReadModule (certified := CertiLean.EndToEnd.FirstExport.programCertificate)
      (program := CertiLean.EndToEnd.FirstExport.checked) (runtime := runtime)
      (fun _ _ _ => True) Program.GeneratedMainInlineHeader.identifiers.projection primitives []
      (fun _ => none) [] [] value where
  input_eq := CertiLean.EndToEnd.FirstExport.checked_input
  declaration_eq := fun _ _ signature_eq => by cases signature_eq
  primitive := fun _ _ _ _ _ _ => rfl
  distinct := fun _ _ signature_eq => by cases signature_eq
  transport := fun _ _ _ _ _ _ _ _ => trivial
  mono := fun _ _ _ _ _ _ => trivial
  tables := fun _ _ signature_eq => by cases signature_eq
  valueTyped := by intro _ member; simp at member
  reads := by intro _ member; simp at member
  onceReads := by intro _ member; simp at member
  undeclared := by intro _ member; simp at member
  ready := fun _ _ signature_eq => by cases signature_eq

/-- The closed calls of the module `[]` are `CoveredCallRunsAbove` at the trivial premise and no
signatures (`CoveredReadModule.coveredCallRunsAbove` of `emptyModule_coveredRead`). -/
theorem emptyModule_coveredCallRunsAbove
    (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) :
    CoveredCallRunsAbove (fun _ _ _ => True) CertiLean.EndToEnd.FirstExport.checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection
      { primitives with
        call := CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) []
          primitives.call CertiLean.Source.Model.enter CertiLean.Source.Model.leave }
      (certified := CertiLean.EndToEnd.FirstExport.programCertificate) (fun _ => none) :=
  (emptyModule_coveredRead runtime primitives fun _ => .erased).coveredCallRunsAbove

/-- The premise of `ReadCallRefines true` on the table holds at every state for a table whose
values are tagged: a tagged value is persistent and no unboxed scalar. -/
example (pointers : List (Name × Clight.Ident)) (state : CertiLean.Runtime.State)
    (payload : Nat) :
    ∀ entry ∈ pointers,
      state.Persistent ((fun _ => .tagged payload : Name → SourceValue) entry.1) ∧
        ∀ scalar, (fun _ => .tagged payload : Name → SourceValue) entry.1 ≠ .scalar scalar :=
  fun _ _ => ⟨fun _ same => (nomatch same), fun _ same => (nomatch same)⟩

/-- The module `[]` with no signatures and empty tables is a `PersistentReadModule` at the trivial
premise over every primitives that keep the uncounted objects. -/
example (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) (keep : primitives.KeepsUncounted)
    (value : Name → SourceValue) :
    PersistentReadModule (certified := CertiLean.EndToEnd.FirstExport.programCertificate)
      (program := CertiLean.EndToEnd.FirstExport.checked) (runtime := runtime)
      (fun _ _ _ => True) Program.GeneratedMainInlineHeader.identifiers.projection primitives []
      (fun _ => none) [] [] value where
  input_eq := CertiLean.EndToEnd.FirstExport.checked_input
  declaration_eq := fun _ _ signature_eq => by cases signature_eq
  primitive := fun _ _ _ _ _ _ => rfl
  distinct := fun _ _ signature_eq => by cases signature_eq
  transport := fun _ _ _ _ _ _ _ _ => trivial
  mono := fun _ _ _ _ _ _ => trivial
  tables := fun _ _ signature_eq => by cases signature_eq
  valueTyped := by intro _ member; simp at member
  reads := by intro _ member; simp at member
  onceReads := by intro _ member; simp at member
  undeclared := by intro _ member; simp at member
  keep
  ready := fun _ _ signature_eq => by cases signature_eq
  delFree := by intro _ member; simp at member

end CertiLeanTest.Heap.CoveredRead

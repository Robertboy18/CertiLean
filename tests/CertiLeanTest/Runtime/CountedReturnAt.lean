/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.CountedReturnAt

/-!
# The counted route of a callee body at the invariant `True`

`CalleeBodyReadyWith.countedReturnRecursiveAt` at `extra := True`: every law that the route takes
of its invariant holds there (`trueKeeps` for `TieKeeps`, each of the next six by `intros; trivial`,
and the partial-application law at the code map of each callee, `papCallee.codePointer`), so the
route applies to every certified body at the counts alone. The theorem below holds for every
program, callee, call relation, headroom and body of its premises.
-/

namespace CertiLeanTest.Runtime.CountedReturnAt

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.GeneratedMain
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The invariant `True` has the laws of `TieKeeps`. -/
theorem trueKeeps (projectionIds : ProjectionHeaderClight.Identifiers) :
    TieKeeps projectionIds fun _ _ _ => True := by
  constructor <;> intros <;> trivial

/-- `CalleeBodyReadyWith.countedReturnRecursiveAt` at the invariant `True`. -/
theorem countedReturnRecursiveAt_true
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {headroom finalHeadroom : Nat}
    (refined : CallsRefineAt (WithCounts headroom (fun _ _ _ => True)) program runtime projectionIds P functions R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CallsRefineWith
          (fun name =>
            EntriesRun (ClightCallRunAt (WithCounts headroom (fun _ _ _ => True)) program runtime projectionIds)
              P name)
          P functions R)
    (room : 1 + headroom < 2 ^ 31)
    (le : finalHeadroom ≤ headroom)
    {counted : Bool}
    (atZero : counted = true → headroom = 0)
    {code : Code .impure}
    {statics : StaticValues}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        counted statics.pointers cells false false code)
    {calls : Bool}
    (keepsCounted :
      counted = true → ({ primitives with call := R } : Runtime.Primitives).KeepsCountedAt calls)
    (guarded : counted = true → Runtime.setsGuarded calls [] [] code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {result : Runtime.Value}
    {bodyState : Runtime.State}
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (placed :
      statics.PlacedAt callee.directContext program.input reserved rootAllocation rootMemory)
    (staticReads :
      ∀ entry ∈ statics.pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = statics.value entry.1) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      (.returned result bodyState)
      (FramedResultRelation reserved rootMemory returnType
        (ResultRelationAt (WithCounts finalHeadroom (fun _ _ _ => True)) program runtime
          { primitives with call := R } projectionIds executionContinuation.callContinuation
          targetLocals rootAllocation))
      code (entryPremises := [CountsReady headroom, fun _ _ _ => True, fun _ _ _ => True]) :=
  CalleeBodyReadyWith.countedReturnRecursiveAt checkedProgramInput baseContext_eq closed
    (extra := fun _ _ _ => True) (trueKeeps _) (by unfold KeepsIncrementZero; intros; trivial)
    (by unfold KeepsReplaceStore; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (fun _ _ _ papCallee => ⟨_, papCallee.codePointer, by intros; trivial⟩) refined
    entries room le atZero ready keepsCounted guarded returnsReady valueTyped filled onceReads placed
    staticReads

end CertiLeanTest.Runtime.CountedReturnAt

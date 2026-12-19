/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.NumericReturn
import CertiLean.Simulation.Concrete.Heap.DecrementCall
import CertiLean.Simulation.Concrete.Body.Ready

/-!
# Releasing a constructor after retaining its numeric fields

The projected objects survive the parent release. The remaining body can use
the existing numeric decrement rules, even when several fields alias.
-/

namespace CertiLean.Runtime
open Lean Lean.Compiler.LCNF
namespace RetainedPrefix

variable {s t u : State} {parent : Address} {info : CtorInfo} {fields : List Value} {i : Nat}

/-- A projected child is reachable from its parent. Release readiness therefore
gives its count kind and positivity. The counted increment rule supplies
room for one more reference through CountsFit. -/
theorem stepOfFit (pre : RetainedPrefix s parent info fields i)
    {v : Value} {check : Bool} {x : FVarId}
    (projection : ObjectProjection i (.heap parent) s t v)
    (inc : Increment v 1 check false (t.write x v) u)
    {roots : List Value} {closures bigs scalars arrays : Bool}
    (ready : ReleaseReady s roots closures bigs scalars arrays)
    (reached : ReachesWith arrays s roots parent)
    (fits : CertiLean.CompCert.V318.Concrete.Runtime.CountsFit 1 (t.write x v)) :
    RetainedPrefix u parent info fields (i+1) := by
  apply pre.step projection inc
  intro a obj eq lookup
  subst v
  cases projection with
  | constructor found payload field =>
    cases Option.some.inj (pre.lookup.symm.trans found)
    cases payload
    obtain ⟨actual, actualLookup, kind⟩ := ready a
      (.field reached pre.lookup rfl rfl (List.mem_of_getElem? field))
    cases Option.some.inj (lookup.symm.trans actualLookup)
    rcases kind with uncounted | ⟨n, single, _, bound⟩
    · exact .inl uncounted
    have room := fits a obj lookup
    rw [single] at room
    have refs := State.refsTo_le_heapRefs (arrays := arrays) (address := a) pre.lookup pre.numeric.1
    change fields.count (.heap a) ≤ s.heapRefs a arrays at refs
    have positive := List.count_pos_iff.mpr (List.mem_of_getElem? field)
    exact .inr ⟨n, single, by omega, room⟩

end RetainedPrefix
end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The parent reached its full retained prefix. Every dropped local either
reads a projected child or already has an independent numeric fact. -/
def RetainedDrops (x : FVarId) (drops : List FVarId) (s : Runtime.State) : Prop :=
  ∃ a info fields, s.read x = some (.heap a) ∧
    CertiLean.Runtime.RetainedPrefix s a info fields fields.length ∧
    ∀ y ∈ drops, ∀ b, s.read y = some (.heap b) → s.BigAt b ∨ .heap b ∈ fields

/-- Any remaining decrement in the numeric suffix may use the old numeric fact
or the numeric payload of a retained field. Reads persist across release. -/
theorem RetainedDrops.dropsBig {x : FVarId} {drops : List FVarId} {s : Runtime.State}
    (h : RetainedDrops x drops s) : s.DropsBig drops := by
  obtain ⟨_, _, fields, _, pre, locals⟩ := h
  intro y member b read
  rcases locals y member b read with big | projected
  · exact big
  exact pre.numeric.2 pre.lookup ⟨fields, _, _, rfl, projected⟩

/-- Eliminate a validated unchecked decrement. The body certificate gives
the actual external header and runtime layer. The retained prefix supplies the
release proof, and the suffix receives the numeric fact at unchanged headroom. -/
theorem CalleeBodyReadyWith.retainedDecWithBase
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {callee : GeneratedCallee program runtime}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {tails : Bool}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    {objectId : FVarId}
    {next : Code .impure} {drops : List FVarId}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat}
    {base : Runtime.Primitives}
    (body : CalleeBodyReadyWith certified program runtime projectionIds P base functions
      callee true pointers cells tails true (.dec objectId 1 false false none next))
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive : CalleeBodyReadyWith certified program runtime projectionIds P base functions
      callee true pointers cells tails true next →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds callee.directContext callee.lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => sourceState.DropsBig drops, extra]))
    (adapt : Runtime.DecrementRefinement base → Runtime.DecrementRefinement primitives) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 false false none next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => RetainedDrops objectId drops sourceState, extra]) := by
    cases body with
    | externalDec _ _ includes header decrementRefinement nextReady =>
      refine LocatedEntryRelation.countedDecCallRecursiveWith (certified := certified)
        (closures := false) (cells := []) includes (adapt decrementRefinement) checkedProgramInput
        header functionNames ?_ ?_ extraDecrement extraRelease extraPreserve
        (fun h => nomatch h) (nextRecursive nextReady)
      · rintro s ⟨_, _, _, read, pre, _⟩
        exact DecrementKept.decrementReady (pre.decrementKept read)
      · intro s t v holds _ dec
        exact holds.dropsBig.decrement dec

/-- Specialization to the primitives used for checking the body. -/
theorem CalleeBodyReadyWith.retainedDec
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {callee : GeneratedCallee program runtime}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {tails : Bool}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    {objectId : FVarId}
    {next : Code .impure} {drops : List FVarId}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat}
    (body : CalleeBodyReadyWith certified program runtime projectionIds P primitives functions
      callee true pointers cells tails true (.dec objectId 1 false false none next))
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive : CalleeBodyReadyWith certified program runtime projectionIds P primitives functions
      callee true pointers cells tails true next →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds callee.directContext callee.lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => sourceState.DropsBig drops, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation
      (.dec objectId 1 false false none next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => RetainedDrops objectId drops sourceState, extra]) :=
  CalleeBodyReadyWith.retainedDecWithBase (certified := certified)
    checkedProgramInput functionNames body extraDecrement extraRelease extraPreserve nextRecursive (fun h => h)

end CertiLean.CompCert.V318.Concrete.Runtime

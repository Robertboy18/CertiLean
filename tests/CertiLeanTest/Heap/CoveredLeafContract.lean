/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Covered.LeafContract

/-!
# The covered runs of `CoveredLeafReady` bodies

`CoveredLeafReady.leafRecursiveWith` asks of the covered runs the simulation under the entry
premises `CountsReady`, `LeafCovered` and `extra` (`covered`). Proved here: at the premises of
`CoveredRunReady.leafRecursiveAbove`, that theorem gives `covered`, so every `CoveredLeafReady`
body has the counted simulation to `CountedResultRelation`. Also proved: the `Nat.add` calls of
`natAddPrims` meet the premises `prim`, `grows` and `resultBoxed` of the `primLet` constructor at
every local of every context (`natAddPrims_premises`).
-/

namespace CertiLeanTest.CoveredLeafContract

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- At the premises of `CoveredRunReady.leafRecursiveAbove`, every `CoveredLeafReady` body has a
counted simulation to `CountedResultRelation` under the entry premises `CountsReady headroom`,
`LeafCovered` for the values of `owned` and the frame, and `extra`: `covered` is
`CoveredRunReady.leafRecursiveAbove`. -/
theorem leafRecursiveWith_counted {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {ghost : MpzGhost}
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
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
    (runs :
      CoveredCallRunsKindAbove CertiLean.Runtime.Payload.Leaf extra above program runtime
        projectionIds primitives signatures)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (ties :
      ∀ {allocation : BlockAllocation} {source : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation source memory → ghost.headed.Ties allocation source.heap memory)
    (keeps : TieKeeps projectionIds extra)
    (keepsIncrement : KeepsIncrementZero extra)
    (keepsDecrement : KeepsDecrement extra)
    (keepsRelease : KeepsRelease extra)
    (keepsErase : KeepsErase extra)
    (keepsFree : KeepsFree extra)
    (keepsStore : KeepsReplaceStore extra)
    (keepsPreserve : KeepsPreserveTarget extra)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredLeafReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom P functions extra headroom
        owned code)
    (bounded : 1 + headroom < 2 ^ 31) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code [] none
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          CertiLean.Runtime.LeafCovered (owned.filterMap sourceState.read ++ frame)
            sourceState, extra]) :=
  CoveredLeafReady.leafRecursiveWith aboveAt keeps keepsPreserve
    (fun covered bounded =>
      covered.leafRecursiveAbove checkedProgramInput directTarget functionNames compatibility
        runs aboveAt ties keeps keepsIncrement keepsDecrement keepsRelease keepsErase keepsFree
        keepsStore keepsPreserve bounded)
    ready bounded

/-- The source model's primitives whose calls are the `Nat.add` steps of `Prim`: two numbers and
the literal of their sum. -/
def natAddPrims : CertiLean.Runtime.Primitives :=
  { CertiLean.Source.Model.prims with
    call := fun name values state finalState result =>
      ∃ a b first second, name = ``Nat.add ∧ values = [first, second] ∧
        CertiLean.Source.Model.NatRep state a first ∧
        CertiLean.Source.Model.NatRep state b second ∧
        CertiLean.Runtime.LiteralEvaluation RuntimeLimits.lean64
          (.nat (a + b)) state finalState result }

/-- The calls of `natAddPrims` meet the premises `prim`, `grows` and `resultBoxed` of
`CoveredLeafReady.primLet` at every local of every context: they are `Prim` steps on two
arguments, keep the state with a tagged result or allocate one big number, and return no
scalar. -/
theorem natAddPrims_premises (context : Direct.Context) (id : FVarId) :
    (∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
        (result : CertiLean.Runtime.Value),
        natAddPrims.call ``Nat.add values state finalState result →
          CertiLean.Source.Model.Prim ``Nat.add values state finalState result ∧
            ¬ (finalState = state ∧ values = [result])) ∧
      (∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
          (result : CertiLean.Runtime.Value),
          natAddPrims.call ``Nat.add values state finalState result →
            (finalState = state ∧ ∀ address, result ≠ .heap address) ∨
              ∃ n, (finalState, result) =
                state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)) ∧
      (∀ (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
          (scalar : CertiLean.Runtime.Scalar),
          natAddPrims.call ``Nat.add values state finalState (.scalar scalar) →
            ScalarLocal context id) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ _ _ _ ⟨a, b, first, second, -, rfl, ha, hb, hr⟩
    exact ⟨.natAdd ha hb hr, fun ⟨_, single⟩ => by simp at single⟩
  · rintro _ _ _ _ ⟨a, b, first, second, -, rfl, -, -, hr⟩
    cases hr with
    | natImmediate => exact .inl ⟨rfl, fun _ => nofun⟩
    | natMPZ => exact .inr ⟨_, rfl⟩
  · rintro _ state _ scalar ⟨a, b, first, second, -, rfl, -, -, hr⟩
    generalize same : CertiLean.Runtime.Value.scalar scalar = result at hr
    cases hr with
    | natImmediate => cases same
    | natMPZ =>
        rw [CertiLean.Runtime.State.allocate_value] at same
        cases same

end CertiLeanTest.CoveredLeafContract

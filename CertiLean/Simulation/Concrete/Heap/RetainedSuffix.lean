/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.CountedDrops
import CertiLean.Simulation.Concrete.Heap.RetainedFields

/-!
# Numeric suffixes after retaining a constructor's fields

The ordinary counted contract route uses one entry premise and a source
invariant. The retained-field steps split the same premise into target counts,
a source fact and the other target condition. At the suffix the located entry
already bounds the source heap, so the release need only pass numeric locals.
-/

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

variable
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

/-- Check all the numeric suffix sites against the same locals. They may
include projected values, later numeric temporaries and arguments passed on
to another member. A checked drop needs the ghost header only for a live
big number. -/
theorem CountedSites.of_dropsBig
    {code : Code .impure} {drops : List FVarId}
    {pre : Name → List Runtime.Value → Runtime.State → Prop}
    {ghost : MpzGhost}
    (keeps : DropsKeeps projectionIds extra)
    (ties : ∀ {allocation : BlockAllocation} {s : Runtime.State} {memory : Memory.State},
      extra allocation s memory → ghost.headed.Ties allocation s.heap memory)
    (primitivesKeep : primitives.KeepsBig)
    (covered : ∀ x ∈ countedDecIds code, x ∈ drops)
    (bigLets : ∀ d ∈ ContractLine.countedLets code, Runtime.BigLet primitives drops d)
    (calls : CallArgumentsPre pre drops code) :
    CountedSites projectionIds extra primitives pre true false
      (fun _ => some fun s => s.HeapBelowNext ∧ s.DropsBig drops) code false :=
  CountedSites.of_invariant
    (invariant := some fun s => s.HeapBelowNext ∧ s.DropsBig drops)
    (fun holds step => step.keepsBigBelow.dropsBig holds)
    (fun holds set => set.keepsBigBelow.dropsBig holds)
    (fun holds set => set.keepsBigBelow.dropsBig holds)
    (fun d member =>
      Runtime.State.DropsBig.letPreserves_bigLet primitivesKeep (bigLets d member))
    (fun _ member _ _ shape _ _ holds => calls _ member _ _ shape holds.2)
    (fun _ x member =>
      CountedDropReady.of_mpz ⟨⟨ghost, ties⟩, keeps.decrement, keeps.release,
        fun holds read lookup => (holds.2 (covered x member) read).2 lookup,
        fun holds _ dec => dec.keepsBigBelow.dropsBig holds⟩)

/-- Compose the retained sequence with a suffix in the form returned by
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops`. The root may have
any return type. The count budget for the prefix is the number of fields plus
the budget the suffix requests. The body may be checked at base primitives
and executed with closed calls. Only the decrement contract must transfer. -/
theorem BodyModule.retainedFieldsOnDropsWithBase
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (directTarget : callee.directContext.target = Surface.TargetModel.lp64)
    {base : Runtime.Primitives}
    {profile : BodyProfile program runtime projectionIds runtimeHeader base}
    {module : BodyModule program functions} {witness : BodyWitness}
    {objectId : FVarId} {index arity : Nat} {fields : List (LetDecl .impure × Bool)}
    {body next : Code .impure} {drops : List FVarId} {tails : Bool}
    {returnType : Expr}
    {headroom : Nat}
    (parsed : Retaining.split? objectId body = some (fields, next))
    (length : index + fields.length = arity)
    (ordered : Retaining.check objectId index fields = true)
    (checked : module.checkAtWith profile P callee true true (Retaining.witness witness fields)
      body = true)
    (holes : ∀ hole ∈ witness.holes next,
      CalleeBodyReadyWith certified program runtime projectionIds P base functions callee
        true module.statics module.cells tails true hole)
    (keeps : DropsKeeps projectionIds extra)
    (extraLet : KeepsLetAssign extra)
    (nextRecursive : CalleeBodyReadyWith certified program runtime projectionIds P base
      functions callee true module.statics module.cells tails true next →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
        (some fun s => s.HeapBelowNext ∧ s.DropsBig drops)
        program runtime primitives projectionIds callee.directContext callee.lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next [] none [WithCounts headroom extra])
    (adapt : Runtime.DecrementRefinement base → Runtime.DecrementRefinement primitives) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some (Retaining objectId arity index drops)) program runtime primitives projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation
      body [] none [WithCounts (headroom + fields.length) extra] := by
  rw [Retaining.split_sound parsed] at checked ⊢
  apply LocatedRecursiveWith.withCounts_of_counted (otherType := default)
  refine BodyModule.retainedFieldsWithBase (certified := certified) (drops := drops)
    checkedProgramInput functionNames compatibility directTarget length ordered checked holes
    keeps.increment extraLet keeps.decrement keeps.release keeps.preserveTarget ?_ adapt
  intro ready valid avoids below unreserved _ _ _ _ _ located counts big tied typed
  exact nextRecursive ready valid avoids below unreserved located ⟨counts, tied⟩ typed
    ⟨located.entry.invariant.state.runtime.sourceWellFormed.heapBelowNext, big⟩

/-- Specialization to the primitives used for checking the body. -/
theorem BodyModule.retainedFieldsOnDrops
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        callee.directContext callee.lowered.function)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (directTarget : callee.directContext.target = Surface.TargetModel.lp64)
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {witness : BodyWitness}
    {objectId : FVarId} {index arity : Nat} {fields : List (LetDecl .impure × Bool)}
    {body next : Code .impure} {drops : List FVarId} {tails : Bool}
    {returnType : Expr}
    {headroom : Nat}
    (parsed : Retaining.split? objectId body = some (fields, next))
    (length : index + fields.length = arity)
    (ordered : Retaining.check objectId index fields = true)
    (checked : module.checkAtWith profile P callee true true (Retaining.witness witness fields)
      body = true)
    (holes : ∀ hole ∈ witness.holes next,
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true module.statics module.cells tails true hole)
    (keeps : DropsKeeps projectionIds extra)
    (extraLet : KeepsLetAssign extra)
    (nextRecursive : CalleeBodyReadyWith certified program runtime projectionIds P primitives
      functions callee true module.statics module.cells tails true next →
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
        (some fun s => s.HeapBelowNext ∧ s.DropsBig drops)
        program runtime primitives projectionIds callee.directContext callee.lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next [] none [WithCounts headroom extra]) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some (Retaining objectId arity index drops)) program runtime primitives projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation
      body [] none [WithCounts (headroom + fields.length) extra] :=
  BodyModule.retainedFieldsOnDropsWithBase (certified := certified)
    checkedProgramInput functionNames compatibility directTarget
    parsed length ordered checked holes keeps extraLet nextRecursive (fun h => h)

end CertiLean.CompCert.V318.Concrete.Runtime

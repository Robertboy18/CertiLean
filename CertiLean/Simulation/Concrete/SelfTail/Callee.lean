/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.Callee
public import CertiLean.Simulation.Concrete.SelfTail.Let

/-!
# The self tail call of a generated function

`JoinedCallee.selfTailLetWith` is the located step of a self tail call
(`LocatedRecursiveWith.selfTailLetWith`, `SelfTail/Let.lean`) of a generated function `callee` of
a program assembled from a `Program.Certificate`, at every root frame, invariant, list of entry
premises and result relation: the program environment of the step comes from the callee's own
fields (its emitter context, its function names and the label layout of its emission), so the
step needs only the self tail site (`SelfTailSite`), a box header and the restart of the call at
`_start` (`SelfTailRestartWith`). `JoinedCallee.selfTailFramed` is its framed form, from the
restarts of the self tail calls (`SelfTailRestart`) at every continuation.
A located simulation at an invariant under the entry premises that restate it
(`invariantPremises`) is one without them (`LocatedRecursiveWith.of_invariantPremises`), so a
restart may be given the invariant at the call; further entry premises weaken a restart
(`SelfTailRestartWith.append_entryPremises`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

section

variable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    (callee : JoinedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {declaration : LetDecl .impure} {next : Code .impure}

include checkedProgramInput baseContext_eq

/-- A self tail call in a generated function, with the name check in assignment order. -/
theorem JoinedCallee.selfTailLetWithOrdered
    (site : OrderedTail callee.directContext declaration next)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {frame : Option RootFrame} {invariant : Option (CertiLean.Runtime.State → Prop)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {entryPremises :
      List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (restart :
      SelfTailRestartWith frame primitives projectionIds targetLocals rootAllocation
        (callee.placement.rebaseContinuation executionContinuation) site.argumentArray
        declaration.fvarId entryPremises resultRelation) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      root entryPremises := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  exact
    LocatedRecursiveWith.selfTailLetWithOrdered (certified := certified)
      (functionDeclaration := callee.declaration)
      ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header site
      (callee.placement.rebaseContinuation executionContinuation)
      (callee.placement.emittedLabelLayout callee.context_eq callee.functionInfo callee.active
        callee.value callee.functionEmission main).1
      restart

/--
**The located step of a self tail call of a generated function, at every root frame, invariant,
list of entry premises and result relation.** Let `callee` be a generated function of the program
`program` assembled from `certified` (`checkedProgramInput`), emitted in the context of the function
section `resolved` (`baseContext_eq`). A self tail call `site` of `callee`, the `let` of
`declaration` before `next`, has a located simulation (`LocatedRecursiveWith`) at the root frame
`frame`, the invariant `invariant`, the entry premises `entryPremises` and the result relation
`resultRelation`, followed by any Clight tail, at every root and function continuation, when the
call restarts at `_start` of the placement of `callee` under `executionContinuation` at that
frame, those entry premises and that result relation (`restart`, `SelfTailRestartWith`).
-/
theorem JoinedCallee.selfTailLetWith
    (site : SelfTailSite callee.directContext declaration next)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {frame : Option RootFrame} {invariant : Option (CertiLean.Runtime.State → Prop)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {entryPremises :
      List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (restart :
      SelfTailRestartWith frame primitives projectionIds targetLocals rootAllocation
        (callee.placement.rebaseContinuation executionContinuation) site.argumentArray
        declaration.fvarId entryPremises resultRelation) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      root entryPremises :=
  callee.selfTailLetWithOrdered checkedProgramInput baseContext_eq site.ordered header restart

end

/--
`invariantPremises invariant`: the entry premises that restate the invariant `invariant` of the
source states, none at `none` and at `some invariant` the premise that the source state satisfies
`invariant`.
-/
def invariantPremises (invariant : Option (CertiLean.Runtime.State → Prop)) :
    List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :=
  invariant.toList.map fun invariant _ state _ => invariant state

/--
**Entry premises that restate the invariant are redundant.** A located simulation at the
invariant `invariant` under the entry premises `entryPremises` followed by
`invariantPremises invariant` is one under `entryPremises` alone: every entry of
`LocatedRecursiveWith` at `invariant` already has a source state satisfying it.
-/
theorem LocatedRecursiveWith.of_invariantPremises
    {frame : Option RootFrame} {invariant : Option (CertiLean.Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {entryPremises :
      List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation code clightTail root
        (entryPremises ++ invariantPremises invariant)) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code clightTail root
      entryPremises := by
  apply LocatedRecursiveWith.introWith
  intro loweringState targetTemps allocation targetMemory sourceState premises located held typed
    holds extension preserved execution
  have heldAll :
      ∀ premise ∈ entryPremises ++ invariantPremises invariant,
        premise allocation sourceState targetMemory := by
    intro premise member
    rcases List.mem_append.mp member with member | member
    · exact held premise member
    · rcases invariant with _ | invariant
      · simp [invariantPremises] at member
      · have premise_eq : premise = fun _ state _ => invariant state := by
          simpa [invariantPremises] using member
        rw [premise_eq]
        exact holds
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
    rcases invariant with _ | invariant
  · exact withEntryPremises_iff.mp (recursive located) heldAll typed extension execution
  · exact withEntryPremises_iff.mp (recursive located) heldAll typed holds extension execution
  · exact
      withEntryPremises_iff.mp
        (recursive premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 located) heldAll typed
        extension preserved execution
  · exact
      withEntryPremises_iff.mp
        (recursive premises.1 premises.2.1 premises.2.2.1 premises.2.2.2 located) heldAll typed
        holds extension preserved execution

/--
Further entry premises after `entryPremises` weaken a restart (`SelfTailRestartWith`): a restart
under the entry premises `entryPremises` is one under `entryPremises ++ more`.
-/
theorem SelfTailRestartWith.append_entryPremises {program : CheckedProgram}
    {runtime : Runtime.Interface} {frame : Option RootFrame}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {rootCode : Code .impure}
    {placement :
      EmittedFunctionStartPlacement directContext rootCode LP64ClightContext.context lowered
        executionContinuation}
    {argumentArray : Array (Arg .impure)} {resultId : FVarId}
    {entryPremises :
      List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {resultRelation :
      ExecResult (CertiLean.Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (more : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop))
    (restart :
      SelfTailRestartWith frame primitives projectionIds targetLocals rootAllocation placement
        argumentArray resultId entryPremises resultRelation) :
    SelfTailRestartWith frame primitives projectionIds targetLocals rootAllocation placement
      argumentArray resultId (entryPremises ++ more) resultRelation := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩ <;>
  · dsimp only [SelfTailRestartWith, RootFrame.withPremises] at restart ⊢
    intros
    exact withEntryPremises_append more (by apply restart <;> assumption)

/--
**The framed step of a self tail call of a generated function**: `selfTailLetWith` at the root
frame `⟨reserved, rootMemory, returnType⟩`, no invariant and no entry premise. A self tail call
`site` of `callee` has a framed located simulation (`FramedLocatedRecursive`) at that frame, at
every function and execution continuation, when every self tail call restarts at `_start` at that
frame at every continuation (`restarts`).
-/
theorem JoinedCallee.selfTailFramed
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    (callee : JoinedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {declaration : LetDecl .impure} {next : Code .impure}
    (site : SelfTailSite callee.directContext declaration next)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
    (restarts :
      ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
        argumentArray resultId,
        SelfTailRestart (some ⟨reserved, rootMemory, returnType⟩) primitives projectionIds
          targetLocals rootAllocation (callee.placement.rebaseContinuation continuation)
          argumentArray resultId) :
    FramedLocatedRecursive program runtime primitives projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult (.let declaration next) :=
  JoinedCallee.selfTailLetWith callee checkedProgramInput baseContext_eq site header
    (restarts _ _ _)

end CertiLean.CompCert.V318.Concrete.Runtime

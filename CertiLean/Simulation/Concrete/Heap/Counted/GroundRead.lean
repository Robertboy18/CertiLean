/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.GroundRead
public import CertiLean.Simulation.Concrete.Heap.Run

/-!
# Ground reads on the counted route

`CountedLocatedRecursiveWith` (`Heap/Counted.lean`) is `LocatedRecursiveWith` at a root frame
with the two entry premises `CountsReady headroom` and `fact`; the ground-read step
`LocatedRecursiveWith.groundReadLetStep_entryPremise` (`Body/GroundRead.lean`) works at one entry
premise. This module joins them:

* `CountedLocatedRecursiveWith.iff_entryPremise`: the two entry premises are the one premise of
  their conjunction;
* `LocatedEntryRelation.countedGroundReadLetRecursive`: a ground read `let x := g` of an entry of
  a table of statics placed at the root of the counted frame extends a counted simulation of its
  continuation to the `let`, keeping the counts (the store writes only the block of `x`, and the
  source heap is unchanged) and moving `fact` to the next fact by the write of the read value.

Both hold for every program, function, table of statics and continuation.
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
open CertiLean.EmitC.Simulation

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/-- `CountedLocatedRecursiveWith` at `headroom` and `fact` is `LocatedRecursiveWith` at its root
frame and the one entry premise `CountsReady headroom ∧ fact`, at every Clight tail. -/
theorem CountedLocatedRecursiveWith.iff_entryPremise {headroom : Nat}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement} :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom fact code root clightTail ↔
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
        projectionIds directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation sourceJoins sourceResult resultRelation code clightTail root
        [fun allocation sourceState memory =>
          CountsReady headroom allocation sourceState memory ∧ fact sourceState] := by
  constructor
  · intro recursive valid avoids below unreserved loweringState targetTemps allocation
      targetMemory sourceState located premise
    exact recursive valid avoids below unreserved located premise.1 premise.2
  · intro recursive valid avoids below unreserved loweringState targetTemps allocation
      targetMemory sourceState located counts holds
    exact recursive valid avoids below unreserved located ⟨counts, holds⟩

namespace LocatedEntryRelation

/--
**A ground read on the counted route.** A ground read `let x := g` (`fap g #[]`, object type,
`g` not the current function, an ordinary declaration without parameters whose reference mode is
not `closedTerm`, at an object signature whose C name resolves to `identifier`, no parameter or
variable of the lowered function) of the entry `(g, identifier)` of a table `statics` placed at
the root of the counted frame (`StaticValues.PlacedAt` on the reserved blocks, the root
allocation and the root memory), when every call of `g` in `primitives` leaves the state
unchanged and returns its value in `statics` (`reads`), extends a counted simulation
`CountedLocatedRecursiveWith` of its continuation at `nextFact` to the `let` at `fact`, when
writing that value to `x` takes `fact` to `nextFact` (`transport`). The counts carry over: the
store of the read word writes only the block of `x` and the source heap is unchanged
(`CountsReady.assignLocation`).
-/
theorem countedGroundReadLetRecursive
    {statics : StaticValues}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {name : Name}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    {headroom : Nat}
    {fact nextFact : CertiLean.Runtime.State → Prop}
    (valueShape : declaration.value = .fap name #[])
    (objectType : Direct.isObjectType declaration.type = true)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode ≠ .closedTerm)
    (parameters : info.signature.params = #[])
    (signatureObject : Direct.isObjectType info.signature.type = true)
    (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
    (notLocal :
      identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (member : (name, identifier) ∈ statics.pointers)
    (placed : statics.PlacedAt directContext program.input reserved rootAllocation rootMemory)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = statics.value name)
    (transport :
      ∀ {state : CertiLean.Runtime.State}, fact state →
        nextFact (state.write declaration.fvarId (statics.value name)))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root
      clightTail :=
  CountedLocatedRecursiveWith.iff_entryPremise.mpr
    (LocatedRecursiveWith.groundReadLetStep_entryPremise
      (frame := some ⟨reserved, rootMemory, default⟩) (invariant := none) (nextInvariant := none)
      valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal member placed reads
      (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ execution relation premise =>
        ⟨premise.1.assignLocation (CertiLean.Runtime.State.write_heap _ _ _) relation.runtime
            execution.destinationLookup execution.assignment,
          transport premise.2⟩)
      (CountedLocatedRecursiveWith.iff_entryPremise.mp nextRecursive))

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

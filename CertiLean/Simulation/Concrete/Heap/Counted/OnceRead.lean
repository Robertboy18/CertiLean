/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Once.ReadLet
public import CertiLean.Simulation.Concrete.Heap.Counted.GroundRead

/-!
# Once reads on the counted route

The once read `let x := c` of an extracted closed term `c` whose reference mode is `closedTerm`
(`lean_obj_once(&c, &c_once, _init_c)` and its typed variants) at a warm cell is the step
`LocatedRecursiveWith.onceReadLet_entryPremise` (`Body/Once/ReadLet.lean`), at an entry premise and
the premise of its continuation. This module states it on the counted route:

* `LocatedEntryRelation.countedOnceReadLetRecursive`: a once read at a cell that the root memory
  holds filled (`RootFrame.OnceFilled`) extends a counted simulation of its continuation to the
  `let`, keeping the counts (the warm path only loads and preserves every existing block,
  `CountsReady.preserveTarget`; the store writes only the block of `x`,
  `CountsReady.assignLocation`), at a fact that the write of the read value keeps;
* `LocatedEntryRelation.countedScalarGroundReadLetRecursive`: a scalar ground read
  (`LocatedRecursiveWith.scalarGroundReadLetStep_entryPremise`) of an entry of a table of statics
  placed at the root of the counted frame extends a counted simulation of its continuation to the
  `let`, keeping the counts (`CountsReady.assignLocation`), at a fact that the write of the read
  value keeps.

They hold for every program, function, closed term, table of statics and continuation.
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

namespace LocatedEntryRelation

/--
**A once read on the counted route.** A once read `let x := c` (`fap c #[]`, `c` not the current
function, an ordinary declaration without parameters whose reference mode is `closedTerm`, read by
the once read `onceName` of the IR type of `x`, with the slot, cell and initializer identifiers
`slot`, `cell` and `init` of `c`, none a parameter or variable of the lowered function) at a cell
that every memory preserving the root frame holds filled with `value` (`filled`), when every call
of `c` in `primitives` leaves the state unchanged and returns `value` (`reads`), extends a counted
simulation `CountedLocatedRecursiveWith` of its continuation at `nextFact` to the `let` at `fact`,
when writing `value` to `x` takes `fact` to `nextFact` (`keeps`). The counts carry over.
-/
theorem countedOnceReadLetRecursive
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {onceName : String}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    {ids : OnceHeaderClight.Identifiers}
    {slot cell init : Clight.Ident}
    {value : SourceValue}
    {headroom : Nat}
    {fact nextFact : CertiLean.Runtime.State → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (valueShape : declaration.value = .fap name #[])
    (valueTyped : GeneratedValueType value declaration.type)
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (readName : Direct.closedTermReadName declaration.type = some onceName)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .closedTerm)
    (parameters : info.signature.params = #[])
    (onceResolution : LP64ClightContext.context.identifier onceName = some ids.once)
    (cellIdentifiers : ids.cell = LP64ClightContext.onceCellIdentifiers)
    (slotResolution : LP64ClightContext.context.identifier info.cName = some slot)
    (cellResolution : LP64ClightContext.context.identifier (info.cName ++ "_once") = some cell)
    (initResolution : LP64ClightContext.context.identifier info.initName = some init)
    (notLocal :
      ∀ identifier ∈ [ids.once, slot, cell, init],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (onceMember :
      (ids.once, .function (.internal (OnceHeaderClight.clight1TypedFunction ids valueType))) ∈
        program.input.definitions)
    (separated : [ids.slotParameter, ids.cellParameter, ids.initParameter].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (filled :
      RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input rootAllocation
        value slot cell init)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = value)
    (keeps :
      ∀ {state : CertiLean.Runtime.State}, fact state →
        nextFact (state.write declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root
      clightTail :=
  CountedLocatedRecursiveWith.iff_entryPremise.mpr
    (LocatedRecursiveWith.onceReadLet_entryPremise (frame := some ⟨reserved, rootMemory, default⟩)
      (invariant := none) valueShape valueTyped surfaceEmission slotLowering readName notCurrent
      infoRequired callMode referenceMode parameters onceResolution cellIdentifiers
      slotResolution cellResolution initResolution notLocal namesNodup onceMember separated
      stateOffset filled reads trivial
      (fun _ _ _ _ _ relation extension preservation premise =>
        ⟨premise.1.preserveTarget relation.runtime extension preservation, premise.2⟩)
      (fun _ _ _ _ _ outcome premise =>
        ⟨premise.1.assignLocation (CertiLean.Runtime.State.write_heap _ _ _)
            outcome.finalRelation.runtime outcome.destinationLookup outcome.assignment,
          keeps premise.2⟩)
      (CountedLocatedRecursiveWith.iff_entryPremise.mp nextRecursive))

/--
**A scalar ground read on the counted route.** A scalar ground read `let x := g` (`fap g #[]`, at
an IR type that emits as `surface` and lowers to `valueType`, under the premises on `g` of
`LocatedRecursiveWith.scalarGroundReadLetStep_entryPremise`) of the entry `(g, identifier)` of a
table `statics` placed at the root of the counted frame (`StaticValues.PlacedAt`), when every call of
`g` in `primitives` leaves the state unchanged and returns its value in `statics` (`reads`),
extends a counted simulation `CountedLocatedRecursiveWith` of its continuation at `nextFact` to
the `let` at `fact`, when writing that value to `x` turns `fact` into `nextFact` (`keeps`). The store of the read
scalar writes only the block of `x` and the source heap is unchanged
(`CountsReady.assignLocation`).
-/
theorem countedScalarGroundReadLetRecursive
    {statics : StaticValues}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {name : Name}
    {info : Direct.FunctionInfo}
    {identifier : Clight.Ident}
    {surface : Surface.CType}
    {valueType : Clight.CType}
    {headroom : Nat}
    {fact nextFact : CertiLean.Runtime.State → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (valueShape : declaration.value = .fap name #[])
    (surfaceEmission : Direct.ofImpureType declaration.type = .ok surface)
    (slotLowering : ToClight.ofType LP64ClightContext.context surface = .ok valueType)
    (notCurrent : (directContext.currentFunction == name) = false)
    (infoRequired : Direct.requireFunction directContext name = .ok info)
    (callMode : info.callMode = .ordinary)
    (referenceMode : info.referenceMode = .ordinary)
    (parameters : info.signature.params = #[])
    (signature : info.signature.type = declaration.type)
    (identifierResolution : LP64ClightContext.context.identifier info.cName = some identifier)
    (notLocal :
      identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (member : (name, identifier) ∈ statics.pointers)
    (placed : statics.PlacedAt directContext program.input reserved rootAllocation rootMemory)
    (reads :
      ∀ {arguments state state' result}, primitives.call name arguments state state' result →
        state' = state ∧ result = statics.value name)
    (keeps :
      ∀ {state : CertiLean.Runtime.State}, fact state →
        nextFact (state.write declaration.fvarId (statics.value name)))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom fact (.let declaration next) root
      clightTail :=
  CountedLocatedRecursiveWith.iff_entryPremise.mpr
    (LocatedRecursiveWith.scalarGroundReadLetStep_entryPremise
      (frame := some ⟨reserved, rootMemory, default⟩) (invariant := none)
      (nextInvariant := none) valueShape
      surfaceEmission slotLowering notCurrent infoRequired callMode referenceMode parameters
      signature identifierResolution notLocal member placed reads
      (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ execution relation premise =>
        ⟨premise.1.assignLocation (CertiLean.Runtime.State.write_heap _ _ _) relation.runtime
            execution.destinationLookup execution.assignment,
          keeps premise.2⟩)
      (CountedLocatedRecursiveWith.iff_entryPremise.mp nextRecursive))

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.ObjTag
import CertiLean.Simulation.Concrete.Heap.Counted

/-!
# Object `cases` in the counted simulations

`LocatedEntryRelation.countedObjectTagRecursive` gives the counted simulation (under the entry
premises `CountsReady headroom`, `fact` and further premises `extra`: `CountedLocatedRecursiveWith`
at `extra := []`, the closure simulations `ClosureCountedRecursive` at the closure heap relation)
of an object `cases`, emitted as an `if` or a `switch` on `lean_obj_tag`, from those of its arms at
the same premises, when the callee `lean_obj_tag` returns the source case tag of the discriminant
at every entry (`tagCallee`, `ObjectTagCalleeRuns`). It is the framed step
`framedObjectTagIfRecursive` or `framedObjectTagSwitchJoinsRecursive` at empty join points
(`Body/ObjTag.lean`) on the
invariant `fact`, whose setup call of `lean_obj_tag` keeps the entry premises: it preserves every
existing block (`CountsReady.preserveTarget`) and the source state, and `extra` survives it
(`keeps`, `KeepsPreserveTarget`).

`LocatedEntryRelation.countedObjectTagJoinsRecursive` is the `if` or the `switch` followed by any
Clight statements, whose arms may declare join points: each arm has the counted simulation followed
by the join points its lowering declares (`EmittedCodeLowering.clightJoins`). It is
`framedObjectTagIfJoinsRecursive` or `framedObjectTagSwitchJoinsRecursive` on the invariant `fact`,
which the entry premise gives (`LocatedRecursiveWith.invariant_iff_premise`).

Every program, runtime `IsScalarRuntimeLayer.extend base` with the `lean_obj_tag` slice, headroom,
fact, result relation and lexical root of the located entries. `ObjectTagCalleeRuns.of_shape`
proves `tagCallee` when every source state of `fact` holds a constructor value
(`ObjectTagDiscriminant`) in the discriminant, which `HeapInvariant.discriminantShape`
(`Heap/Shape.lean`) gives for `fact := HeapInvariant shapes` with a constructor shape for the
discriminant, and `ObjectTagCalleeRuns.of_headers` proves it for a heap object of any kind when
the header tag relation holds at every entry (for instance as one of the premises `extra`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain

namespace LocatedEntryRelation

/-- The entry premises of the counted simulations, `CountsReady headroom`, `fact` and the
premises `extra` that survive it (`keeps`, by default for none), survive the setup call of
`lean_obj_tag` (`KeepsPreserveTarget`). -/
theorem countedPremises_keep (headroom : Nat) (fact : Runtime.State → Prop)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (keeps : ∀ premise ∈ extra, KeepsPreserveTarget premise := by intro _ member; cases member) :
    ∀ premise ∈ CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extra,
      KeepsPreserveTarget premise := by
  intro premise member
  rcases List.mem_cons.mp member with rfl | member
  · exact fun relation extension preservation counts =>
      counts.preserveTarget relation extension preservation
  rcases List.mem_cons.mp member with rfl | member
  · exact fun _ _ _ held => held
  exact keeps premise member

/--
**Counted object `cases`.** At runtime `IsScalarRuntimeLayer.extend base` with the Clight1
`lean_obj_tag` slice, a `cases` on the local `discriminant` of object type, which the emitter
lowers to `if (lean_obj_tag(x) == cidx) ... else ...` or to `switch (lean_obj_tag(x)) { ... }`,
has the counted simulation at `headroom`, `fact` and the further entry premises `extra` when every
arm emits no join point and has it at every execution continuation with the call continuation of
`executionContinuation`, the callee `lean_obj_tag` returns the source case tag of `discriminant`
at every entry (`tagCallee`, `ObjectTagCalleeRuns`) and `extra` survives the call of
`lean_obj_tag` (`keeps`, by default for `extra := []`, where the simulations are
`CountedLocatedRecursiveWith`).
-/
theorem countedObjectTagRecursive
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {discriminantType : Expr}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {root : Option LexicalRoot}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" = some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        LeanObjectTagClight.objectType (IsScalarRuntimeLayer.tagIds ids))
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (tagCallee :
      ObjectTagCalleeRuns program base ids projectionIds fact
        (CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extra) discriminant)
    (armsJoins :
      ∀ alt ∈ alternatives, Direct.emitJoinPoints directContext alt.getCode = .ok [])
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ∀ armContinuation :
            ClightSemantics.Continuation
              (clightModel program (IsScalarRuntimeLayer.extend base)),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
            (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
            functionContinuation armContinuation targetLocals rootAllocation sourceJoins
            sourceResult resultRelation alt.getCode
            (root := root) (entryPremises :=
              CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extra))
    (keeps : ∀ premise ∈ extra, KeepsPreserveTarget premise := by intro _ member; cases member) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
      (root := root) (entryPremises :=
        CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extra) := by
  -- A counted simulation is a framed one on the invariant `fact`, under the same entry premises.
  have framed :
      ∀ {armContinuation :
          ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
        {code : Code .impure},
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
            (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
            functionContinuation armContinuation targetLocals rootAllocation sourceJoins
            sourceResult resultRelation code
            (root := root) (entryPremises :=
              CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extra) →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) (some fact) program
            (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
            functionContinuation armContinuation targetLocals rootAllocation sourceJoins
            sourceResult resultRelation code
            (root := root) (entryPremises :=
              CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extra) := by
    intro _ _ arm reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held sourceTyped _ =>
      withEntryPremises_iff.mp (arm reservedValid rootAvoids rootBelow localsUnreserved located)
        held sourceTyped
  have whole :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) (some fact) program
        (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
        (root := root) (entryPremises :=
          CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extra) := by
    cases route : caseAlternativesUseSwitch alternatives with
    | false =>
        exact framedObjectTagIfRecursive slice identifier leanObjectType compatibility
          objectTagAbsent discriminantLookup objectType tagCallee route armsJoins
          (fun alt member => framed (armsRecursive alt member _ rfl))
          (countedPremises_keep headroom fact keeps)
    | true =>
        exact framedObjectTagSwitchJoinsRecursive slice identifier leanObjectType objectTagAbsent
          discriminantLookup objectType tagCallee route
          (by
            intro alt member _ _ _ _ lowering armContinuation armCall
            rw [lowering.clightJoins_eq_nil (armsJoins alt member)]
            exact
              (framed (armsRecursive alt member armContinuation armCall)).mono_invariant
                fun _ held => held.1)
          (countedPremises_keep headroom fact keeps)
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
  exact withEntryPremises_iff.mpr fun held sourceTyped =>
    withEntryPremises_iff.mp
      (whole reservedValid rootAvoids rootBelow localsUnreserved located counts holds) held
      sourceTyped holds

end LocatedEntryRelation

/-- A located simulation on the invariant `invariant` under entry premises that include
`invariant` (`member`) is one on every source state, and conversely: the entry premise gives the
invariant at the entry. Every frame, code, Clight tail and lexical root. -/
theorem LocatedRecursiveWith.invariant_iff_premise
    {frame : Option RootFrame} {invariant : Runtime.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (member : (fun _ sourceState _ => invariant sourceState) ∈ premises) :
    LocatedRecursiveWith frame (some invariant) program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation code clightTail root premises ↔
      LocatedRecursiveWith frame none program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation code clightTail root premises := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · constructor
    · intro recursive _ _ _ _ _ located
      exact withEntryPremises_iff.mpr fun held typed =>
        withEntryPremises_iff.mp (recursive located) held typed (held _ member)
    · intro recursive _ _ _ _ _ located
      exact withEntryPremises_iff.mpr fun held typed _ =>
        withEntryPremises_iff.mp (recursive located) held typed
  · constructor
    · intro recursive valid avoids below unreserved _ _ _ _ _ located
      exact withEntryPremises_iff.mpr fun held typed =>
        withEntryPremises_iff.mp (recursive valid avoids below unreserved located) held typed
          (held _ member)
    · intro recursive valid avoids below unreserved _ _ _ _ _ located
      exact withEntryPremises_iff.mpr fun held typed _ =>
        withEntryPremises_iff.mp (recursive valid avoids below unreserved located) held typed

namespace LocatedEntryRelation

/--
**Counted object `cases`, with arms that declare join points.** At runtime
`IsScalarRuntimeLayer.extend base` with the Clight1 `lean_obj_tag` slice, a `cases` on the local
`discriminant` of object type, which the emitter lowers to
`if (lean_obj_tag(x) == cidx) ... else ...` (`caseAlternativesUseSwitch alternatives = false`) or
to `switch (lean_obj_tag(x)) { ... }` (`caseAlternativesUseSwitch alternatives = true`), followed by
the Clight statements `clightTail` at the lexical root `root`, has the counted simulation at
`headroom`, `fact` and the further entry premises `extra` when every arm has it followed by the
join points its lowering declares (`EmittedCodeLowering.clightJoins`) at every execution
continuation with the call continuation of `executionContinuation` that is the continuation of the
`if`, `afterSourceSeq clightTail executionContinuation`, when the `cases` is an `if`, the callee
`lean_obj_tag` returns the source case tag of `discriminant` at every entry (`tagCallee`,
`ObjectTagCalleeRuns`) and `extra` survives the call of `lean_obj_tag` (`keeps`). Each arm needs it
only at the fact `fact` of the states in which it is the selected arm (`AltSelected`). It is
`framedObjectTagIfJoinsRecursive` or `framedObjectTagSwitchJoinsRecursive` on the invariant `fact`,
an entry premise (`LocatedRecursiveWith.invariant_iff_premise`).
-/
theorem countedObjectTagJoinsRecursive
    {program : CheckedProgram}
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : InlineHeaderClight.Identifiers}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment
        (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {discriminantType : Expr}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids)
    (identifier :
      LP64ClightContext.context.identifier "lean_obj_tag" = some ids.objectTag)
    (leanObjectType :
      LP64ClightContext.context.leanObjectType =
        LeanObjectTagClight.objectType (IsScalarRuntimeLayer.tagIds ids))
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectTagAbsent : targetLocals ids.objectTag = none)
    (discriminantLookup :
      directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (tagCallee :
      ObjectTagCalleeRuns program base ids projectionIds fact
        (CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extra) discriminant)
    (armsRecursive :
      ∀ alt ∈ alternatives,
        ∀ {surfaceBody : Surface.Statement} {initialState finalState : ToClight.State}
          {clightBody : Clight.Statement}
          (lowering :
            EmittedCodeLowering directContext LP64ClightContext.context alt.getCode
              surfaceBody initialState finalState clightBody)
          (armContinuation :
            ClightSemantics.Continuation
              (clightModel program (IsScalarRuntimeLayer.extend base))),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          (caseAlternativesUseSwitch alternatives = false →
            armContinuation =
              ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation) →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
            (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
            functionContinuation armContinuation targetLocals rootAllocation sourceJoins
            sourceResult resultRelation alt.getCode lowering.clightJoins root
            (CountsReady headroom ::
              (fun _ sourceState _ =>
                fact sourceState ∧ AltSelected primitives discriminant alt sourceState) :: extra))
    (keeps : ∀ premise ∈ extra, KeepsPreserveTarget premise := by intro _ member; cases member) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program
      (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
      clightTail root
      (CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extra) := by
  have member :
      (fun _ sourceState _ => fact sourceState) ∈
        CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extra :=
    List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl)))
  have arms :
      ∀ alt ∈ alternatives,
        ∀ {surfaceBody : Surface.Statement} {initialState finalState : ToClight.State}
          {clightBody : Clight.Statement}
          (lowering :
            EmittedCodeLowering directContext LP64ClightContext.context alt.getCode
              surfaceBody initialState finalState clightBody)
          (armContinuation :
            ClightSemantics.Continuation
              (clightModel program (IsScalarRuntimeLayer.extend base))),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          (caseAlternativesUseSwitch alternatives = false →
            armContinuation =
              ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation) →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩)
            (some fun state => fact state ∧ AltSelected primitives discriminant alt state)
            program (IsScalarRuntimeLayer.extend base) primitives projectionIds directContext
            lowered functionContinuation armContinuation targetLocals rootAllocation sourceJoins
            sourceResult resultRelation alt.getCode lowering.clightJoins root
            (CountsReady headroom :: (fun _ sourceState _ => fact sourceState) :: extra) := by
    intro alt alternative _ _ _ _ lowering armContinuation same isIf valid avoids below unreserved
      _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held typed selected =>
      withEntryPremises_iff.mp
        (armsRecursive alt alternative lowering armContinuation same isIf valid avoids below
          unreserved located)
        (by
          intro premise listed
          rcases List.mem_cons.mp listed with rfl | listed
          · exact held _ (List.mem_cons_self ..)
          rcases List.mem_cons.mp listed with rfl | listed
          · exact selected
          · exact held _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ listed)))
        typed
  refine (LocatedRecursiveWith.invariant_iff_premise member).mp ?_
  cases route : caseAlternativesUseSwitch alternatives with
  | false =>
      exact framedObjectTagIfJoinsRecursive slice identifier leanObjectType compatibility
        objectTagAbsent discriminantLookup objectType tagCallee route
        (by
          intro alt alternative _ _ _ _ lowering
          exact arms alt alternative lowering _
            (ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
              executionContinuation)
            fun _ => rfl)
        (countedPremises_keep headroom fact keeps)
  | true =>
      exact framedObjectTagSwitchJoinsRecursive slice identifier leanObjectType objectTagAbsent
        discriminantLookup objectType tagCallee route
        (by
          intro alt alternative _ _ _ _ lowering armContinuation same
          exact arms alt alternative lowering armContinuation same fun isIf =>
            nomatch route.symm.trans isIf)
        (countedPremises_keep headroom fact keeps)

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

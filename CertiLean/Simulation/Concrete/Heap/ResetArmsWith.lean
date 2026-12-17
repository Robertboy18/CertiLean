/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.DeleteReset
import CertiLean.Simulation.Concrete.Heap.DecrementCall
import CertiLean.Runtime.Contract.OwnedBigRun
import CertiLean.Simulation.Concrete.Data.ScalarProjLet

/-!
# The arms of the reset switch under a further entry premise

`countedReleasedPairRecursive` and `countedReleasedFieldsRecursive` (`Heap/DeleteReset.lean`)
simulate the fast arm `(let u := oproj[i] x; dec u)*; jmp j x c` of the reset switch under the
entry premises `CountsReady headroom` and a fact of the source state. Here the same arm keeps one
further entry premise `extra` of the world, the source state and the target memory, when `extra`
survives a `let` run as a call with the assignment of its result (`KeepsLetAssign`), a count write
(`KeepsDecrement`), a release (`KeepsRelease`) and target-only activity that keeps every existing
block (`KeepsPreserveTarget`). `ScalarHeapReady` has these laws
(`ScalarHeapReady.keepsLetAssign`, `.keepsDecrement`, `.keepsRelease`, `.keepsPreserveTarget`),
so a reset block keeps the scalar areas of the heap across its fast arm.

* `LocatedEntryRelation.countedReleasedPairRecursiveWith`: one released field, the projection
  (`LocatedEntryRelation.countedProjectionLetRecursiveWith`) and then the `dec`
  (`countedDecCallRecursiveWith`);
* `LocatedEntryRelation.countedReleasedFieldsRecursiveWith`: the whole arm, by induction along it
  (`releasedFields_induction`);
* `LocatedEntryRelation.countedMaskedFieldsRecursiveWith`: the slow arm `(inc z)*; dec x; jmp j ◾ c`
  (`maskedFields_induction`), whose increments keep `extra` by `KeepsIncrementZero`
  (`ScalarHeapReady.keepsIncrementZero`).

It holds for every program, frame, arm, fact and premise `extra`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open Lean.Compiler.LCNF

namespace LocatedEntryRelation

open Lean
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

open CertiLean.CompCert.V318.Concrete.Laws in
/--
`countedReleasedPairRecursive` with one further entry premise `extra`, at every Clight tail: one
field that the fast arm of the reset switch releases, `let u := oproj[i] x; dec u`, extends a
simulation of `next` under `CountsReady headroom`, `nextFact` and `extra` to one of the field under
`CountsReady headroom`, `fact` and `extra`, when `extra` is kept by the projection's call and the
assignment of its result (`extraLetAssign`), the count write and the release of the `dec`
(`extraDecrement`, `extraRelease`) and target-only activity (`extraPreserve`). The other premises
are those of `countedReleasedPairRecursive`.
-/
theorem countedReleasedPairRecursiveWith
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
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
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
    {declaration : LetDecl .impure} {index : Nat} {x : FVarId} {next : Code .impure}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat} {fact nextFact : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {cells : List CertiLean.Runtime.Address}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (valueShape : declaration.value = .oproj index x)
    (objectType : Direct.isObjectType declaration.type = true)
    (projected :
      ∀ {source : Runtime.State} {object result : Runtime.Value}, fact source →
        source.read x = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        DecrementReady declaration.fvarId (source.write declaration.fvarId result) (cells := cells))
    (kept :
      ∀ {source later : Runtime.State} {object result : Runtime.Value}, fact source →
        source.read x = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        CertiLean.Runtime.ReferenceDecrement result 1 true false none
          (source.write declaration.fvarId result) later →
        nextFact later)
    (extraLetAssign : KeepsLetAssign extra)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation
      (.let declaration (.dec declaration.fvarId 1 true false none next)) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) :=
  LocatedEntryRelation.countedProjectionLetRecursiveWith certificate composites_eq functionNames
    compatibility valueShape objectType
    (nextFact := fun state => ∃ (source : Runtime.State) (object result : Runtime.Value),
      fact source ∧ source.read x = some object ∧
        CertiLean.Runtime.ObjectProjection index object source source result ∧
        state = source.write declaration.fvarId result)
    (fun holds read projection => ⟨_, _, _, holds, read, projection, rfl⟩)
    (fun _ outcome preservation held =>
      extraLetAssign outcome.initialRelation.runtime outcome.finalRelation.runtime rfl
        outcome.allocationExtension preservation outcome.destinationLookup outcome.assignment
        held)
    (countedDecCallRecursiveWith (certified := certified) (closures := false) includes
      decrementRefinement checkedProgramInput header functionNames
      (fun ⟨_, _, _, holds, read, projection, same⟩ => same ▸ projected holds read projection)
      (fun ⟨_, _, _, holds, read, projection, same⟩ found decrement => by
        subst same
        rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl] at found
        cases found
        exact kept holds read projection decrement)
      extraDecrement extraRelease extraPreserve (fun freed => nomatch freed) nextRecursive)

open CertiLean.CompCert.V318.Concrete.Laws in
/--
`countedReleasedFieldsRecursive` with one further entry premise `extra`, at every Clight tail:
every fast arm `(let u := oproj[i] x; dec u)*; jmp j x c` that `releasedFields j x c` parses has a
simulation under `CountsReady headroom`, the fact `fact code` of its code `code` and `extra`, when
every jump `jmp j x c` has one (`jump`) and `extra` has the laws of
`countedReleasedPairRecursiveWith`: induction along the arm (`releasedFields_induction`), each
field by `countedReleasedPairRecursiveWith`. The other premises are those of
`countedReleasedFieldsRecursive`.
-/
theorem countedReleasedFieldsRecursiveWith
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
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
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
    {j x c : FVarId} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat} {fact : Code .impure → Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    {cells : List CertiLean.Runtime.Address}
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (objectType :
      ∀ {declaration : LetDecl .impure} {index : Nat} {next : Code .impure}
        {source : Runtime.State}, declaration.value = .oproj index x →
        fact (.let declaration (.dec declaration.fvarId 1 true false none next)) source →
        Direct.isObjectType declaration.type = true)
    (projected :
      ∀ {declaration : LetDecl .impure} {index : Nat} {next : Code .impure}
        {source : Runtime.State} {object result : Runtime.Value},
        declaration.value = .oproj index x →
        fact (.let declaration (.dec declaration.fvarId 1 true false none next)) source →
        source.read x = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        DecrementReady declaration.fvarId (source.write declaration.fvarId result) (cells := cells))
    (kept :
      ∀ {declaration : LetDecl .impure} {index : Nat} {next : Code .impure}
        {source later : Runtime.State} {object result : Runtime.Value},
        declaration.value = .oproj index x →
        fact (.let declaration (.dec declaration.fvarId 1 true false none next)) source →
        source.read x = some object →
        CertiLean.Runtime.ObjectProjection index object source source result →
        CertiLean.Runtime.ReferenceDecrement result 1 true false none
          (source.write declaration.fvarId result) later →
        fact next later)
    (extraLetAssign : KeepsLetAssign extra)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.fvar x, .fvar c] →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
          lowered functionContinuation executionContinuation targetLocals rootAllocation
          sourceJoins sourceResult resultRelation (.jmp j args) clightTail root
          (entryPremises :=
            [CountsReady headroom, fun _ sourceState _ => fact (.jmp j args) sourceState,
              extra]))
    {fuel : Nat} {code : Code .impure} {released : List (FVarId × Nat)}
    (parsed : Source.Ownership.releasedFields j x c fuel code = some released) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact code sourceState, extra]) :=
  Source.Ownership.releasedFields_induction
    (motive := fun code =>
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation code clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => fact code sourceState, extra]))
    (fun valueShape nextRecursive => by
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact countedReleasedPairRecursiveWith certificate composites_eq includes
        decrementRefinement checkedProgramInput header functionNames compatibility valueShape
        (objectType valueShape holds) (projected valueShape) (kept valueShape) extraLetAssign
        extraDecrement extraRelease extraPreserve nextRecursive valid avoids below unreserved
        located counts holds)
    jump parsed

open CertiLean.CompCert.V318.Concrete.Laws in
/--
`countedMaskedFieldsRecursive` with one further entry premise `extra`, at every Clight tail: every
slow arm `(inc z)*; dec x; jmp j ◾ c` that `maskedFields j x c` parses, with the list `masked` of
the variables that it increments, has a simulation under `CountsReady (headroom + masked.length)`,
the fact `fact code` of its code `code` and `extra`, when every jump `jmp j ◾ c` has one under
`CountsReady headroom`, its fact and `extra` (`jump`), and `extra` is kept by an increment with its
count write (`extraIncrement`) and by the count write, the release and the target-only activity
of the `dec` (`extraDecrement`, `extraRelease`, `extraPreserve`): induction along the arm
(`maskedFields_induction`), each `inc z` by `countedIncRecursiveWith` at the count `1` and the
`dec x` by `countedDecCallRecursiveWith`. The other premises are those of
`countedMaskedFieldsRecursive`.
-/
theorem countedMaskedFieldsRecursiveWith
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
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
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
    {j x c : FVarId} {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {headroom : Nat} {fact : Code .impure → Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (increment :
      ∀ {z : FVarId} {next : Code .impure} {source later : Runtime.State}
        {value : Runtime.Value},
        fact (.inc z 1 true false next) source → source.read z = some value →
          CertiLean.Runtime.Increment value 1 true false source later →
            CountsFit 1 source → fact next later)
    (ready :
      ∀ {args : Array (Arg .impure)} {source : Runtime.State},
        args.toList = [.erased, .fvar c] →
        fact (.dec x 1 true false none (.jmp j args)) source → DecrementReady x source)
    (released :
      ∀ {args : Array (Arg .impure)} {source later : Runtime.State} {value : Runtime.Value},
        args.toList = [.erased, .fvar c] →
        fact (.dec x 1 true false none (.jmp j args)) source → source.read x = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 true false none source later →
            fact (.jmp j args) later)
    (extraIncrement : KeepsIncrementZero extra)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    (extraPreserve : KeepsPreserveTarget extra)
    (jump :
      ∀ {args : Array (Arg .impure)}, args.toList = [.erased, .fvar c] →
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives projectionIds directContext lowered functionContinuation
          executionContinuation targetLocals rootAllocation sourceJoins sourceResult
          resultRelation (.jmp j args) clightTail root
          (entryPremises :=
            [CountsReady headroom, fun _ sourceState _ => fact (.jmp j args) sourceState,
              extra]))
    {fuel : Nat} {code : Code .impure} {masked : List FVarId}
    (parsed : Source.Ownership.maskedFields j x c fuel code = some masked) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation code clightTail root
      (entryPremises :=
        [CountsReady (headroom + masked.length), fun _ sourceState _ => fact code sourceState,
          extra]) :=
  Source.Ownership.maskedFields_induction
    (motive := fun code masked =>
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult
        resultRelation code clightTail root
        (entryPremises :=
          [CountsReady (headroom + masked.length), fun _ sourceState _ => fact code sourceState,
            extra]))
    (fun nextRecursive => by
      simp only [List.length_cons, ← Nat.add_assoc]
      exact LocatedEntryRelation.countedIncRecursiveWith (certified := certified) includes
        checkedProgramInput incrementHeader directTarget functionNames (count := 1) (by decide)
        increment extraIncrement nextRecursive)
    (fun shape =>
      countedDecCallRecursiveWith (certified := certified) (closures := false) includes
        decrementRefinement
        checkedProgramInput decrementHeader functionNames (ready shape) (released shape)
        extraDecrement extraRelease extraPreserve (fun freed => nomatch freed) (jump shape))
    parsed

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

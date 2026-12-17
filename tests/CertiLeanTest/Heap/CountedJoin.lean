/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Data.IsSharedLet
import CertiLean.Simulation.Concrete.Heap.DecrementCall
import CertiLean.Simulation.Concrete.Heap.ResetBlock
import CertiLean.Simulation.Concrete.Heap.Run
import CertiLean.Simulation.Concrete.Heap.RunReset
import CertiLean.Simulation.Concrete.Heap.RunReuse

/-!
# Instances of the counted `jp` and `jmp` steps

* `joinReturn_countedReturnRecursive`: `CountedLocatedRecursiveWith.joinPoint` on the counted
  `return` step `LocatedEntryRelation.countedReturnRecursive`, under the join environment extended
  by the declaration: `jp j xs := body; return x` has a counted simulation from `headroom` to every
  `finalHeadroom ≤ headroom` at every fact, for every join declaration and every local `x` with the
  representation of the return type.
* `deleteJump_countedJump`: `JumpStructuralEnvironment.countedJumpRecursive` where every
  selected join body is `del token; return x` and the argument of the parameter `token` of every
  selected join point is `◾` or a local `y` with `DeleteLive y` (the two jumps into a `resetjp`):
  the binding of the argument values gives the body fact `DeleteLive token`
  (`DeleteLive.of_bindParams`), which the counted deletion needs
  (`LocatedEntryRelation.countedDeleteRecursive`); the lowering of the body emits no join point
  (`clightJoins_eq_nil`), and the counted simulation of `del token; return x` is anchored at the
  root (`CountedLocatedRecursiveWith.anchor`), so `jmp j ys` has a counted simulation from
  `headroom` to every `finalHeadroom ≤ headroom` at every root and Clight tail, for every
  structural jump environment, complete-program environment, runtime with the reference-count
  layer and runtime header.
* `decDelete_countedDec`: `LocatedEntryRelation.countedDecCallRecursive` with the transport
  `DeleteLive.referenceDecrement`: `dec z; del y; return x` has a counted simulation from
  `headroom` to every `finalHeadroom ≤ headroom` at every state where the `dec` of `z` is ready
  (`DecrementReady z`) and `DeleteLive y` holds, for all locals `z`, `y` and `x`, because every
  concrete decrement keeps `DeleteLive y`.
* `scalarIfDelete_countedScalarIf`: `LocatedEntryRelation.countedScalarIfRecursive` with a fact
  per arm: an optimized `if` on a byte whose arms are each `return x` or `del y; return x` has a
  counted simulation from `headroom` to every `finalHeadroom ≤ headroom` at every state where
  `DeleteLive y` holds whenever the byte of the discriminant selects `del y; return x`, for every
  such list of alternatives. The arm `del y; return x` gets `DeleteLive y` from the selection
  (`armsFact`); the arm `return x` needs no fact.
* `DeleteLive.of_isShared` and `ExclusiveLive.of_isShared` at a state whose local names a
  single-threaded constructor of count `1`.
* `isSharedDelete_countedIsShared`: `let c := isShared y` followed by that `if` on `c`
  (`LocatedEntryRelation.countedIsSharedIfRecursive`, whose `isShared` step has the transport
  `ExclusiveLive.of_isShared`, which gives `DeleteLive` by `ExclusiveLive.deleteLive`):
  when only the byte `0` selects `del y; return x`, the block has a counted simulation at every
  state where `y` names constructors, for every such list of alternatives.
* `releasedPairDelete_countedReleasedPair`: `LocatedEntryRelation.countedReleasedPairRecursive`
  on `let u := oproj[i] x; dec u; del x; return r`: at every state where `DeleteLive x` holds and
  the field `i` of every object that `x` names is a tagged scalar (`FieldTagged`), the block has a
  counted simulation, for every field index and all locals `u`, `x` and `r` with `x` and `u`
  distinct.
* `releasedFieldsDelete_countedReleasedFields`:
  `LocatedEntryRelation.countedReleasedFieldsRecursive` on every fast arm
  `(let u := oproj[i] x; dec u)*; jmp j x c` that `releasedFields` parses, with fields of object
  type and names other than that of `x` (`FieldsTyped`), into join points whose body is
  `del token; return r`: the arm has a counted simulation at every state where `DeleteLive x` holds
  and every field of every object that `x` names is a tagged scalar, at the root of every
  structural jump environment.
* `maskedFieldsDelete_countedMaskedFields`: `LocatedEntryRelation.countedMaskedFieldsRecursive`
  on every slow arm `(inc z)*; dec x; jmp j ◾ c` that `maskedFields` parses, with borrowed `z`
  (`IncrementsIn`), into the same join points: the arm has a counted simulation from one unit of
  headroom more per `inc`, at every state where `x` is one of some owned locals that are
  `OwnedLocalsReady`, at the root of every structural jump environment.
* `slowArmDelete_countedResetSlowArm`: `JumpStructuralEnvironment.countedResetSlowArmRecursive`
  on the same slow arms and join points, at the covered fact `CoveredFact frame (x :: owned)`, with
  no premise on the incremented locals.
* `resetSwitchDelete_countedResetSwitch`: `LocatedEntryRelation.countedResetSwitchRecursive` on
  every switch that `resetSwitchOf?` reads, whose arms are typed as above, into the same join
  points: the switch has a counted simulation at every state where `x` names constructors whose
  fields are tagged scalars and `x` is one of some owned locals, none named `c`, that are
  `OwnedLocalsReady`, at the root of every structural jump environment.
* `resetBlockDelete_countedResetBlock`: the whole block `jp j token flag := del token; return r;
  next` for every such switch `next` (`LocatedEntryRelation.countedResetJoinRecursive`): the arms
  enter at the facts of the two arm instances above, the fast jump binds `token` to `x` and the
  slow one to `◾`, so the body runs at `DeleteLive token`, from `headroom` after the slow arm's
  increments.
* `reuseSwitchReturn_countedReuseSwitch`: `LocatedEntryRelation.countedReuseSwitchRecursive` on
  every reuse switch, the `cases` on a flag that `reuseSwitchOf?` reads, into join points whose
  body is `return x`, when the slots of the scalar stores of the slow arm fit
  (`ScalarSlotFits`): the jumps of both arms run the body at the fact `True`
  (`JumpStructuralEnvironment.countedJumpRecursive`), so the switch has a counted simulation from
  `headroom` at the root of every structural jump environment. An example after it reads a switch
  whose slow arm stores one `USize` field, for which the premises on the switch hold.
* `reuseJoinReturn_countedReuseJoin`: `LocatedEntryRelation.countedReuseJoinRecursive` on the
  block `jp r z := return x` followed by every such switch whose arms jump to `r`: the block has a
  counted simulation from `headroom` at every fact, the body running at the fact `True`.
* `resetReuseReturn_countedResetReuseBlock`: `LocatedEntryRelation.countedResetReuseJoinRecursive`
  on the block `jp j token flag := (jp r z := return x; cases f [...]); next` for every reset switch
  `next` as above and every such reuse switch: the arms of the reset switch are those of
  `resetBlockDelete_countedResetBlock`, and the reuse block runs from `headroom` at the fact `True`
  that the jumps into `j` give.
-/

namespace CertiLeanTest.Heap.CountedJoin

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `jp j xs := body; return x` has the counted simulation of `return x`
(`CountedLocatedRecursiveWith.joinPoint` on `LocatedEntryRelation.countedReturnRecursive`). -/
theorem joinReturn_countedReturnRecursive
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat} {fact : CertiLean.Runtime.State → Prop}
    (declaration : FunDecl .impure) (fvarId : FVarId)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId)
    (le : finalHeadroom ≤ headroom) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom fact
      (.jp declaration (.return fvarId)) :=
  CountedLocatedRecursiveWith.joinPoint
    (LocatedEntryRelation.countedReturnRecursive (sourceJoins := sourceJoins.insert declaration)
      fvarId ready le)

/-- A jump to join points whose body is `del token; return x`, where the argument of the parameter
`token` is `◾` or a local `y` with `DeleteLive y`, has a counted simulation: the instance
`rest = return x` of `JumpStructuralEnvironment.countedDeleteJumpRecursive`, where the binding of
the argument values gives `DeleteLive token` at the entry of the body (`DeleteLive.of_bindParams`),
which the counted deletion needs, and `return x` is `LocatedEntryRelation.countedReturnRecursive`
under the continuation of the body, which has the call continuation of the jump. -/
theorem deleteJump_countedJump
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {functionDeclaration : Decl .impure}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {headroom finalHeadroom : Nat}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {fvarId : FVarId} {arguments : Array (Arg .impure)} {clightTail : List Clight.Statement}
    {x : FVarId} {token : Param .impure} {argument : Arg .impure}
    (body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          declaration.value = .del token.fvarId (.return x))
    (distinct :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          (declaration.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    (member :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          (token, argument) ∈ declaration.params.toList.zip arguments.toList)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType x)
    (le : finalHeadroom ≤ headroom) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      (.jmp fvarId arguments) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ =>
          ∀ {y : FVarId}, argument = .fvar y → CertiLean.Runtime.DeleteLive y sourceState]) :=
  structural.countedDeleteJumpRecursive (bodyFact := CertiLean.Runtime.DeleteLive token.fvarId)
    (restFact := fun _ => True) includes decrementRefinement checkedProgramInput deleteHeader
    functionNames argumentsEnvironment header body
    (fun {_} lookup {_ _ _} holds evaluated binding =>
      CertiLean.Runtime.DeleteLive.of_bindParams (distinct lookup) evaluated binding
        (member lookup) holds)
    (fun holds => holds) (fun _ _ _ => trivial)
    (by simp [Direct.emitJoinPoints, Pure.pure, Except.pure])
    fun callContinuation_eq => by
      rw [← callContinuation_eq]
      exact LocatedEntryRelation.countedReturnRecursive x ready le

/-- `dec z; del y; return x` has a counted simulation at every state where the `dec` of `z` is
ready and `DeleteLive y` holds: the decrement keeps `DeleteLive y`
(`DeleteLive.referenceDecrement`), which the counted deletion needs
(`LocatedEntryRelation.countedDecCallRecursive`, then
`LocatedEntryRelation.countedDeleteRecursive` and
`LocatedEntryRelation.countedReturnRecursive`). -/
theorem decDelete_countedDec
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat} {check : Bool}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (z y x : FVarId)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType x)
    (le : finalHeadroom ≤ headroom) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun source => DecrementReady z source ∧ CertiLean.Runtime.DeleteLive y source)
      (.dec z 1 check false none (.del y (.return x))) :=
  LocatedEntryRelation.countedDecCallRecursive includes decrementRefinement checkedProgramInput
    decrementHeader functionNames
    (fact := fun source => DecrementReady z source ∧ CertiLean.Runtime.DeleteLive y source)
    (nextFact := CertiLean.Runtime.DeleteLive y) (fun holds => holds.1)
    (fun holds _ decrement => CertiLean.Runtime.DeleteLive.referenceDecrement decrement holds.2)
    (LocatedEntryRelation.countedDeleteRecursive includes decrementRefinement checkedProgramInput
      deleteHeader functionNames (fact := CertiLean.Runtime.DeleteLive y)
      (nextFact := fun _ => True) (fun holds => holds) (by intros; trivial)
      (LocatedEntryRelation.countedReturnRecursive x ready le))

/-- An optimized `if` on a byte whose arms are each `return x` or `del y; return x` has a counted
simulation at every state where `DeleteLive y` holds whenever the byte of the discriminant selects
`del y; return x`: each arm has the fact `alt.getCode = .del y (.return x) → DeleteLive y`, which
the selection gives (`LocatedEntryRelation.countedScalarIfRecursive`), and the deletion arm runs
`LocatedEntryRelation.countedDeleteRecursive` then `LocatedEntryRelation.countedReturnRecursive`. -/
theorem scalarIfDelete_countedScalarIf
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat} {typeName : Name} {resultType : Expr}
    {discriminant : FVarId} {alternatives : List (Alt .impure)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (y x : FVarId)
    (arms : ∀ alt ∈ alternatives, alt.getCode = .return x ∨ alt.getCode = .del y (.return x))
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType x)
    (le : finalHeadroom ≤ headroom) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun source =>
        ∀ {byte : UInt8}, source.read discriminant = some (.scalar (.uint8 byte)) →
          selectAlt? byte.toNat alternatives = some (.del y (.return x)) →
            CertiLean.Runtime.DeleteLive y source)
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) := by
  have arm :
      ∀ code : Code .impure, (code = .return x ∨ code = .del y (.return x)) →
        CountedReturnRecursive program runtime primitives projectionIds directContext lowered
          functionContinuation executionContinuation targetLocals rootAllocation reserved
          rootMemory returnType sourceJoins sourceResult headroom finalHeadroom
          (fun source => code = .del y (.return x) → CertiLean.Runtime.DeleteLive y source)
          code := by
    rintro code (rfl | rfl)
    · exact LocatedEntryRelation.countedReturnRecursive x ready le
    · exact
        LocatedEntryRelation.countedDeleteRecursive includes decrementRefinement
          checkedProgramInput deleteHeader functionNames
          (fact := fun source =>
            (.del y (.return x) : Code .impure) = .del y (.return x) →
              CertiLean.Runtime.DeleteLive y source)
          (nextFact := fun _ => True) (fun holds => holds rfl) (by intros; trivial)
          (LocatedEntryRelation.countedReturnRecursive x ready le)
  exact
    LocatedEntryRelation.countedScalarIfRecursive
      (armFact := fun alt source =>
        alt.getCode = .del y (.return x) → CertiLean.Runtime.DeleteLive y source)
      compatibility discriminantType route
      (fun alt member => by
        rcases arms alt member with code | code <;> rw [code] <;>
          simp [Direct.emitJoinPoints, Pure.pure, Except.pure])
      (fun alt member => arm alt.getCode (arms alt member))
      fun _ _ _ _ holds read selection code => holds read (selection.trans (congrArg some code))

/-- `DeleteLive.of_isShared` at a state whose local `x` names a single-threaded constructor of
count `1`, where `isShared x` answers `0`. -/
example :
    CertiLean.Runtime.DeleteLive ⟨`x⟩
      (({ locals := fun _ => some (.heap 0)
          heap :=
            CertiLean.Runtime.Heap.empty.insert 0
              ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
          next := 1 } : CertiLean.Runtime.State).write ⟨`c⟩ (.scalar (.uint8 0))) :=
  CertiLean.Runtime.DeleteLive.of_isShared (x := ⟨`x⟩) (c := ⟨`c⟩) (by decide)
    (fun read lookup => by
      cases read
      cases lookup
      exact ⟨[], [], [], rfl⟩)
    rfl (.heap rfl) rfl rfl

/-- `ExclusiveLive.of_isShared` at the same state: the object of `x` is a constructor of
single-threaded count `1`. -/
example :
    CertiLean.Runtime.ExclusiveLive ⟨`x⟩
      (({ locals := fun _ => some (.heap 0)
          heap :=
            CertiLean.Runtime.Heap.empty.insert 0
              ⟨⟨.singleThreaded 1, 0, 0⟩, .constructor [] [] []⟩
          next := 1 } : CertiLean.Runtime.State).write ⟨`c⟩ (.scalar (.uint8 0))) :=
  CertiLean.Runtime.ExclusiveLive.of_isShared (x := ⟨`x⟩) (c := ⟨`c⟩) (by decide)
    (fun read lookup => by
      cases read
      cases lookup
      exact ⟨[], [], [], rfl⟩)
    rfl (.heap rfl) rfl rfl

/-- `let c := isShared y`, then an optimized `if` on `c` whose arms are each `return x` or
`del y; return x`, where only the byte `0` selects `del y; return x`, has a counted simulation at
every state where `y` names constructors: the observation gives `ExclusiveLive y` wherever `c`
reads `0` (`ExclusiveLive.of_isShared`), and the arm `del y; return x` gets it, so `DeleteLive y`
(`ExclusiveLive.deleteLive`), since only the byte `0` selects it
(`LocatedEntryRelation.countedIsSharedIfRecursive`). -/
theorem isSharedDelete_countedIsShared
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {ids : DataRuntimeHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {declaration : LetDecl .impure}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (y x : FVarId)
    (valueShape : declaration.value = .isShared y)
    (declarationType : declaration.type = ImpureType.uint8)
    (distinct : y.name ≠ declaration.fvarId.name)
    (discriminantType : directContext.localType declaration.fvarId = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (arms : ∀ alt ∈ alternatives, alt.getCode = .return x ∨ alt.getCode = .del y (.return x))
    (selects :
      ∀ {byte : UInt8}, selectAlt? byte.toNat alternatives = some (.del y (.return x)) →
        byte = 0)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType x)
    (le : finalHeadroom ≤ headroom) :
    CountedReturnRecursive program runtime primitives ids.release.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun source =>
        ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
          source.read y = some (.heap address) → source.heap address = some object →
            ∃ objectFields usizeFields scalarBytes,
              object.payload = .constructor objectFields usizeFields scalarBytes)
      (.let declaration (.cases (.mk typeName resultType declaration.fvarId ⟨alternatives⟩))) :=
  LocatedEntryRelation.countedIsSharedIfRecursive
    (fact := fun source =>
      ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
        source.read y = some (.heap address) → source.heap address = some object →
          ∃ objectFields usizeFields scalarBytes,
            object.payload = .constructor objectFields usizeFields scalarBytes)
    (keptFact := fun _ => True)
    checkedProgramInput exclusive objectLayout namesNodup functionNames compatibility
    valueShape declarationType distinct discriminantType route
    (fun alt member => by
      rcases arms alt member with code | code <;> rw [code] <;>
        simp [Direct.emitJoinPoints, Pure.pure, Except.pure])
    (fun {_} holds {_ _} found lookup => holds found lookup) (fun _ _ _ => trivial)
    fun alt member => by
      rcases arms alt member with code | code <;> rw [code]
      · exact LocatedEntryRelation.countedReturnRecursive x ready le
      · exact
          LocatedEntryRelation.countedDeleteRecursive includes decrementRefinement
            checkedProgramInput deleteHeader functionNames
            (fact := fun source =>
              True ∧
                ((∀ {byte : UInt8},
                    selectAlt? byte.toNat alternatives = some (.del y (.return x)) → byte = 0) →
                  CertiLean.Runtime.ExclusiveLive y source) ∧
                ∃ byte : UInt8, source.read declaration.fvarId = some (.scalar (.uint8 byte)) ∧
                  selectAlt? byte.toNat alternatives = some (.del y (.return x)))
            (nextFact := fun _ => True)
            (fun holds => CertiLean.Runtime.ExclusiveLive.deleteLive (holds.2.1 selects))
            (by intros; trivial)
            (LocatedEntryRelation.countedReturnRecursive x ready le)

/-- `FieldTagged index x source`: the field `index` of every object that `x` names in `source` is a
tagged scalar. -/
def FieldTagged (index : Nat) (x : FVarId) (source : CertiLean.Runtime.State) : Prop :=
  ∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    {objectFields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8} {field : CertiLean.Runtime.Value},
    source.read x = some (.heap address) → source.heap address = some object →
      object.payload = .constructor objectFields usizeFields scalarBytes →
        objectFields[index]? = some field → ∃ payload, field = .tagged payload

/-- `let u := oproj[i] x; dec u; del x; return r` has a counted simulation at every state where
`DeleteLive x` holds and the field `i` of every object that `x` names is a tagged scalar
(`LocatedEntryRelation.countedReleasedPairRecursive`): the field is no heap reference, so `u` is
ready for its final `dec`, the checked decrement of a tagged scalar changes no state, and the
write of `u` keeps both facts of `x` (`DeleteLive.of_heap`); the deletion of `x` then runs at
`DeleteLive x` (`LocatedEntryRelation.countedDeleteRecursive`). -/
theorem releasedPairDelete_countedReleasedPair
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat}
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (declaration : LetDecl .impure) (index : Nat) (x r : FVarId)
    (valueShape : declaration.value = .oproj index x)
    (objectType : Direct.isObjectType declaration.type = true)
    (distinct : x.name ≠ declaration.fvarId.name)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType r)
    (le : finalHeadroom ≤ headroom) :
    CountedReturnRecursive program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun source => CertiLean.Runtime.DeleteLive x source ∧ FieldTagged index x source)
      (.let declaration (.dec declaration.fvarId 1 true false none (.del x (.return r)))) :=
  LocatedEntryRelation.countedReleasedPairRecursive (cells := []) certificate composites_eq
    includes
    decrementRefinement checkedProgramInput decrementHeader functionNames compatibility valueShape
    objectType
    (nextFact := fun source => CertiLean.Runtime.DeleteLive x source ∧ FieldTagged index x source)
    (fun holds read projection => by
      intro address _ found _ _
      rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl] at found
      cases found
      cases projection with
      | constructor lookup shape field =>
          obtain ⟨_, tagged⟩ := holds.2 read lookup shape field
          cases tagged)
    (fun {source _ _ result} holds read projection decrement => by
      obtain ⟨payload, rfl⟩ : ∃ payload, result = CertiLean.Runtime.Value.tagged payload := by
        cases projection with
        | constructor lookup shape field => exact holds.2 read lookup shape field
      cases decrement
      have same := CertiLean.Runtime.State.read_write_of_name_ne source declaration.fvarId x
        (.tagged payload) distinct
      refine ⟨CertiLean.Runtime.DeleteLive.of_heap holds.1 same fun lookup =>
          ⟨_, lookup, id, fun constructor => ⟨_, _, _, constructor⟩⟩, ?_⟩
      intro _ _ _ _ _ _ found
      exact holds.2 (same.symm.trans found))
    (LocatedEntryRelation.countedDeleteRecursive includes decrementRefinement checkedProgramInput
      deleteHeader functionNames (nextFact := fun _ => True) (fun holds => holds.1)
      (by intros; trivial) (LocatedEntryRelation.countedReturnRecursive r ready le))

/-- `FieldsTyped x code`: `code` is a run of `let u := oproj[i] x; dec u` in front of a jump, where
every `u` has an object type and a name other than the name of `x`. -/
inductive FieldsTyped (x : FVarId) : Code .impure → Prop
  | jump {j : FVarId} {args : Array (Arg .impure)} : FieldsTyped x (.jmp j args)
  | pair {declaration : LetDecl .impure} {next : Code .impure} :
      Direct.isObjectType declaration.type = true → x.name ≠ declaration.fvarId.name →
      FieldsTyped x next →
      FieldsTyped x (.let declaration (.dec declaration.fvarId 1 true false none next))

/-- Every fast arm `(let u := oproj[i] x; dec u)*; jmp j x c` that `releasedFields` parses, with
typed fields (`FieldsTyped`), into join points `j token flag` whose body is `del token; return r`,
has a counted simulation from `headroom` to every `finalHeadroom ≤ headroom` under lexical entries
anchored at the root of every structural jump environment, at every state where `DeleteLive x`
holds and every field of every object that `x` names is a tagged scalar
(`LocatedEntryRelation.countedReleasedFieldsRecursive`): each field is released as in
`releasedPairDelete_countedReleasedPair`, which keeps both facts, and the jump passes `x` to
`token`, whose `DeleteLive` the deletion needs (`deleteJump_countedJump`). -/
theorem releasedFieldsDelete_countedReleasedFields
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {functionDeclaration : Decl .impure}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat}
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation root)
    {j x c r : FVarId} {token flag : Param .impure}
    (params :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.params.toList = [token, flag])
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.value = .del token.fvarId (.return r))
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType r)
    (le : finalHeadroom ≤ headroom)
    {fuel : Nat} {code : Code .impure} {released : List (FVarId × Nat)}
    (parsed : Source.Ownership.releasedFields j x c fuel code = some released)
    (typed : FieldsTyped x code) :
    CountedReturnRecursive program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun source =>
        CertiLean.Runtime.DeleteLive x source ∧ ∀ index, FieldTagged index x source)
      code root := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact LocatedEntryRelation.countedReleasedFieldsRecursive (j := j) (c := c) (cells := [])
    (fact := fun code source =>
      FieldsTyped x code ∧ CertiLean.Runtime.DeleteLive x source ∧
        ∀ index, FieldTagged index x source)
    certificate composites_eq includes decrementRefinement checkedProgramInput decrementHeader
    functionNames compatibility
    (fun _ holds => by
      obtain ⟨typed, -, -⟩ := holds
      cases typed with
      | pair objectType _ _ => exact objectType)
    (fun _ holds read projection => by
      intro address _ found _ _
      rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl] at found
      cases found
      cases projection with
      | constructor lookup shape field =>
          obtain ⟨_, tagged⟩ := holds.2.2 _ read lookup shape field
          cases tagged)
    (fun {_ _ _ source _ _ result} _ holds read projection decrement => by
      obtain ⟨typed, live, tagged⟩ := holds
      cases typed with
      | pair _ named typedNext =>
          obtain ⟨payload, rfl⟩ :
              ∃ payload, result = CertiLean.Runtime.Value.tagged payload := by
            cases projection with
            | constructor lookup shape field => exact tagged _ read lookup shape field
          cases decrement
          have same := CertiLean.Runtime.State.read_write_of_name_ne source _ x
            (.tagged payload) named
          refine ⟨typedNext, CertiLean.Runtime.DeleteLive.of_heap live same fun lookup =>
              ⟨_, lookup, id, fun constructor => ⟨_, _, _, constructor⟩⟩, ?_⟩
          intro index _ _ _ _ _ _ found
          exact tagged index (same.symm.trans found))
    (fun {args} shape => by
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact deleteJump_countedJump (fvarId := j) (arguments := args) (clightTail := [])
        (argument := .fvar x) includes
        decrementRefinement checkedProgramInput deleteHeader functionNames argumentsEnvironment
        header structural body
        (fun lookup => by rw [params lookup]; simpa using distinct)
        (fun lookup => by rw [params lookup, shape]; simp)
        ready le valid avoids below unreserved located counts
        (by intro y same; cases same; exact holds.2.1))
    parsed valid avoids below unreserved located counts ⟨typed, holds⟩

/-- Every slow arm `(inc z)*; dec x; jmp j ◾ c` that `maskedFields` parses, with the list `masked`
of the locals that it increments, all of them in `borrowed` (`IncrementsIn`), into join points
`j token flag` whose body is `del token; return r`, has a counted simulation from
`headroom + masked.length` to every `finalHeadroom ≤ headroom` under lexical entries anchored at
the root of every structural jump environment, at every state where `x` is one of some owned
locals that are `OwnedLocalsReady` with the borrowed locals `borrowed`
(`LocatedEntryRelation.countedMaskedFieldsOwned`): each `inc z` adds an owned copy of `z`
with the room that the headroom gives (`OwnedLocalsReady.increment`), the `dec x` of an owned
local is ready (`DecrementReady.of_ownedLocalsReady`), and the jump passes `◾` to `token`, so the
deletion needs no fact (`deleteJump_countedJump`). -/
theorem maskedFieldsDelete_countedMaskedFields
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {functionDeclaration : Decl .impure}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {projectionIds : ProjectionHeaderClight.Identifiers} {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds directContext lowered
        functionContinuation root)
    {j x c r : FVarId} {token flag : Param .impure}
    (params :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.params.toList = [token, flag])
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.value = .del token.fvarId (.return r))
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType r)
    (le : finalHeadroom ≤ headroom) {borrowed : List FVarId}
    {fuel : Nat} {code : Code .impure} {masked : List FVarId}
    (parsed : Source.Ownership.maskedFields j x c fuel code = some masked)
    (typed : IncrementsIn borrowed x code) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (headroom + masked.length) finalHeadroom
      (fun source =>
        ∃ owned, x ∈ owned ∧ CertiLean.Runtime.OwnedLocalsReady owned borrowed source)
      code root := by
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact LocatedEntryRelation.countedMaskedFieldsOwned includes decrementRefinement
    checkedProgramInput incrementHeader decrementHeader directTarget functionNames
    (fun {args} shape => by
      intro valid avoids below unreserved _ _ _ _ _ located counts _
      exact deleteJump_countedJump (fvarId := j) (arguments := args) (clightTail := [])
        (argument := .erased) includes decrementRefinement checkedProgramInput deleteHeader
        functionNames argumentsEnvironment header structural body
        (fun lookup => by rw [params lookup]; simpa using distinct)
        (fun lookup => by rw [params lookup, shape]; simp)
        ready le valid avoids below unreserved located counts
        (by intro y same; cases same))
    parsed typed valid avoids below unreserved located counts holds

/-- Every slow arm `(inc z)*; dec x; jmp j ◾ c` that `maskedFields` parses, into join points
`j token flag` whose body is `del token; return r`, has a counted simulation from
`headroom + masked.length` to every `finalHeadroom ≤ headroom` under lexical entries anchored at
the root of every structural jump environment, at the covered fact `CoveredFact frame (x :: owned)`
for every frame and pair of lists of owned locals `owned` and `masked`, when the names of `token`
and `flag` differ from each other and from `masked ++ owned`
(`JumpStructuralEnvironment.countedResetSlowArmRecursive`, with `return r` by
`LocatedEntryRelation.countedReturnRecursive` under the continuation of the body). Unlike
`maskedFieldsDelete_countedMaskedFields`, the incremented locals need no premise. -/
theorem slowArmDelete_countedResetSlowArm
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {functionDeclaration : Decl .impure}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat}
    {frame : List CertiLean.Runtime.Value} {owned masked : List FVarId}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {projectionIds : ProjectionHeaderClight.Identifiers} {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds directContext lowered
        functionContinuation root)
    {j x c r : FVarId} {token flag : Param .impure}
    (params :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.params.toList = [token, flag])
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins j = some declaration → declaration.value = .del token.fvarId (.return r))
    (tokenFresh : ∀ other ∈ masked ++ owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ masked ++ owned, other.name ≠ flag.fvarId.name)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType r)
    (le : finalHeadroom ≤ headroom)
    {fuel : Nat} {code : Code .impure}
    (parsed : Source.Ownership.maskedFields j x c fuel code = some masked) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (headroom + masked.length) finalHeadroom
      (CoveredFact frame (x :: owned)) code root :=
  structural.countedResetSlowArmRecursive includes decrementRefinement checkedProgramInput
    incrementHeader decrementHeader deleteHeader directTarget functionNames argumentsEnvironment
    header body params tokenFresh flagFresh distinct
    (by simp [Direct.emitJoinPoints, Pure.pure, Except.pure])
    (fun callContinuation_eq => by
      rw [← callContinuation_eq]
      exact LocatedEntryRelation.countedReturnRecursive r ready le)
    parsed

/-- Every reset switch that `resetSwitchOf?` reads off the continuation `next` of a join point
`decl`, whose parameters are `token flag` and whose body is `del token; return r`, with typed
fields in its fast arm (`FieldsTyped`) and borrowed increments in its slow arm (`IncrementsIn`),
has a counted simulation from `headroom + sw.masked.length` to every `finalHeadroom ≤ headroom`
under lexical entries anchored at the root of every structural jump environment, at every Clight
tail and every state where `x` names constructors whose fields are tagged scalars and `x` is one of
some owned locals, none named `c`, that are `OwnedLocalsReady` with `borrowed`
(`LocatedEntryRelation.countedResetSwitchRecursive`): the observation writes a scalar to `c`, which
keeps the tagged fields and the owned locals (`OwnedLocalsReady.write`), the fast arm runs as in
`releasedFieldsDelete_countedReleasedFields` and the slow arm as in
`maskedFieldsDelete_countedMaskedFields`. -/
theorem resetSwitchDelete_countedResetSwitch
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {functionDeclaration : Decl .impure}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat}
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projection_eq :
      Program.GeneratedMainInlineHeader.identifiers.projection = ids.release.projection)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation root)
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    {r : FVarId} {token flag : Param .impure}
    (params :
      ∀ {declaration : FunDecl .impure},
        sourceJoins decl.fvarId = some declaration → declaration.params.toList = [token, flag])
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins decl.fvarId = some declaration →
          declaration.value = .del token.fvarId (.return r))
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType r)
    (le : finalHeadroom ≤ headroom) {borrowed : List FVarId}
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (fastTyped :
      ∀ {code : Code .impure}, Source.Ownership.IsAlternative next code →
        Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel code =
          some sw.released → FieldsTyped sw.origin code)
    (slowTyped :
      ∀ {code : Code .impure},
        Source.Ownership.maskedFields decl.fvarId sw.origin sw.check fuel code = some sw.masked →
          IncrementsIn borrowed sw.origin code) :
    CountedReturnRecursive program runtime primitives ids.release.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (headroom + sw.masked.length) finalHeadroom
      (fun source =>
        (∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
          source.read sw.origin = some (.heap address) → source.heap address = some object →
            ∃ objectFields usizeFields scalarBytes,
              object.payload = .constructor objectFields usizeFields scalarBytes) ∧
        (∀ index, FieldTagged index sw.origin source) ∧
          ∃ owned, sw.origin ∈ owned ∧ (∀ other ∈ owned, other.name ≠ sw.check.name) ∧
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source)
      next root clightTail := by
  obtain ⟨_, _, _, _, _, _, _, names, _⟩ := Source.Ownership.resetSwitchOf?_shape switch
  exact LocatedEntryRelation.countedResetSwitchRecursive
    (keptFact := fun source =>
      (∀ index, FieldTagged index sw.origin source) ∧
        ∃ owned, sw.origin ∈ owned ∧ CertiLean.Runtime.OwnedLocalsReady owned borrowed source)
    switch checkedProgramInput exclusive objectLayout namesNodup functionNames compatibility
    declarationType discriminantType (fun {_} holds {_ _} found lookup => holds.1 found lookup)
    (fun {source _ result} holds _ shared => by
      obtain ⟨-, tagged, owned, member, fresh, ownedReady⟩ := holds
      have same := CertiLean.Runtime.State.read_write_of_name_ne source sw.check sw.origin
        result fun same => names (congrArg FVarId.mk same)
      refine ⟨fun index => ?_, owned, member, ownedReady.write fresh ?_⟩
      · intro _ _ _ _ _ _ found
        exact tagged index (same.symm.trans found)
      · cases shared
        intro _ impossible
        cases impossible)
    (fun alternative fastParsed => by
      rw [← projection_eq, ← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
        executionContinuation]
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact releasedFieldsDelete_countedReleasedFields certificate composites_eq includes
        decrementRefinement checkedProgramInput decrementHeader deleteHeader functionNames
        compatibility argumentsEnvironment header structural params distinct body ready
        (Nat.le_trans le (Nat.le_add_right _ _)) fastParsed (fastTyped alternative fastParsed) valid
        avoids below unreserved located counts
        ⟨CertiLean.Runtime.ExclusiveLive.deleteLive holds.2.1, holds.1.1⟩)
    (fun slowParsed => by
      rw [← projection_eq, ← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
        executionContinuation]
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact maskedFieldsDelete_countedMaskedFields includes decrementRefinement
        checkedProgramInput incrementHeader decrementHeader deleteHeader directTarget functionNames
        argumentsEnvironment header structural params distinct body ready le slowParsed
        (slowTyped slowParsed) valid avoids below unreserved located counts holds.1.2)

/-- The whole reset block `jp j token flag := del token; return r; next`, for every reset switch
`next` that `resetSwitchOf?` reads off it with the arms of `resetSwitchDelete_countedResetSwitch`,
at the root of every structural jump environment (`LocatedEntryRelation.countedResetJoinRecursive`):
the observation keeps the tagged fields and the owned locals, the fast arm enters at the facts of
`releasedFieldsDelete_countedReleasedFields` and the slow arm at those of
`maskedFieldsDelete_countedMaskedFields`; the fast jump binds `token` to `x` and the slow one to
`◾`, so both give `DeleteLive token` (`DeleteLive.of_bindParams`), at which the body
`del token; return r` runs from `headroom`, the headroom left after the slow arm's increments. -/
theorem resetBlockDelete_countedResetBlock
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {functionDeclaration : Decl .impure}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat}
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projection_eq :
      Program.GeneratedMainInlineHeader.identifiers.projection = ids.release.projection)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation root)
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    {r : FVarId} {token flag : Param .impure}
    (params : decl.params.toList = [token, flag])
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (body : decl.value = .del token.fvarId (.return r))
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType r)
    (le : finalHeadroom ≤ headroom) {borrowed : List FVarId}
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (fastTyped :
      ∀ {code : Code .impure}, Source.Ownership.IsAlternative next code →
        Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel code =
          some sw.released → FieldsTyped sw.origin code)
    (slowTyped :
      ∀ {code : Code .impure},
        Source.Ownership.maskedFields decl.fvarId sw.origin sw.check fuel code = some sw.masked →
          IncrementsIn borrowed sw.origin code) :
    CountedReturnRecursive program runtime primitives ids.release.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (headroom + sw.masked.length) finalHeadroom
      (fun source =>
        (∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
          source.read sw.origin = some (.heap address) → source.heap address = some object →
            ∃ objectFields usizeFields scalarBytes,
              object.payload = .constructor objectFields usizeFields scalarBytes) ∧
        (∀ index, FieldTagged index sw.origin source) ∧
          ∃ owned, sw.origin ∈ owned ∧ (∀ other ∈ owned, other.name ≠ sw.check.name) ∧
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source)
      (.jp decl next) root := by
  obtain ⟨_, _, _, _, _, _, _, names, _⟩ := Source.Ownership.resetSwitchOf?_shape switch
  have nodup : (decl.params.toList.map fun parameter => parameter.fvarId.name).Nodup := by
    rw [params]
    simpa using distinct
  exact LocatedEntryRelation.countedResetJoinRecursive
    (keptFact := fun source =>
      (∀ index, FieldTagged index sw.origin source) ∧
        ∃ owned, sw.origin ∈ owned ∧ CertiLean.Runtime.OwnedLocalsReady owned borrowed source)
    (fastFact := fun code source =>
      FieldsTyped sw.origin code ∧ CertiLean.Runtime.DeleteLive sw.origin source ∧
        ∀ index, FieldTagged index sw.origin source)
    (slowFact := fun code source =>
      (IncrementsIn borrowed sw.origin code ∧
          ∃ owned, sw.origin ∈ owned ∧ CertiLean.Runtime.OwnedLocalsReady owned borrowed source) ∨
        ∃ target args, code = .jmp target args)
    (bodyFact := CertiLean.Runtime.DeleteLive token.fvarId)
    switch projection_eq.symm checkedProgramInput directTarget certificate composites_eq includes
    decrementRefinement exclusive objectLayout namesNodup incrementHeader decrementHeader header
    functionNames compatibility argumentsEnvironment (projection_eq ▸ structural)
    declarationType discriminantType (fun {_} holds {_ _} found lookup => holds.1 found lookup)
    (fun {source _ result} holds _ shared => by
      obtain ⟨-, tagged, owned, member, fresh, ownedReady⟩ := holds
      have same := CertiLean.Runtime.State.read_write_of_name_ne source sw.check sw.origin
        result fun same => names (congrArg FVarId.mk same)
      refine ⟨fun index => ?_, owned, member, ownedReady.write fresh ?_⟩
      · intro _ _ _ _ _ _ found
        exact tagged index (same.symm.trans found)
      · cases shared
        intro _ impossible
        cases impossible)
    (fun {_} alternative parsed {_} holds live => ⟨fastTyped alternative parsed, live, holds.1⟩)
    (fun _ holds => by
      obtain ⟨typed, -, -⟩ := holds
      cases typed with
      | pair objectType _ _ => exact objectType)
    (fun _ holds read projection => by
      intro address _ found _ _
      rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl] at found
      cases found
      cases projection with
      | constructor lookup shape field =>
          obtain ⟨_, tagged⟩ := holds.2.2 _ read lookup shape field
          cases tagged)
    (fun {_ _ _ source _ _ result} _ holds read projection decrement => by
      obtain ⟨typed, live, tagged⟩ := holds
      cases typed with
      | pair _ named typedNext =>
          obtain ⟨payload, rfl⟩ :
              ∃ payload, result = CertiLean.Runtime.Value.tagged payload := by
            cases projection with
            | constructor lookup shape field => exact tagged _ read lookup shape field
          cases decrement
          have same := CertiLean.Runtime.State.read_write_of_name_ne source _ sw.origin
            (.tagged payload) named
          refine ⟨typedNext, CertiLean.Runtime.DeleteLive.of_heap live same fun lookup =>
              ⟨_, lookup, id, fun constructor => ⟨_, _, _, constructor⟩⟩, ?_⟩
          intro index _ _ _ _ _ _ found
          exact tagged index (same.symm.trans found))
    (fun {_} parsed {_} holds => .inl ⟨slowTyped parsed, holds.2⟩)
    (fun holds read step fits => by
      rcases holds with ⟨typed, owned, member, ownedReady⟩ | ⟨_, _, impossible⟩
      · cases typed with
        | inc borrowedMember nextTyped =>
            refine .inl ⟨nextTyped, _, List.mem_append_right _ member,
              ownedReady.increment (.inr borrowedMember) read ?_ step⟩
            intro address object references _ lookup counted
            have room := fits address object lookup
            rw [counted] at room
            exact room
      · cases impossible)
    (fun _ holds => by
      rcases holds with ⟨-, owned, member, ownedReady⟩ | ⟨_, _, impossible⟩
      · exact DecrementReady.of_ownedLocalsReady ownedReady member
      · cases impossible)
    (fun _ _ _ _ => .inr ⟨_, _, rfl⟩) (Nat.le_add_left _ _)
    (fun {_} shape {_ _ _} holds evaluated binding =>
      CertiLean.Runtime.DeleteLive.of_bindParams (parameter := token)
        (argument := .fvar sw.origin) nodup evaluated binding (by rw [params, shape]; simp)
        (by intro y same; cases same; exact holds.2.1))
    (fun {_} shape {_ _ _} _ evaluated binding =>
      CertiLean.Runtime.DeleteLive.of_bindParams (parameter := token) (argument := .erased)
        nodup evaluated binding (by rw [params, shape]; simp) (by intro y same; cases same))
    fun {bodyContinuation} callContinuation_eq {_ _ _ _} bodyLowering => by
      have joins : Direct.emitJoinPoints directContext decl.value = .ok [] := by
        rw [body]
        simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
      rw [bodyLowering.lowering.clightJoins_eq_nil joins, body, ← callContinuation_eq]
      exact
        CountedLocatedRecursiveWith.anchor
          (LocatedEntryRelation.countedDeleteRecursive includes decrementRefinement
            checkedProgramInput deleteHeader functionNames (nextFact := fun _ => True)
            (fun holds => holds) (by intros; trivial)
            (LocatedEntryRelation.countedReturnRecursive r ready
              (by rw [Nat.add_sub_cancel]; exact le)))
          root

/-- Every reuse switch that `reuseSwitchOf?` reads, into join points whose body is `return x`,
has a counted simulation at the fact that the object of the token `t` is counted
(`State.CountedAt`) when the allocation of the slow arm has a field and
room for `headroom` and the slots of the scalar stores of the slow arm fit (`fits`): every jump to
the target runs `return x` at the fact `True` (`JumpStructuralEnvironment.countedJumpRecursive`),
so the jumps of both arms have counted simulations
(`LocatedEntryRelation.countedReuseSwitchRecursive`). -/
theorem reuseSwitchReturn_countedReuseSwitch
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {functionDeclaration : Decl .impure}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {headroom finalHeadroom : Nat}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {t flag x : FVarId} {sw : Source.Ownership.ReuseSwitch} {fuel : Nat} {typeName : Name}
    {resultType : Expr} {alternatives : List (Alt .impure)}
    (switch : Source.Ownership.reuseSwitchOf? fuel t alternatives = some sw)
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(sw.info.size = 0 && sw.info.usize = 0 && sw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins sw.target = some declaration → declaration.value = .return x)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType x)
    (le : finalHeadroom ≤ headroom)
    (fits : ∀ y ∈ sw.scalars, ScalarSlotFits y.1) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      headroom (fun source => source.CountedAt t)
      (.cases (.mk typeName resultType flag ⟨alternatives⟩)) root := by
  have jumpAt :
      ∀ {args : Array (Arg .impure)},
        CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
          lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
          rootMemory sourceJoins sourceResult
          (FramedResultRelation reserved rootMemory returnType
            (CountedResultRelation program runtime primitives projectionIds
              executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
          headroom (fun _ => True) (.jmp sw.target args) root := by
    intro args
    exact structural.countedJumpRecursive (bodyFact := fun _ => True) argumentsEnvironment
      boxHeader (fun {_} _ {_ _ _} _ _ _ => trivial)
      fun {declaration} lookup {bodyContinuation} callContinuation_eq {_ _ _ _} bodyLowering => by
        have bodyJoins : Direct.emitJoinPoints directContext declaration.value = .ok [] := by
          rw [body lookup]
          simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
        rw [bodyLowering.lowering.clightJoins_eq_nil bodyJoins, body lookup,
          ← callContinuation_eq]
        exact
          CountedLocatedRecursiveWith.anchor
            (LocatedEntryRelation.countedReturnRecursive x ready le) root
  exact LocatedEntryRelation.countedReuseSwitchRecursive includes setterIncludes
    argumentsEnvironment objectSetHeader tagHeader setters littleEndian compatibility switch
    flagType reference room (fun holds => holds) (fun _ => jumpAt) (fun _ => jumpAt) fits

/-- The premises `switch`, `reference` and `fits` of `reuseSwitchReturn_countedReuseSwitch` hold
of one switch: `reuseSwitchOf?` reads the alternatives whose fast arm `jmp r t` jumps with the
token and whose slow arm `let a := ctor info t; uset a[0] := y; jmp r a` allocates a cell with one
field, stores one `USize` field and jumps with it; the allocation has a field and its slot fits. -/
example :
    ∃ sw : Source.Ownership.ReuseSwitch,
      Source.Ownership.reuseSwitchOf? 2 ⟨`t⟩
          [.ctorAlt { name := `A, cidx := 0, size := 1, usize := 1, ssize := 0 }
              (.jmp ⟨`r⟩ #[.fvar ⟨`t⟩]),
            .ctorAlt { name := `B, cidx := 1, size := 1, usize := 1, ssize := 0 }
              (.let
                { fvarId := ⟨`a⟩, binderName := `a, type := .const `obj []
                  value := .ctor { name := `B, cidx := 1, size := 1, usize := 1, ssize := 0 }
                    #[.fvar ⟨`t⟩] }
                (.uset ⟨`a⟩ 0 ⟨`y⟩ (.jmp ⟨`r⟩ #[.fvar ⟨`a⟩])))] = some sw ∧
        ¬(sw.info.size = 0 && sw.info.usize = 0 && sw.info.ssize = 0) ∧
        ∀ y ∈ sw.scalars, ScalarSlotFits y.1 := by
  refine ⟨_, rfl, by decide, fun y mem => ?_⟩
  obtain rfl : y = (some (.usize 0), ⟨`y⟩) := List.mem_singleton.mp mem
  exact (by decide : 0 < UInt32.size)

/-- Every reuse join point `jp r z := return x` followed by a reuse switch that `reuseSwitchOf?`
reads and whose arms jump to `r` (`target`) has a counted simulation at every fact `fact` that
makes the object of the token `t` counted (`counted`) when the allocation of the slow arm has a
field and room for `headroom` and the slots of the scalar stores of the slow arm fit (`fits`): the
body `return x` runs at the fact `True`, which every binding of the parameters of `r` gives
(`LocatedEntryRelation.countedReuseJoinRecursive`). -/
theorem reuseJoinReturn_countedReuseJoin
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {functionDeclaration : Decl .impure}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {headroom finalHeadroom : Nat}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (boxHeader :
      Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime projectionIds
        directContext lowered functionContinuation root)
    {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {fact : CertiLean.Runtime.State → Prop}
    {t flag x : FVarId} {sw : Source.Ownership.ReuseSwitch} {fuel : Nat} {typeName : Name}
    {resultType : Expr} {alternatives : List (Alt .impure)} {reuseJoin : FunDecl .impure}
    (switch : Source.Ownership.reuseSwitchOf? fuel t alternatives = some sw)
    (target : sw.target = reuseJoin.fvarId)
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(sw.info.size = 0 && sw.info.usize = 0 && sw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (counted : ∀ {source : CertiLean.Runtime.State}, fact source → source.CountedAt t)
    (body : reuseJoin.value = .return x)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType x)
    (le : finalHeadroom ≤ headroom)
    (fits : ∀ y ∈ sw.scalars, ScalarSlotFits y.1) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      headroom fact (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) root :=
  LocatedEntryRelation.countedReuseJoinRecursive (bodyFact := fun _ => True) includes
    setterIncludes argumentsEnvironment objectSetHeader tagHeader setters littleEndian
    compatibility boxHeader structural switch target flagType reference room counted fits
    (by intros; trivial) (by intros; trivial)
    fun {bodyContinuation} callContinuation_eq {_ _ _ _} bodyLowering => by
      have bodyJoins : Direct.emitJoinPoints directContext reuseJoin.value = .ok [] := by
        rw [body]
        simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
      rw [bodyLowering.lowering.clightJoins_eq_nil bodyJoins, body, ← callContinuation_eq]
      exact
        CountedLocatedRecursiveWith.anchor
          (LocatedEntryRelation.countedReturnRecursive x ready le) root

/-- The whole reset block `jp j token flag := (jp r z := return x; cases f [...]); next`, for every
reset switch `next` that `resetSwitchOf?` reads off it with the arms of
`resetSwitchDelete_countedResetSwitch`, whose body is a reuse join point into `return x` with a
reuse switch that `reuseSwitchOf?` reads (`LocatedEntryRelation.countedResetReuseJoinRecursive`):
the arms of the reset switch are those of `resetBlockDelete_countedResetBlock`, the jumps into `j`
and into `r` give the facts that the token `t` is counted (`State.CountedAt`) and `True`, at
which the reuse switch and `return x` run from `headroom`, the headroom left after the slow arm's
increments. The token is the first parameter of `j` (`params`, `tokenName`, `distinct`): the fast
arm passes the live counted cell (`DeleteLive`), the slow arm the erased value. -/
theorem resetReuseReturn_countedResetReuseBlock
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {functionDeclaration : Decl .impure}
    {ids : DataRuntimeHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : CertiLean.JoinEnv}
    {sourceResult : CertiLean.ExecResult (CertiLean.Runtime.model primitives)}
    {headroom finalHeadroom : Nat}
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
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
        (model := clightModel program runtime) (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (projection_eq :
      Program.GeneratedMainInlineHeader.identifiers.projection = ids.release.projection)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation root)
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    {t flag x : FVarId} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat} {typeName : Name}
    {resultType : Expr} {alternatives : List (Alt .impure)} {reuseJoin : FunDecl .impure}
    (value : decl.value = .jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩)))
    {tokenParam flagParam : Param .impure}
    (params : decl.params.toList = [tokenParam, flagParam]) (tokenName : tokenParam.fvarId = t)
    (distinct : t.name ≠ flagParam.fvarId.name)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel t alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (reuseRoom : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (body : reuseJoin.value = .return x)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType x)
    (le : finalHeadroom ≤ headroom) {borrowed : List FVarId}
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (fastTyped :
      ∀ {code : Code .impure},
        Source.Ownership.releasedFields decl.fvarId sw.origin sw.check fuel code =
          some sw.released → FieldsTyped sw.origin code)
    (slowTyped :
      ∀ {code : Code .impure},
        Source.Ownership.maskedFields decl.fvarId sw.origin sw.check fuel code = some sw.masked →
          IncrementsIn borrowed sw.origin code) :
    CountedReturnRecursive program runtime primitives ids.release.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (headroom + sw.masked.length) finalHeadroom
      (fun source =>
        (∀ {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
          source.read sw.origin = some (.heap address) → source.heap address = some object →
            ∃ objectFields usizeFields scalarBytes,
              object.payload = .constructor objectFields usizeFields scalarBytes) ∧
        (∀ index, FieldTagged index sw.origin source) ∧
          ∃ owned, sw.origin ∈ owned ∧ (∀ other ∈ owned, other.name ≠ sw.check.name) ∧
            CertiLean.Runtime.OwnedLocalsReady owned borrowed source)
      (.jp decl next) root := by
  obtain ⟨_, _, _, _, _, _, _, names, _⟩ := Source.Ownership.resetSwitchOf?_shape switch
  exact LocatedEntryRelation.countedResetReuseJoinRecursive
    (keptFact := fun source =>
      (∀ index, FieldTagged index sw.origin source) ∧
        ∃ owned, sw.origin ∈ owned ∧ CertiLean.Runtime.OwnedLocalsReady owned borrowed source)
    (fastFact := fun code source =>
      FieldsTyped sw.origin code ∧ CertiLean.Runtime.DeleteLive sw.origin source ∧
        ∀ index, FieldTagged index sw.origin source)
    (slowFact := fun code source =>
      (IncrementsIn borrowed sw.origin code ∧
          ∃ owned, sw.origin ∈ owned ∧ CertiLean.Runtime.OwnedLocalsReady owned borrowed source) ∨
        ∃ target args, code = .jmp target args)
    (bodyFact := fun source => source.CountedAt t) (reuseFact := fun _ => True)
    (armFact := fun _ source => source.CountedAt t)
    (allocatedFact := fun _ => True)
    switch projection_eq.symm checkedProgramInput directTarget certificate composites_eq includes
    decrementRefinement exclusive objectLayout namesNodup incrementHeader decrementHeader header
    functionNames compatibility argumentsEnvironment (projection_eq ▸ structural)
    declarationType discriminantType (fun {_} holds {_ _} found lookup => holds.1 found lookup)
    (fun {source _ result} holds _ shared => by
      obtain ⟨-, tagged, owned, member, fresh, ownedReady⟩ := holds
      have same := CertiLean.Runtime.State.read_write_of_name_ne source sw.check sw.origin
        result fun same => names (congrArg FVarId.mk same)
      refine ⟨fun index => ?_, owned, member, ownedReady.write fresh ?_⟩
      · intro _ _ _ _ _ _ found
        exact tagged index (same.symm.trans found)
      · cases shared
        intro _ impossible
        cases impossible)
    (fun {_} parsed {_} holds live => ⟨fastTyped parsed, live, holds.1⟩)
    (fun _ holds => by
      obtain ⟨typed, -, -⟩ := holds
      cases typed with
      | pair objectType _ _ => exact objectType)
    (fun _ holds read projection => by
      intro address _ found _ _
      rw [CertiLean.Runtime.State.read_write, ite_eq_left rfl] at found
      cases found
      cases projection with
      | constructor lookup shape field =>
          obtain ⟨_, tagged⟩ := holds.2.2 _ read lookup shape field
          cases tagged)
    (fun {_ _ _ source _ _ result} _ holds read projection decrement => by
      obtain ⟨typed, live, tagged⟩ := holds
      cases typed with
      | pair _ named typedNext =>
          obtain ⟨payload, rfl⟩ :
              ∃ payload, result = CertiLean.Runtime.Value.tagged payload := by
            cases projection with
            | constructor lookup shape field => exact tagged _ read lookup shape field
          cases decrement
          have same := CertiLean.Runtime.State.read_write_of_name_ne source _ sw.origin
            (.tagged payload) named
          refine ⟨typedNext, CertiLean.Runtime.DeleteLive.of_heap live same fun lookup =>
              ⟨_, lookup, id, fun constructor => ⟨_, _, _, constructor⟩⟩, ?_⟩
          intro index _ _ _ _ _ _ found
          exact tagged index (same.symm.trans found))
    (fun {_} parsed {_} holds => .inl ⟨slowTyped parsed, holds.2⟩)
    (fun holds read step fits => by
      rcases holds with ⟨typed, owned, member, ownedReady⟩ | ⟨_, _, impossible⟩
      · cases typed with
        | inc borrowedMember nextTyped =>
            refine .inl ⟨nextTyped, _, List.mem_append_right _ member,
              ownedReady.increment (.inr borrowedMember) read ?_ step⟩
            intro address object references _ lookup counted
            have room := fits address object lookup
            rw [counted] at room
            exact room
      · cases impossible)
    (fun _ holds => by
      rcases holds with ⟨-, owned, member, ownedReady⟩ | ⟨_, _, impossible⟩
      · exact DecrementReady.of_ownedLocalsReady ownedReady member
      · cases impossible)
    (fun _ _ _ _ => .inr ⟨_, _, rfl⟩) (Nat.le_add_left _ _)
    (fun {_} shape {state _ values} holds evaluated bound => by
      rw [shape] at evaluated
      rw [params] at bound
      obtain ⟨_, live, _⟩ := holds
      have lengths := evaluated.length_eq
      rcases values with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
        first | (simp [bindParams] at bound; done) | (simp at lengths; done) | skip
      have originRead := EvalArg.fvar_read evaluated.head
      simp only [bindParams] at bound
      obtain rfl := Option.some.inj bound
      intro address read object lookup
      change ((state.write tokenParam.fvarId _).write flagParam.fvarId _).read t = _
        at read
      rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ distinct, ← tokenName,
        CertiLean.Runtime.State.read_write, ite_eq_left rfl] at read
      cases read
      exact (live originRead lookup).1)
    (fun {_} shape {state _ values} _ evaluated bound => by
      rw [shape] at evaluated
      rw [params] at bound
      have lengths := evaluated.length_eq
      rcases values with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
        first | (simp [bindParams] at bound; done) | (simp at lengths; done) | skip
      have erased := EvalArg.erased_value evaluated.head
      simp only [bindParams] at bound
      obtain rfl := Option.some.inj bound
      intro address read
      change ((state.write tokenParam.fvarId _).write flagParam.fvarId _).read t = _
        at read
      rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ distinct, ← tokenName,
        CertiLean.Runtime.State.read_write, ite_eq_left rfl] at read
      cases read
      cases erased)
    value constructorIncludes setterIncludes
    objectSetHeader tagHeader setters littleEndian reuseSwitch reuseTarget flagType reference
    (by rw [Nat.add_sub_cancel]; exact reuseRoom) (fun holds _ _ => holds)
    (fun holds _ set => holds.keep set.keepsCounted) (fun holds => holds)
    (fun holds _ _ store => holds.keep store.keepsCounted)
    (fun holds _ store => holds.keep store.keepsCounted) (fun holds => holds)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) fits (by intros; trivial)
    (by intros; trivial)
    fun {bodyContinuation} callContinuation_eq {_ _ _ _} bodyLowering => by
      have bodyJoins : Direct.emitJoinPoints directContext reuseJoin.value = .ok [] := by
        rw [body]
        simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
      rw [bodyLowering.lowering.clightJoins_eq_nil bodyJoins, body, ← callContinuation_eq]
      exact
        CountedLocatedRecursiveWith.anchor
          (LocatedEntryRelation.countedReturnRecursive x ready
            (by rw [Nat.add_sub_cancel]; exact le))
          root

end CertiLeanTest.Heap.CountedJoin

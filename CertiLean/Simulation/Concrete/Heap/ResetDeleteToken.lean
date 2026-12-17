/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredReuse

/-!
# The deletion of the token inside the body of a `resetjp`

Lean's reset expansion can end an arm of the body of `jp resetjp t f := body` that does not reuse
the cell with `del t`. Both arms of the `isShared` switch reach the body: the fast arm with `t`
naming the reuse cell, the slow arm with `t` erased.

* `ResetReuseEntryHeldCells.deleteToken`: from the entry fact of the body
  (`ResetReuseEntryHeldCells`), when `t` reads the erased value after the slow arm, deleting the
  value of `t` reaches `ResetCellsFact` of the other owned locals with no pending field at the
  open cells of the enclosing blocks: after the fast arm by `ResetCellsFact.deleteObject`, after
  the slow arm because the deletion of the erased value keeps the state.
* `ResetReuseEntryHeldCells.deleteLive`: under the same fact, every heap object that `t` names is a
  counted constructor, the other premise of the counted `del` step.
* `LocatedEntryRelation.countedResetTokenDeleteRecursive`: the counted step of `del t; next` from
  the entry fact of a reset block with no enclosing open cell, to the covered fact of `next`;
  `countedResetTokenDeleteRecursiveWith`: the same step under one further entry premise that
  survives the source erasure and the free of a block of no live object.

It holds for every context, frame, list of owned locals and of field locals, list of indices,
size, token, flag, list of open cells and pair of states.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean

/-- **The deletion of the token.** From `ResetReuseEntryHeldCells context frame held masked indices
size token flag cells` at `state`, deleting the value `value` that `token` reads gives
`ResetCellsFact frame held cells []` at the later state, for every context, frame, pair of lists of
locals, list of indices, size, token, flag, list of open cells, value and pair of states, when
`token` reads the erased value whenever `flag` reads `1` (`erased`, the slow arm) and the reuse
cell that `token` names is not an open cell (`fresh`): after the fast arm the deletion frees the
exclusive reuse cell (`ResetCellsFact.deleteObject`); after the slow arm the deletion of the erased
value keeps the state (`DeleteObject.tagged`). -/
theorem ResetReuseEntryHeldCells.deleteToken {context : EmitC.Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    {value : CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (erased :
      state.read flag = some (.scalar (.uint8 1)) →
        state.read token = some CertiLean.Runtime.Value.erased)
    (fresh :
      ∀ cell, state.read token = some (.heap cell) → cell ∉ cells)
    (read : state.read token = some value)
    (delete : CertiLean.Runtime.DeleteObject value state later) :
    ResetCellsFact frame held cells [] later := by
  rcases holds with ⟨cell, _fields, _flagRead, fact, tokenRead, _⟩ | ⟨flagRead, fact, _⟩
  · obtain rfl : value = .heap cell := by
      rw [tokenRead] at read
      exact (Option.some.inj read).symm
    exact ResetCellsFact.deleteObject fact tokenRead delete (fresh cell tokenRead)
  · obtain rfl : value = .tagged 0 := by
      rw [erased flagRead] at read
      exact (Option.some.inj read).symm
    cases delete
    exact fact

/-- **The token names a counted constructor.** Under `ResetReuseEntryHeldCells context frame held
masked indices size token flag cells` at `state`, every heap object that `token` names is a counted
constructor (`DeleteLive`, the premise `live` of the counted `del` step), for every context, frame,
pair of lists of locals, list of indices, size, token, flag, list of open cells and state, when
`token` reads the erased value whenever `flag` reads `1` (`erased`): after the fast arm `token`
names the exclusive reuse cell (`ResetCellsFact.deleteLive`); after the slow arm it names no heap
object. -/
theorem ResetReuseEntryHeldCells.deleteLive {context : EmitC.Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (erased :
      state.read flag = some (.scalar (.uint8 1)) →
        state.read token = some CertiLean.Runtime.Value.erased) :
    CertiLean.Runtime.DeleteLive token state := by
  rcases holds with ⟨cell, _fields, _flagRead, fact, tokenRead, _⟩ | ⟨flagRead, _fact, _⟩
  · exact ResetCellsFact.deleteLive fact List.mem_cons_self tokenRead
  · intro address object found _lookup
    rw [erased flagRead] at found
    have same : CertiLean.Runtime.Value.tagged 0 = .heap address := Option.some.inj found
    cases same

section CountedDelete

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `LocatedEntryRelation.countedResetTokenDeleteRecursive` under one further entry premise
`extra` that survives the source erasure (`KeepsErase`, `extraErase`) and the free of a block of
no live object (`KeepsFree`, `extraFree`): the step is
`LocatedEntryRelation.countedDeleteRecursiveWith`. -/
theorem LocatedEntryRelation.countedResetTokenDeleteRecursiveWith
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
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {next : Code .impure} {headroom : Nat}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {keep : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (keepDelete :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        keep source → source.read token = some value →
          CertiLean.Runtime.DeleteObject value source later → keep later)
    (extraErase : KeepsErase extra)
    (extraFree : KeepsFree extra)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ later _ => CoveredFact frame held later ∧ keep later,
            extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.del token next) clightTail root
      (entryPremises :=
        [CountsReady headroom,
          fun _ state _ =>
            ResetReuseEntryHeldCells directContext frame held masked indices size token flag []
                state ∧ keep state ∧
              (state.read flag = some (.scalar (.uint8 1)) →
                state.read token = some CertiLean.Runtime.Value.erased),
          extra]) := by
  refine LocatedEntryRelation.countedDeleteRecursiveWith includes decrementRefinement
    checkedProgramInput header functionNames ?_ ?_ extraErase extraFree nextRecursive
  · intro _ holds
    exact holds.1.deleteLive holds.2.2
  · intro _ _ _ holds read delete
    exact ⟨ResetCellsFact.nil_iff.mp
        (holds.1.deleteToken holds.2.2 (fun _ _ member => nomatch member) read delete),
      keepDelete holds.2.1 read delete⟩

/-- **The counted deletion of the token of a reset block.** A direct deletion `del token; next` of
the token of a reset block with no enclosing open cell extends a counted simulation of `next` from
the covered fact `CoveredFact frame held` of the other owned locals (the fact of the bodies of the
covered joins route) and the kept fact `keep` to one of `del token; next` from the entry fact of the
block (`ResetReuseEntryHeldCells` at no open cell, `keep`, and the read of the erased token after
the slow arm), at every headroom, result relation, frame, lexical root and Clight tail, for every
list of owned locals, list of indices, size, token, flag and kept fact that a deletion of the
token's value keeps (`keepDelete`). It is `LocatedEntryRelation.countedDeleteRecursiveWith` with
`ResetReuseEntryHeldCells.deleteLive` and `ResetReuseEntryHeldCells.deleteToken`, whose cells fact
at no cell and no pending field is the covered fact (`ResetCellsFact.nil_iff`). -/
theorem LocatedEntryRelation.countedResetTokenDeleteRecursive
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
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {next : Code .impure} {headroom : Nat}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {keep : Runtime.State → Prop}
    (keepDelete :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        keep source → source.read token = some value →
          CertiLean.Runtime.DeleteObject value source later → keep later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom
        (fun later => CoveredFact frame held later ∧ keep later) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom
      (fun state =>
        ResetReuseEntryHeldCells directContext frame held masked indices size token flag []
          state ∧ keep state ∧
        (state.read flag = some (.scalar (.uint8 1)) →
          state.read token = some CertiLean.Runtime.Value.erased))
      (.del token next) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedResetTokenDeleteRecursiveWith includes decrementRefinement
      checkedProgramInput header functionNames keepDelete (by unfold KeepsErase; intros; trivial)
      (by unfold KeepsFree; intros; trivial) (LocatedRecursiveWith.withTrue_iff.mpr nextRecursive))

end CountedDelete

end CertiLean.CompCert.V318.Concrete.Runtime

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.ResetCallsCheck
import CertiLeanTest.Heap.CellEntry

/-!
# The call `let`s before a reuse switch, at the empty module

ONE EXAMPLE of the premises of
`CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetCallsRecursive`, at
the module `[]` with no signatures, at the certificate of `CertiLean.EndToEnd.FirstExport`, over
the closed calls of the modeled externs:

* `emptyModule_callImages`: every closed call is with total correctness of the closed calls
  (`Source.Model.prims_closeCallsAt_callImages`), the `images` premise.
* `emptyModule_around`: the closed calls keep the fast-arm fact beside a reuse cell at no
  signatures (`CallContract.around` of the contract of `CoveredCallRuns` and the frame law
  `Source.Model.prims_closeCallsAt_frameOut`), the `around` premise.
* `emptyModule_noCallLets`: with these premises and no call `let` (`ResetCallsReady.nil`), every
  counted simulation of the code after the `let`s at `ResetReuseEntryHeld` is one of the whole
  code. With no signatures, no call of the module is counted, so this is an instance of the
  premises only.
* `noCall_resetCallLets`: the call check that accepts no call (`CoveredCallsChecked.none`, the
  `calls` premise of `resetCallLets_sound`) takes no call `let` of the code `return x`.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Heap.CoveredResetCalls

/-- Every closed call of the module `[]` over the modeled externs is with total correctness of the closed
calls, for every arities of the partial applications. -/
theorem emptyModule_callImages (globals : GlobalInfo) :
    ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
      ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
      (Source.Model.prims.closeCallsAt globals []).call name values state finalState result →
        CertiLean.Runtime.CallImages (Source.Model.prims.closeCallsAt globals []).call 3 name
          values state finalState result :=
  fun _ _ _ _ _ run => Source.Model.prims_closeCallsAt_callImages globals [] 3 run

/-- The closed calls of the module `[]` keep the fast-arm fact beside a reuse cell at no
signatures, for every runtime interface and every arities of the partial applications. -/
theorem emptyModule_around (runtime : Interface) (globals : GlobalInfo) :
    CertiLean.Runtime.CallContractAround
      (signatureFlagsCosts (certified := EndToEnd.FirstExport.programCertificate)
        (program := EndToEnd.FirstExport.checked) (runtime := runtime) fun _ => none)
      (signatureObjects (certified := EndToEnd.FirstExport.programCertificate)
        (program := EndToEnd.FirstExport.checked) (runtime := runtime) fun _ => none)
      (Source.Model.prims.closeCallsAt globals []).call :=
  CertiLean.Runtime.CallContract.around
    (CertiLeanTest.Heap.CellEntry.emptyModule_closedCallRuns runtime globals).contract
    (Source.Model.prims_closeCallsAt_frameOut globals [])

/-- With no call `let`, at the empty module, every counted simulation of `inner` at
`ResetReuseEntryHeld` is one of the code with no `let` before it, for every runtime interface,
arities of the partial applications, context, lowered function, continuations, locals,
allocation, reserved blocks, memory, join environment, result, result relation, root, Clight
tail, frame, list of locals, list of indices, size, token, flag, code that is no `return` and
headroom with `1 + headroom < 2 ^ 31`. -/
theorem emptyModule_noCallLets (runtime : Interface) (globals : GlobalInfo)
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel EndToEnd.FirstExport.checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel EndToEnd.FirstExport.checked runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model (Source.Model.prims.closeCallsAt globals []))}
    {resultRelation :
      ExecResult (Runtime.model (Source.Model.prims.closeCallsAt globals [])) →
        ClightSemantics.State (clightModel EndToEnd.FirstExport.checked runtime) → Prop}
    {root : Option LexicalRoot} {clightTail : List Clight.Statement}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {inner : Code .impure} {headroom : Nat}
    (innerShape : ∀ resultId, inner ≠ .return resultId) (bounded : 1 + headroom < 2 ^ 31)
    (innerRecursive :
      CountedLocatedRecursiveWith EndToEnd.FirstExport.checked runtime
        (Source.Model.prims.closeCallsAt globals [])
        Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeld directContext frame held masked indices size token flag) inner root
        clightTail) :
    CountedLocatedRecursiveWith EndToEnd.FirstExport.checked runtime
      (Source.Model.prims.closeCallsAt globals [])
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + 0)
      (ResetReuseEntryHeld directContext frame held masked indices size token flag)
      (([] : List (LetDecl .impure)).foldr (fun declaration code => .let declaration code) inner)
      root clightTail :=
  LocatedEntryRelation.countedResetCallsRecursive
    (CertiLeanTest.Heap.CellEntry.emptyModule_closedCallRuns runtime globals)
    (emptyModule_callImages globals) (emptyModule_around runtime globals) innerShape .nil
    (fun _ member => nomatch member) bounded innerRecursive

/-- The call check that accepts no call takes no call `let` of the code `return x`:
`resetCallLets` returns no `let`, the owned locals and the code, for every list of owned locals
and local `x`. -/
theorem noCall_resetCallLets (held : List FVarId) (x : FVarId) :
    resetCallLets (fun _ _ => none) held (.return x) = ([], held, 0, .return x) := rfl

end CertiLeanTest.Heap.CoveredResetCalls

#print axioms CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.away
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.call
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.arguments
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.cellOut
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeld.call
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.ResetReuseEntryHeld.callWithReads
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldCallLetFactsRecursive
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetCallsRecursive
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedHeldReuseJoinCountedRecursive
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetEntryRecursive
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.JumpStructuralEnvironment.countedCoveredResetCallsJoinRecursive
#print axioms CertiLeanTest.Heap.CoveredResetCalls.emptyModule_callImages
#print axioms CertiLeanTest.Heap.CoveredResetCalls.emptyModule_around
#print axioms CertiLeanTest.Heap.CoveredResetCalls.emptyModule_noCallLets
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.resetCallLets_sound
#print axioms CertiLeanTest.Heap.CoveredResetCalls.noCall_resetCallLets
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.LocatedEntryRelation.countedResetBodyRecursive
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.resetBodyLets_sound

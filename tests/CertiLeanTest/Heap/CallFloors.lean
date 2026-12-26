/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Call.Floor
import CertiLeanTest.Heap.Run
import CertiLean.Simulation.Concrete.Heap.CalleesModule
import CertiLean.Source.Concrete.Heap.Ghost

section

/-!
# The counts after a counted call

`firstExport` (`CertiLeanTest.Heap.Run`) is a counted callee of the module
`[internalDeclaration]` whose parameter floor is at most 2 (`entryFloor`), so its calls lower the
counts of the caller by at most 1 (`CountedCallees.countsAtLeast_of_closedCall` at `bound := 1`).

* `queryState`: `callerState` with a caller local `q` bound to the pair at address 1, whose count
  is 2; `queryState_countsAtLeast`: `q` at floor 2 (`queryFloor`); `queryState_countsFit`: its
  objects have room for 15 more references.
* `pair_after_call`: after every closed call of `firstExport` on the pair from `queryState`, the
  caller is at `CountsAtLeast (fun y => queryFloor y - 1)`, so `q` names a single-threaded object
  of count at least 1.
* `query_call`, `pair_after_query_call`: the closed call of the run `callerExecution` from
  `queryState`, after which the pair has count 1: the bound is reached.
-/

namespace CertiLeanTest.Heap.CallFloor

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd.FirstExport
open CertiLeanTest.Heap.Run

/-- The caller local `q`. -/
def queryId : FVarId := { name := .mkSimple "q" }

/-- The floor 2 on `q` and 0 elsewhere. -/
def queryFloor (fvarId : FVarId) : Nat :=
  if fvarId.name = queryId.name then 2 else 0

/-- `callerState` with `q` bound to the pair at address 1. -/
def queryState : CertiLean.Runtime.State :=
  callerState.write queryId (.heap 1)

/-- `q` names the pair, whose count is 2, so `queryState` is at `CountsAtLeast queryFloor`. -/
theorem queryState_countsAtLeast : CountsAtLeast queryFloor queryState := by
  refine CountsAtLeast.write (fun fvarId address _ read => ?_) fun address _ argument => ?_
  · have unbound : callerState.read fvarId = none := rfl
    rw [unbound] at read
    cases read
  · cases argument
    exact ⟨sharedPair, 2, rfl, rfl, by unfold queryFloor; split <;> omega⟩

/-- The objects of `queryState` have room for 15 more references: `callerState` carries a
`HeapBoundary` at headroom 15 (`caller_boundary`). -/
theorem queryState_countsFit : CountsFit 15 queryState := by
  obtain ⟨_, _, boundary⟩ :=
    caller_boundary
      CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
  exact (CountsFit.of_countsReady boundary.counts).write _ _

/--
**The counts after a counted call.** After every closed call of `firstExport` on the pair from
`queryState`, in the module `[internalDeclaration]` over the primitives without primitive calls,
the caller is at `CountsAtLeast (fun y => queryFloor y - 1)`: `q` names a single-threaded object
of count at least 1.
-/
theorem pair_after_call (primitives : CertiLean.Runtime.Primitives)
    {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call :
      Source.closedCall
        (rt := CertiLean.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
        [internalDeclaration] (noCalls primitives).withConcreteReferenceEffects.call
        CertiLean.Source.Model.enter CertiLean.Source.Model.leave internalDeclaration.name
        [.heap 1] queryState finalState result) :
    CountsAtLeast (fun fvarId => queryFloor fvarId - 1) finalState := by
  refine (firstExport_countedCallees primitives).countsAtLeast_of_closedCall
    (counted := firstExportCounted (noCalls primitives)) (headroom := 0) rfl call
    (fun parameter _ => ?_) queryState_countsAtLeast ?_ ?_
  · show entryFloor parameter.fvarId ≤ 1 + 1
    unfold entryFloor
    split <;> omega
  · show ParametersAtLeast entryFloor queryState.heap
      [EndToEnd.parameter 1 (.num `p 1) EndToEnd.obj] [.heap 1]
    refine ⟨fun address _ argument => ?_, trivial⟩
    cases argument
    exact ⟨sharedPair, 2, rfl, rfl, by unfold entryFloor; split <;> omega⟩
  · show CountsFit (0 + 1) queryState
    exact queryState_countsFit.mono (by decide)

/-- The run `callerExecution` is a closed call of `firstExport` on the pair from `queryState`,
which returns to `queryState`'s locals with the heap of `releasedState`. -/
theorem query_call (primitives : CertiLean.Runtime.Primitives) :
    Source.closedCall
      (rt := CertiLean.Runtime.model (noCalls primitives).withConcreteReferenceEffects)
      [internalDeclaration] (noCalls primitives).withConcreteReferenceEffects.call
      CertiLean.Source.Model.enter CertiLean.Source.Model.leave internalDeclaration.name
      [.heap 1] queryState (CertiLean.Source.Model.leave queryState releasedState) (.heap 0) :=
  Source.closedCall_body (List.mem_singleton_self _) rfl rfl
    (Source.exec_mono (fun _ _ _ _ _ call => (call : False).elim)
      (callerExecution (noCalls primitives)))

/-- After the call `query_call`, `q` still reads the pair, whose count is 1 = `queryFloor q - 1`:
the bound of `pair_after_call` is reached. -/
theorem pair_after_query_call :
    (CertiLean.Source.Model.leave queryState releasedState).read queryId = some (.heap 1) ∧
      (CertiLean.Source.Model.leave queryState releasedState).heap 1 =
        some (sharedPair.withReferences (.singleThreaded 1)) ∧
      queryFloor queryId - 1 = 1 := by
  refine ⟨?_, ?_, by simp [queryFloor]⟩
  · simp [CertiLean.Source.Model.leave, queryState, CertiLean.Runtime.State.write,
      CertiLean.Runtime.State.read]
  · simp [CertiLean.Source.Model.leave, releasedState, CertiLean.Runtime.State.replaceObject,
      CertiLean.Runtime.Heap.insert]

end CertiLeanTest.Heap.CallFloor

end

section

/-!
# A decrement admitted by the floor an increment raised

`CountedRunReady` reads its floors as `CountsAtLeast`: a local `x` with `0 < floor x` names a
single-threaded object of count at least `floor x`. The `inc` constructor raises the floor of its
local by the increment (`CountsAtLeast.raiseFloor`), and `dec` needs `1 < floor x`.

`incDec_countedRunReady`: in the program and emitter context of `firstExport` (the recorded module
`CertiLeanExamples.FirstExport.Source`), the body `inc p n c; dec p; return p` is a counted run
at the floor `ownedFloor` (`p` owns one reference: its object is single-threaded of count at least
1), for every increment `0 < n ≤ LEAN_RC_INC_MAX` and check flag. Without the raise of the floor
by the `inc`, the `dec` of `p` would be rejected at this floor.

No recorded module has this body: Lean 4.35's default pipeline does not emit an increment of a
local followed by a decrement of the same local, and the recorded bodies with reference-count
instructions are `firstExport`, `dropExport` and `keepOpt` (no corpus entry records a body). So
the run is checked on the body alone, without a generated callee whose code it is, and
`lower_countedClightCallRun_heapBoundary` is not applied to it here (it is applied to
`firstExport` in `CertiLeanTest.Heap.Run`).
-/

namespace CertiLeanTest.Heap.Floor

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd.FirstExport

/-- The floor of an owned parameter `p`: its object is single-threaded of count at least 1. -/
def ownedFloor (fvarId : FVarId) : Nat :=
  if fvarId.name = (uniqFVarId 1).name then 1 else 0

/-- `p` is returned with the representation of the result of `firstExport`. -/
theorem p_returnReady :
    ReturnTypeReadiness.ReturnReady directContext internalDeclaration.type (uniqFVarId 1) :=
  ⟨_, _, rfl, rfl, rfl⟩

/-- After `inc p n c` with `0 < n`, the floor of `p` is `1 + n`, above 1. -/
theorem raised_shared {count : Nat} (positive : 0 < count) :
    1 < CountsAtLeast.raiseFloor ownedFloor (uniqFVarId 1) count (uniqFVarId 1) := by
  simp only [CountsAtLeast.raiseFloor, ownedFloor, and_self, ↓reduceIte,
    Nat.zero_lt_one]
  omega

/--
`inc p n c; dec p; return p` is a counted run from headroom `headroom + n` to `headroom` at the
floor `ownedFloor`, on every runtime that includes the reference-count layer and every primitive
set with the concrete reference effects, for every increment `0 < n ≤ LEAN_RC_INC_MAX` and check
flag: the increment raises the floor of `p` to `1 + n` and the decrement lowers it to `n`.
-/
theorem incDec_countedRunReady {clightRuntime : Concrete.Runtime.Interface}
    (includes : RefCountRuntimeLayer.Includes clightRuntime)
    (primitives : CertiLean.Runtime.Primitives) (headroom count : Nat) (check : Bool)
    (positive : 0 < count) (small : count ≤ 0x10000) :
    CountedRunReady programCertificate checked clightRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection
      primitives.withConcreteReferenceEffects directContext internalDeclaration.type headroom
      (headroom + count) ownedFloor
      (.inc (uniqFVarId 1) count check false
        (.dec (uniqFVarId 1) 1 false false none (.return (uniqFVarId 1)))) := by
  obtain ⟨ownership⟩ := ownershipHeader
  obtain ⟨ids, release, projection_eq⟩ := CertiLean.EndToEnd.DropExport.releaseHeader
  exact
    .inc includes ownership small
      (.dec (CertiLean.Runtime.withConcreteReferenceEffects_refines primitives) release
        projection_eq.symm (objectLayout_eq release) (raised_shared positive)
        (.return (uniqFVarId 1) p_returnReady (Nat.le_refl _)))

/-- The floor `ownedFloor` alone does not admit the decrement of `p`: `1 < ownedFloor p` fails, so
the `dec` of `p` needs the increment before it. -/
theorem not_shared : ¬ 1 < ownedFloor (uniqFVarId 1) := by
  simp [ownedFloor]

end CertiLeanTest.Heap.Floor

end

section

/-!
# A call-free counted callee as a counted module

`CountedCallees.countedModule` at the counted callees of `CertiLeanTest.Heap.Run`: the module
`[internalDeclaration]` over the primitives without primitive calls, with `firstExport` (cost 1,
floor `entryFloor`) as its counted callee at every name, is a `CountedModule` at the signature of
`firstExport` at every name.
-/

namespace CertiLeanTest.Heap.CalleesModule

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd.FirstExport
open CertiLeanTest.Heap.Run

/-- The module `[internalDeclaration]` over the primitives without primitive calls is a counted
module at the signature of `firstExport` at every name. -/
theorem firstExport_countedModule (primitives : CertiLean.Runtime.Primitives) :
    CountedModule (certified := programCertificate) (program := checked)
      (runtime := CertiLean.EndToEnd.dispatcher checked)
      Program.GeneratedMainInlineHeader.identifiers.projection
      (noCalls primitives).withConcreteReferenceEffects [internalDeclaration]
      (fun _ => some (firstExportCounted (noCalls primitives)).toSignature) :=
  (firstExport_countedCallees primitives).countedModule

#print axioms firstExport_countedModule

end CertiLeanTest.Heap.CalleesModule

end

section

/-!
# A counted run of `firstExport` as a run of its erasure

The body of `firstExport` is `let fst := p.0; inc fst; dec p; return fst`. It is count-erasable
(`firstExport_countErasable`). Its counted run `callerExecution` (`Heap/Run.lean`) from
`calleeEntry` returns the cell `.heap 0`; `firstExport_eraseRC` gives from it a run of the erased
body `let fst := p.0; return fst` in the same model from the same state that returns the cell.

The body is the one Lean's default pipeline produces for
`CertiLean.EndToEnd.FirstExport.firstExport` (`check_bridge` in
`CertiLeanExamples/FirstExport/Source.lean`). `certify` rejects it at its first reference-count
instruction ("inc _uniq.2 is not a let, a cases block on a byte or a return"); its projection is
accepted. `tests/CertiLeanTest/Heap/Run.lean` gives its counted run
(`firstExport_countedRunReady`) and its counted call from a mixed heap.
-/

namespace CertiLeanTest.Heap.Ghost

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime
open CertiLean.Simulation.Concrete.Heap
open CertiLean.EndToEnd.FirstExport
open CertiLeanTest.Heap.Run (calleeEntry releasedState callerExecution)

/-- The body of `firstExport` is a projection, an increment, a decrement and a return. -/
theorem firstExport_countErasable : CountErasable internalCode :=
  .oproj rfl (.inc (.dec (.ret _)))

/-- The erasure of the body of `firstExport` is `let fst := p.0; return fst`. -/
theorem firstExport_eraseRC_code :
    Source.eraseRC internalCode = .let (projectionDecl (.num `fst 2)) (.return (uniqFVarId 2)) := by
  simp [Source.eraseRC]

/--
For every primitive set with the concrete reference effects, the erased body of `firstExport`
returns the cell `.heap 0` from `calleeEntry`, in a state that agrees with `releasedState` up to
counts.
-/
theorem firstExport_eraseRC (primitives : Primitives) :
    ∃ erasedFinal,
      Exec (model primitives.withConcreteReferenceEffects) JoinEnv.empty calleeEntry
          (.let (projectionDecl (.num `fst 2)) (.return (uniqFVarId 2)))
          (.returned (.heap 0) erasedFinal) ∧
        releasedState.CountErasure erasedFinal := by
  have erased := firstExport_countErasable.eraseRC (callerExecution primitives)
  rwa [Source.eraseRCJoins_empty, firstExport_eraseRC_code] at erased

end CertiLeanTest.Heap.Ghost

end

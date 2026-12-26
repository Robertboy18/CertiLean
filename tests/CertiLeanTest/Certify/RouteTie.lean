/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.ReadyReleases
import CertiLean.Tactic.Certify.Route.Arrays
import CertiLean.Tactic.Certify.Route.Reached

/-!
# The tie of a counted body

Checks of `RouteTie`, the tie of the world, the source state and the memory that the simulation of a
counted body carries, one part for each kind of node:

* `everySwitch`: it holds with every switch on at one closed memory, whose heap has an object for
  each part, so no theorem about it is vacuous;
* `containerRelease`: it holds with every switch on at a closed memory with a counted array of a
  constructor object, a thunk and a reference, whose release frees every object of the heap, and it
  holds after the release;
* `unroundedByteArray`: a byte array of capacity 1 meets its conditions in the block of 25 bytes that
  `lean_alloc_sarray` asks for, whose size is no multiple of 8;
* `scalarHeapReady_laws`: `ScalarHeapReady`, its part for the reads of scalar fields, survives the
  count changes, a release, the setters of scalar fields, a jump and the allocation of a closure;
* the calls of each contract table refine under the counts and the tie;
* it keeps its laws beside a second tie that is asked only when a flag is set.
-/

namespace CertiLeanTest.Certify.RouteTie

open Lean (Name)
open Lean.Compiler.LCNF (Decl)
open CertiLean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd (dispatcherIds)
open CertiLean.Source.Model (intObject)
open CertiLean.Tactic.Certify.ArrayCall (StringsDefined arrayEntries)
open CertiLean.Tactic.Header

/-- The tie holds with every switch on, with the state relation and the counts, at a heap with a
string, a constructor object with a `size_t` field and a scalar byte, a closure that holds it, a big
number, an array, a forced thunk and a byte array. -/
theorem everySwitch :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation : BlockAllocation)
      (state : CertiLean.Runtime.State) (memory : Memory.State),
      ghost.Framed ∧ ghost.headed.Route entry ∧
      TieReady dispatcherIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true⟩ : RouteNeeds) code True ghost.headed entry) allocation
        state memory ∧
      state.heap 0 = some (.initialString "Lean") ∧
      state.heap 1 = some ⟨⟨.singleThreaded 1, 1, 2⟩, .constructor [.heap 0, .tagged 5] [7] [9]⟩ ∧
      state.heap 2 = some (.initialClosure `function 2 [.heap 1]) ∧
      state.heap 3 = some (intObject (2 ^ 64)) ∧
      state.heap 4 = some ⟨⟨.uncounted, 246, 0⟩, .array 1 1 [.tagged 5]⟩ ∧
      state.heap 5 = some ⟨⟨.uncounted, 251, 0⟩, .thunk (some (.tagged 5)) none⟩ ∧
      state.heap 6 = some ⟨⟨.uncounted, 248, 1⟩, .scalarArray 1 2 2 [1, 2]⟩ :=
  RouteTie.exists_every_kind dispatcherIds

/-- The tie holds with every switch on at a heap with a counted array of a constructor object that
holds a string, a forced thunk and a reference. The source release of the array empties the heap,
and it is a cold release of the block of the array, after which the tie holds again. -/
theorem containerRelease :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation : BlockAllocation)
      (state later : CertiLean.Runtime.State) (memory finalMemory : Memory.State),
      ghost.Framed ∧ ghost.headed.Route entry ∧
      TieReady dispatcherIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true⟩ : RouteNeeds) code True ghost.headed entry) allocation
        state memory ∧
      state.heap 0 = some (.initialString "Lean") ∧
      state.heap 1 = some ⟨⟨.singleThreaded 1, 1, 1⟩, .constructor [.heap 0] [] []⟩ ∧
      state.heap 2 = some ⟨⟨.singleThreaded 1, 251, 0⟩, .thunk (some (.tagged 5)) none⟩ ∧
      state.heap 3 = some ⟨⟨.singleThreaded 1, 253, 0⟩, .ref (some (.tagged 5))⟩ ∧
      state.heap 4 = some ⟨⟨.singleThreaded 1, 246, 0⟩, .array 3 3 [.heap 1, .heap 2, .heap 3]⟩ ∧
      CertiLean.Runtime.SynchronousRelease [.heap 4] state [] later ∧
      (∀ address, later.heap address = none) ∧
      RefCountRuntimeLayer.ColdRelease memory (allocation.embedding 4) finalMemory ∧
      TieReady dispatcherIds
        (RouteTie (⟨true, true, true, true, true, true, true, true, false, true, true⟩ : RouteNeeds) code True ghost.headed entry) allocation
        later finalMemory :=
  RouteTie.exists_containerRelease dispatcherIds

/-- The memory with a byte array that holds the byte 7 at its only block, with the capacity 1: the
`24 + 1 * 1` bytes that `lean_alloc_sarray` asks `malloc` for, and the count 0 that
`lean_mark_persistent` leaves. -/
def unroundedMemory : Memory.State :=
  Option.getD
    (do
      let allocated ← Memory.empty.malloc 25
      let counted ← allocated.store .int32 .one 0 (.int 0)
      let headed ← counted.store .int32 .one 4 (.int (setHeaderTagOther 0 248 1))
      let sized ← headed.store .int64 .one 8 (.long 1)
      let bounded ← sized.store .int64 .one 16 (.long 1)
      bounded.store .int8Unsigned .one 24 (.int 7))
    Memory.empty

/-- `unroundedMemory` holds the count, the header word, the size, the capacity and the byte. -/
theorem unroundedMemory_objectBlock :
    ObjectBlock 0 (setHeaderTagOther 0 LeanHeader.constants.scalarArrayTag 1) [1, 1] [7]
      unroundedMemory .one where
  valid := by unfold Memory.State.validBlock; decide
  count := by unfold DecRef.CountAt; decide
  headerRead := by decide
  contents :=
    { usizeRead := fun index _ field => by
        match index with
        | 0 | 1 => cases field; decide
      scalarRead := fun index _ field => by
        match index with
        | 0 => cases field; decide }
  countWritable := by decide
  writable := by decide

/-- **A byte array in a block of 25 bytes meets the conditions of the tie**: `ObjectBlock` says
nothing of the size of the block, which the runtime does not round for a scalar array. -/
theorem unroundedByteArray (need : RouteNeeds) (code : Name → Value) (strings : Prop)
    (ghost : MpzGhost) (allocation : BlockAllocation) :
    RouteTie.Fresh need code strings ghost allocation
      ⟨⟨.uncounted, 248, 1⟩, .scalarArray 1 1 1 [7]⟩ unroundedMemory .one :=
  .byteArray (bytes := [7]) rfl rfl (by decide) unroundedMemory_objectBlock

/-- The scalar areas of the heap survive each node of a counted body, the setters of scalar and
`size_t` fields included. -/
theorem scalarHeapReady_laws (code : Name → Value) :
    KeepsIncrementZero ScalarHeapReady ∧ KeepsDecrement ScalarHeapReady ∧
      KeepsRelease ScalarHeapReady ∧ KeepsErase ScalarHeapReady ∧ KeepsFree ScalarHeapReady ∧
      KeepsJumpUp ScalarHeapReady ∧ KeepsPreserveTarget ScalarHeapReady ∧
      KeepsLetAssign ScalarHeapReady ∧ KeepsScalarStoreExtend ScalarHeapReady ∧
      KeepsClosureAllocation code ScalarHeapReady :=
  have keeps := ScalarHeapReady.keepsRouteStep (projectionIds := dispatcherIds) (code := code)
  ⟨keeps.increment, keeps.decrement, keeps.release, keeps.erase, keeps.free, keeps.jump,
    keeps.preserveTarget, keeps.letAssign, keeps.scalarStore, keeps.closure⟩

variable {need : RouteNeeds} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {entry : BlockAllocation} {projectionIds : ProjectionHeaderClight.Identifiers}

/-! ## Beside a second tie -/

/-- The tie and a tie that is asked only when a flag is set have the laws of the route together. -/
example (framed : ghost.Framed) (off : need.scalars = false) {flag : Bool}
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : flag = true → RouteKeeps projectionIds code other) :
    RouteKeeps projectionIds code fun allocation state memory =>
      RouteTie need code strings ghost entry allocation state memory ∧
        (flag = true → other allocation state memory) :=
  (RouteTie.keeps framed off).and (.flagged laws)

/-- With the reads of scalar fields they survive every step of the route together. -/
example (framed : ghost.Framed) {flag : Bool}
    {other : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : flag = true → RouteKeeps projectionIds code other) :
    KeepsRouteStep need.scalars projectionIds code fun allocation state memory =>
      RouteTie need code strings ghost entry allocation state memory ∧
        (flag = true → other allocation state memory) :=
  (RouteTie.step (need := need) framed).and (.flagged fun on => (laws on).step)

/-! ## The contract tables -/

section Tables

variable {program : CheckedProgram} {runtime : Runtime.Interface} {directContext : Direct.Context}
  {caller : Clight.Function} {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
  {R : Source.CallRel (CertiLean.Runtime.model primitives)}

/-- The exported `Nat` functions. -/
example (framed : ghost.Framed) [ghost.headed.Route entry]
    (includes : ContractLayer.IncludesOf Contract.NatCall.family.entries runtime ghost.headed)
    (defines :
      ∀ (op : Source.Model.NatCallOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            ∃ parameterTypes resultType convention,
              fundef = .external (Contract.NatCall.family.entry op).external parameterTypes
                resultType convention)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withNatCalls.call Source.Model.enter Source.Model.leave name arguments state
          finalState result) :
    NatCallsRefineAt (WithCounts 0 (RouteTie need code strings ghost.headed entry)) program runtime
      projectionIds P primitives directContext caller R :=
  NatExternal.natCallsRefineAt ((RouteTie.tableKeeps framed).callInvariant projectionIds)
    includes defines closed

/-- The exact quotients of `Nat` and `Int`, in every program that contains the C file `unit`. -/
example {unit : CheckedProgram} (contains : program.input.Contains unit.input)
    (framed : ghost.Framed) [ghost.headed.Route entry] (slices : DivExact.Slices unit)
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost.headed)
    (natContracts :
      ContractLayer.IncludesOf Contract.NatDivExact.family.entries runtime ghost.headed)
    (intContracts : ContractLayer.IncludesOf Contract.IntDivExact.callEntries runtime ghost.headed)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable Source.Model.ExactOp.table).call Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    TableCallsRefineAt Source.Model.ExactOp.table
      (WithCounts 0 (RouteTie need code strings ghost.headed entry)) program runtime projectionIds P
      primitives directContext caller R (definitions := unit.input.definitions) :=
  (RouteTie.tableKeeps framed).exactCallsRefineAt contains slices isScalar layer natContracts
    intContracts (fun _ _ _ _ _ => id) closed

/-- Every operation of the `Array` table on arrays with any number of references, with the switches
`drops`, `arrays` and `writes`. -/
example (framed : ghost.Framed)
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (writes : ContractLayer.IncludesOf Contract.arrayWriteEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable Source.Model.ArrayOp.countedTable).call Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    TableCallsRefineAt Source.Model.ArrayOp.countedTable
      (WithCounts 0 (RouteTie { need with drops := true, arrays := true, writes := true } code
        (StringsDefined program) ghost.headed entry)) program runtime projectionIds P primitives
      directContext caller R :=
  RouteTie.arrayCallsRefineAt framed includes (fun _ => writes) defines
    (fun op off =>
      Bool.noConfusion (off.symm.trans (RouteNeeds.hasArrayCall_eq_true rfl rfl rfl op))) id closed

/-- The reads of byte arrays, with the switch `bytes`. -/
example (on : need.bytes = true)
    (includes :
      ∀ (op : Source.Model.ByteArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            ContractLayer.IncludesOf [Tactic.Certify.ByteArrayCall.entry op] runtime ghost)
    (defines :
      ∀ (op : Source.Model.ByteArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            fundef = Tactic.Certify.ByteArrayCall.callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable Source.Model.ByteArrayOp.table).call Source.Model.enter
          Source.Model.leave name arguments state finalState result) :
    TableCallsRefineAt Source.Model.ByteArrayOp.table
      (WithCounts 0 (RouteTie need code strings ghost entry)) program runtime projectionIds P
      primitives directContext caller R :=
  Tactic.Certify.ByteArrayCall.byteArrayCallsRefineAt (fun held => held.2.byteArrays on) includes
    defines (fun _ _ _ _ _ => id) closed

end Tables

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms everySwitch containerRelease unroundedByteArray scalarHeapReady_laws

end CertiLeanTest.Certify.RouteTie

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.RouteReached

/-!
# The tie of a counted body

Checks of `RouteTie`, the tie of the world, the source state and the memory that the simulation of a
counted body carries, one part for each kind of node:

* `everySwitch`: it holds with every switch on at one closed memory, whose heap has an object for
  each part, so no theorem about it is vacuous;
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
open CertiLean.Tactic.Certify.ArrayCall (StringsDefined arrayEntries definesOps readOp)
open CertiLean.Tactic.Header

/-- The tie holds with every switch on, with the state relation and the counts, at a heap with a
string, a constructor object with a `size_t` field and a scalar byte, a closure that holds it, a big
number, an array, a forced thunk and a byte array. -/
theorem everySwitch :
    ∃ (code : Name → Value) (ghost : MpzGhost) (entry allocation : BlockAllocation)
      (state : CertiLean.Runtime.State) (memory : Memory.State),
      ghost.Framed ∧ ghost.headed.Route entry ∧
      TieReady dispatcherIds
        (RouteTie ⟨true, true, true, true, true, true⟩ code True ghost.headed entry) allocation
        state memory ∧
      state.heap 0 = some (.initialString "Lean") ∧
      state.heap 1 = some ⟨⟨.singleThreaded 1, 1, 2⟩, .constructor [.heap 0, .tagged 5] [7] [9]⟩ ∧
      state.heap 2 = some (.initialClosure `function 2 [.heap 1]) ∧
      state.heap 3 = some (intObject (2 ^ 64)) ∧
      state.heap 4 = some ⟨⟨.uncounted, 246, 0⟩, .array 1 1 [.tagged 5]⟩ ∧
      state.heap 5 = some ⟨⟨.uncounted, 251, 0⟩, .thunk (some (.tagged 5)) none⟩ ∧
      state.heap 6 = some ⟨⟨.uncounted, 248, 1⟩, .scalarArray 1 2 2 [1, 2]⟩ :=
  RouteTie.exists_every_kind dispatcherIds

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
  (RouteTie.step framed).and (.flagged fun on => (laws on).step)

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
  NatExternal.natCallsRefineAtWith ((RouteTie.tableKeeps framed).callInvariant projectionIds)
    includes defines closed

/-- The exact quotients of `Nat` and `Int`. -/
example (framed : ghost.Framed) [ghost.headed.Route entry] (slices : DivExact.Slices program)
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
      primitives directContext caller R :=
  (RouteTie.tableKeeps framed).exactCallsRefineAt slices isScalar layer natContracts intContracts
    (fun _ _ _ _ _ => id) closed

/-- The reads of arrays, strings and thunks, with the switch `arrays`. -/
example (framed : ghost.Framed) (on : need.arrays = true)
    (includes : ContractLayer.IncludesOf arrayEntries runtime ghost)
    (defines :
      ∀ (op : Source.Model.ArrayOp) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier op.symbol = some identifier →
          (identifier, .function fundef) ∈ program.input.definitions →
            fundef = Tactic.Certify.ArrayCall.callee op)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments state
          finalState result)
    (changes : definesOps (fun op => !readOp op) program = false) :
    TableCallsRefineAt Source.Model.ArrayOp.table
      (WithCounts 0 (RouteTie need code (StringsDefined program) ghost entry)) program runtime
      projectionIds P primitives directContext caller R :=
  Tactic.Certify.ArrayCall.ReadTie.tableCallsRefineAt_of_gives
    (RouteTie.step (projectionIds := projectionIds) framed).increment
    (fun _ _ _ tied => tied.reads on) includes defines closed changes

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

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms everySwitch scalarHeapReady_laws

end CertiLeanTest.Certify.RouteTie

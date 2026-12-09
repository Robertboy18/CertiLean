/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Simulation.Concrete.Closure.Application
import LeanCodegen.EndToEnd.Dispatcher
import LeanCodegenTest.Header.NatAddSmall

/-!
# A closure callee that runs: `lean_nat_add` on small naturals

The satisfiability instance of `CalleesRun`, the callee premise of `exists_sharedCall`,
`exists_exclusiveCall` and `countedApplicationsRefine`, at the checked program `testProgram` of
`NatAddSmall` and the runtime `natAddRuntime` (`lean_is_scalar` over the interface without
external calls):

* `natAddCall`: the source calls of `Nat.add` on two tagged naturals whose sum is below `2 ^ 63`,
  from every state back to the same state, with the tagged sum.
* `natAdd_symbol` and `natAdd_findFunction`: `lean_nat_add` has a symbol in `testProgram`, and the
  pointer to its block finds the Clight1 `lean_nat_add`.
* `natAdd_calleesRun`: for every projection identifiers and every code map that sends `Nat.add`
  to that pointer, `CalleesRun` holds for `natAddCall` (by `CountedStoppedCallRun.of_computes`
  and `NatAddSmall.natAdd_computes`).
* `natAdd_applicationsRefine`: so `countedApplicationsRefine` gives `CountedApplicationsRefine`
  of `MatchedApplyClosure natAddCall` at headroom 0 in
  `ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime`.
* `natAddApplication`: that class is not empty: applying the closure `pap Nat.add 3` at address 0,
  whose count is 1, to the tagged `5` is an exclusive application in it, with result the tagged `8`.
* `natAddSharedApplication`: the same closure with count 2, applied to the tagged `5`, is a shared
  application in it: its count goes back to 1 and the object stays in the heap.

One program and one callee; the theorems instantiated hold for every program.
-/

namespace LeanCodegenTest.Header.ApplyCallees

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.EmitC
open LeanCodegen.EmitC.GeneratedMain
open LeanCodegenTest.Header.NatAddSmall
open LeanCodegen.EmitC.NatAddClight (clight1NatAddFunction)

/-- The runtime of the instance: `lean_is_scalar` over the interface without external calls. -/
abbrev natAddRuntime : Interface := IsScalarRuntimeLayer.extend Interface.empty

/-- The Clight1 `lean_nat_add` of `testProgram`. -/
abbrev natAddFunction : Clight.Function :=
  clight1NatAddFunction (InlineHeaderClight.objectPointerType headerIds) ids

/-- The source calls of `Nat.add` on the tagged `a` and `b` with `a + b < 2 ^ 63`: from every state
back to the same state, with the tagged `a + b`. -/
def natAddCall (name : Name) (arguments : List LeanCodegen.Runtime.Value)
    (state finalState : LeanCodegen.Runtime.State) (result : LeanCodegen.Runtime.Value) : Prop :=
  name = ``Nat.add ∧ finalState = state ∧
    ∃ a b, a + b < 2 ^ 63 ∧ arguments = [.tagged a, .tagged b] ∧ result = .tagged (a + b)

private theorem definitionNamesNodup : (testProgram.input.definitions.map Prod.fst).Nodup := by
  decide

private theorem natAdd_mem :
    (natAddId, Clight.GlobDef.function (.internal natAddFunction)) ∈
      testProgram.input.definitions :=
  .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

/-- `lean_nat_add` has a symbol in `testProgram`. -/
theorem natAdd_symbol :
    ∃ functionBlock,
      (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock := by
  obtain ⟨resolvedBlock, resolvedSymbol, -⟩ :=
    Global.ofDefinitions_member_resolution testProgram.input.publicNames
      testProgram.input.definitions definitionNamesNodup natAddId _ natAdd_mem
  exact ⟨resolvedBlock, resolvedSymbol⟩

/-- The pointer to the block of the symbol of `lean_nat_add` finds the Clight1 `lean_nat_add`. -/
theorem natAdd_findFunction {functionBlock : Block}
    (symbol : (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock) :
    (clightModel testProgram natAddRuntime).findFunction (.pointer functionBlock Offset.zero) =
      some (.internal natAddFunction) := by
  obtain ⟨resolvedBlock, resolvedSymbol, definition⟩ :=
    Global.ofDefinitions_member_resolution testProgram.input.publicNames
      testProgram.input.definitions definitionNamesNodup natAddId _ natAdd_mem
  have block_eq : resolvedBlock = functionBlock :=
    Option.some.inj (resolvedSymbol.symm.trans symbol)
  subst block_eq
  have definition' :
      (Global.ofProgram testProgram.input).findDefinition resolvedBlock =
        some (.function (.internal natAddFunction)) := definition
  show (Global.ofProgram testProgram.input).findFunction (.pointer resolvedBlock Offset.zero) = _
  simp [Global.Environment.findFunction, Global.Environment.findFunctionPointer, definition']

/-- **The satisfiability instance of `CalleesRun`.** For every projection identifiers and every
code map `code` that sends `Nat.add` to the pointer to the block of `lean_nat_add`, every source
call of `natAddCall` is the counted run at headroom 0 of the Clight1 `lean_nat_add`, whose type is
the callee type of `lean_apply_2`. -/
theorem natAdd_calleesRun (projectionIds : ProjectionHeaderClight.Identifiers)
    {code : Name → Value} {functionBlock : Block}
    (symbol : (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock)
    (codePointer : code ``Nat.add = .pointer functionBlock Offset.zero) :
    CalleesRun testProgram natAddRuntime projectionIds code natAddCall := by
  rintro name arguments state finalState result ⟨rfl, rfl, a, b, small, rfl, rfl⟩
  have bound : LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64 = 2 ^ 63 := by
    decide
  refine ⟨natAddFunction, by rw [codePointer]; exact natAdd_findFunction symbol, ?_, ?_⟩
  · show ClightSemantics.functionType natAddFunction =
      ClosureApplicationRuntimeLayer.calleeFunctionType 2
    first | rfl | decide
  refine CountedStoppedCallRun.of_computes (fun _ _ _ _ _ _ _ => rfl) ?_
  intro allocation argumentValues related
  cases related with
  | cons first rest =>
    cases rest with
    | cons second rest =>
      cases rest with
      | nil =>
        obtain ⟨firstRepresentation, -⟩ := first
        obtain ⟨secondRepresentation, -⟩ := second
        cases firstRepresentation
        cases secondRepresentation
        exact ⟨_, natAdd_computes Interface.empty small,
          fun _ => ⟨.tagged _ (by rw [bound]; exact small), trivial⟩⟩

/-- **`countedApplicationsRefine` at a real callee.** For the same code maps, the matched
saturating applications of closures of `Nat.add` refine to the external call of `lean_apply_n`
in `ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime`, at headroom 0. -/
theorem natAdd_applicationsRefine (projectionIds : ProjectionHeaderClight.Identifiers)
    {code : Name → Value} {functionBlock : Block}
    (symbol : (clightModel testProgram natAddRuntime).findSymbol natAddId = some functionBlock)
    (codePointer : code ``Nat.add = .pointer functionBlock Offset.zero) :
    CountedApplicationsRefine (ClosureApplicationRuntimeLayer.extend testProgram natAddRuntime)
      projectionIds code (MatchedApplyClosure natAddCall) 0 :=
  countedApplicationsRefine (natAdd_calleesRun projectionIds symbol codePointer)
    (by rintro _ _ _ _ _ ⟨-, rfl, -⟩ _; rfl)

/-- The source state holding the closure `pap Nat.add 3` at address 0, with count 1, and the
closure value. -/
def closureAllocation : LeanCodegen.Runtime.State × LeanCodegen.Runtime.Value :=
  LeanCodegen.Runtime.State.empty.allocateClosure ``Nat.add 2 [.tagged 3]

/-- **The matched class is not empty.** Applying the closure `pap Nat.add 3` to the tagged `5` is
an exclusive saturating application of `natAddCall` whose callee leaves the closure in place,
with result the tagged `8`. -/
theorem natAddApplication :
    MatchedApplyClosure natAddCall closureAllocation.2 [.tagged 5] closureAllocation.1
      (closureAllocation.1.eraseObject 0) (.tagged 8) :=
  .inl ⟨⟨0, _, ``Nat.add, [.tagged 3], closureAllocation.1, rfl,
    LeanCodegen.Runtime.State.allocateClosure_lookup _ _ _ _, rfl, rfl, by decide, by decide,
    ⟨rfl, rfl, 3, 5, by decide, rfl, rfl⟩, rfl⟩,
    by rintro _ _ _ _ _ - ⟨-, rfl, -⟩; rfl⟩

/-- The closure `pap Nat.add 3` at address 0 with count 2. -/
abbrev sharedClosure : LeanCodegen.Runtime.HeapObject :=
  (LeanCodegen.Runtime.HeapObject.initialClosure ``Nat.add 2 [.tagged 3]).withReferences
    (.singleThreaded 2)

/-- The source state of `closureAllocation` with the closure count raised to 2. -/
abbrev sharedState : LeanCodegen.Runtime.State :=
  { closureAllocation.1 with heap := closureAllocation.1.heap.insert 0 sharedClosure }

/-- **The shared branch of the matched class is not empty.** Applying the closure of `sharedState`
to the tagged `5` is a shared saturating application of `natAddCall`, with result the tagged `8`,
after which the closure, with count 1 again, is still in the heap. -/
theorem natAddSharedApplication :
    MatchedApplyClosure natAddCall (.heap 0) [.tagged 5] sharedState
      (sharedState.replaceObject 0 (sharedClosure.withReferences (.singleThreaded 1)))
      (.tagged 8) := by
  have lookup : sharedState.heap 0 = some sharedClosure :=
    LeanCodegen.Runtime.Heap.insert_self closureAllocation.1.heap 0 sharedClosure
  refine .inr ⟨⟨0, sharedClosure, ``Nat.add, [.tagged 3], sharedState, sharedState, rfl, lookup,
    ?_, rfl, by decide, by decide, .cons (.taggedChecked 3 1 _) (.nil _),
    ⟨rfl, rfl, 3, 5, by decide, rfl, rfl⟩,
    .genericHeap rfl (.tail (.nonfinal lookup rfl) (.refl _ _))⟩, ?_⟩
  · intro equal
    injection equal with equal
    omega
  · intro address closure_eq
    cases closure_eq
    simp only [LeanCodegen.Runtime.State.replaceObject, LeanCodegen.Runtime.Heap.insert_self,
      Option.isSome_some]

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms natAdd_symbol natAdd_findFunction natAdd_calleesRun natAdd_applicationsRefine
  natAddApplication natAddSharedApplication

end LeanCodegenTest.Header.ApplyCallees

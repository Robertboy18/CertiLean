/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.CheckContract
import CertiLean.Runtime.Contract.CalleeTable

/-!
# A certified contract callee as a call target

`sameInt`, a call of `Int.decEq` (the inline `lean_int_dec_eq` of `lean.h`), is certified on the
contract route of a single declaration: `sameInt.certified.refines` is its
`EndToEnd.ContractCallRefines`, which is `EndToEnd.ContractModuleCallRefinesTied` at the module
`[sameInt.certified.declaration]`, the dispatcher of its program and the dispatcher's projection
identifiers by definition. `sameInt_callsRefineAt` applies
`EndToEnd.ContractModuleCallRefinesTied.callsRefineAt` to it: the calls of `sameInt` that run its
body refine under the invariant of the contract route, at every entry world and heap, for a caller
module with no declaration named `sameInt` (here the empty one). `sameInt_tableRefineAt` applies
`EndToEnd.CalleeRow.callsRefineAt` to the table of the one row of `sameInt`: the calls of the table
refine at its function map. `sameInt_primitivesRefineAt` applies
`EndToEnd.CalleeRow.callsRefineAt_or` to the primitive calls of the model joined with that table.
`plus`, a call of `Nat.add`, is certified on the contract route with the Nat arithmetic of
`lean.h`, whose runtime depends on the ghost (`EndToEnd.NatArithCallRefines`);
`plus_tableRefineAt` applies `EndToEnd.CalleeRow.callsRefineAt` to its one-row table at that
runtime. Each is one example, an instance of a theorem for all programs.
-/

namespace CertiLean.Tactic.ContractCalleeTests

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

/-- Whether two integers are equal, in a function of its own: a call of `Int.decEq`. -/
@[noinline] def sameInt (a b : Int) : Bool := decide (a = b)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
check_contract sameInt

/-- The calls of `sameInt` that run its body refine at the function map that sends `sameInt` to
its Clight function, under `MpzTied` in the contract runtime of its program, at every entry world
`entry` and entry heap `entryHeap`. -/
theorem sameInt_callsRefineAt (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) sameInt.certified.program
      (contractRuntime sameInt.certified.program entry entryHeap) dispatcherIds []
      (fun name => if name = sameInt.certified.declaration.name then some sameInt.certified.function
        else none)
      (calleeCalls [sameInt.certified.declaration] sameInt.certified.declaration
        sameInt.certified.code) :=
  ContractModuleCallRefinesTied.callsRefineAt
    (runtime := dispatcher sameInt.certified.program) (projectionIds := dispatcherIds)
    (Q := [sameInt.certified.declaration]) sameInt.certified.refines
    (fun _ member => absurd member List.not_mem_nil) entry entryHeap

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sameInt_callsRefineAt

/-- The calls of the table of the one row of `sameInt` refine at the function map of the table,
under `MpzTied` in the contract runtime of its program, at every entry world `entry` and entry
heap `entryHeap`. -/
theorem sameInt_tableRefineAt (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) sameInt.certified.program
      (contractRuntime sameInt.certified.program entry entryHeap) dispatcherIds []
      (CalleeRow.functions [⟨sameInt.certified.declaration, sameInt.certified.code,
        sameInt.certified.function⟩])
      (CalleeRow.calls [sameInt.certified.declaration] [⟨sameInt.certified.declaration,
        sameInt.certified.code, sameInt.certified.function⟩]) :=
  CalleeRow.callsRefineAt (base := fun _ => dispatcher sameInt.certified.program)
    (projectionIds := dispatcherIds)
    (fun _ member => by
      rcases List.mem_singleton.1 member with rfl
      exact sameInt.certified.refines)
    (fun _ _ _ member => absurd member List.not_mem_nil) entry entryHeap

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sameInt_tableRefineAt

/-- The primitive calls of the model joined with the calls of the table of the one row of
`sameInt` refine at the function map of the table, under `MpzTied` in the contract runtime of its
program: the primitive calls name no row, since `sameInt` is no primitive. -/
theorem sameInt_primitivesRefineAt (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) sameInt.certified.program
      (contractRuntime sameInt.certified.program entry entryHeap) dispatcherIds []
      (fun name => (none : Option CertiLean.CompCert.V318.Clight.Function).or
        (CalleeRow.functions [⟨sameInt.certified.declaration, sameInt.certified.code,
          sameInt.certified.function⟩] name))
      (fun name arguments state finalState result =>
        Source.Model.prims.call name arguments state finalState result ∨
          CalleeRow.calls [sameInt.certified.declaration] [⟨sameInt.certified.declaration,
            sameInt.certified.code, sameInt.certified.function⟩] name arguments state finalState
            result) :=
  CalleeRow.callsRefineAt_or (base := fun _ => dispatcher sameInt.certified.program)
    (projectionIds := dispatcherIds) (functions := fun _ => none)
    (fun _ _ _ _ _ _ _ mapped => nomatch mapped)
    (fun _ member => by
      rcases List.mem_singleton.1 member with rfl
      exact sameInt.certified.refines)
    (fun _ _ _ member => absurd member List.not_mem_nil)
    (fun name _ _ _ _ call => by
      have primitive := Source.Model.Prim.mem_primNames call
      cases named : (sameInt.certified.declaration.name == name)
      · simp [CalleeRow.find, List.find?, named]
      · exact absurd ((beq_iff_eq.1 named) ▸ primitive) sameInt.certified.ready.notExtern)
    (fun _ _ => rfl)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sameInt_primitivesRefineAt

/-- The sum of two naturals in a function of its own: a call of `Nat.add`. -/
@[noinline] def plus (x y : Nat) : Nat := x + y

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean plus

/-- The calls of the table of the one row of `plus` refine at the function map of the table,
under `MpzTied` in the runtime of the Nat arithmetic contracts of its program, at every entry
world `entry` and entry heap `entryHeap`. -/
theorem plus_tableRefineAt (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) plus.certified.program
      (ContractLayer.extend
        (CertiLean.Tactic.Header.NatArithRun.extend (dispatcher plus.certified.program)
          (MpzGhost.withWord entry entryHeap)) (MpzGhost.withWord entry entryHeap))
      dispatcherIds []
      (CalleeRow.functions [⟨plus.certified.declaration, plus.certified.code,
        plus.certified.function⟩])
      (CalleeRow.calls [plus.certified.declaration] [⟨plus.certified.declaration,
        plus.certified.code, plus.certified.function⟩]) :=
  CalleeRow.callsRefineAt
    (base := CertiLean.Tactic.Header.NatArithRun.extend (dispatcher plus.certified.program))
    (projectionIds := dispatcherIds)
    (fun _ member => by
      rcases List.mem_singleton.1 member with rfl
      exact plus.certified.refines)
    (fun _ _ _ member => absurd member List.not_mem_nil) entry entryHeap

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms plus_tableRefineAt

end CertiLean.Tactic.ContractCalleeTests

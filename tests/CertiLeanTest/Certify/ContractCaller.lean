/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Contract.Callee.Caller
import CertiLean.Contract.Callee.Profile
import CertiLeanTest.Certify.ContractCallee
import CertiLean.Simulation.Concrete.Heap.Counted.ExternalUnion

/-!
# The callers of a table of contract callees

At the table of the one row of the certified contract callee `sameInt`:
`sameInt_rowCallResultTyped` applies `EndToEnd.CalleeRow.rowCall_resultTyped` (the premise
`resultTyped` of the body constructor `rowCall`) over the primitives of the source model with the
typed calls of the table; `sameInt_typedRefineAt` applies `EndToEnd.CalleeRow.callsTypedRefineAt`
and joins it with the primitive calls by `CallsRefineAt.orCalls`, the calls that
`EndToEnd.CalleeRow.callerCallRunAt` gives a caller, and `sameInt_typedRefineAt_natArith` moves
them to the runtime with the Nat arithmetic contracts (`CallsRefineAt.externalUnion`);
`sameInt_natArithRows` moves the row itself to the base of the Nat arithmetic rows
(`ContractModuleCallRefinesOver.externalUnion`), and `sameIntNatArithProfile` is the profile of a
caller at that runtime (`BodyProfile.natArith` with the table); `sameIntCallerProfile` is a
profile of the body validator with the result types of the table
(`EndToEnd.CalleeRow.moduleResultTyped`), the field `rowResults` that its node `rowCall` reads.
Each is one example, an instance of a theorem for all programs.

`plusSelfOf`, a caller of `plusSelf` (a call of `Nat.add`), and `lessOf`, which projects the
fields of a structure and calls `less` (a call of `Nat.sub`), are certified on the contract module
route with the Nat arithmetic of `lean.h`: `plusSelfOf.certified.refines` is the
`EndToEnd.NatArithModuleCallRefines` of the module `[plusSelfOf, plusSelf]`, and
`lessOf.certified.refines` the `EndToEnd.HeaderNatArithModuleCallRefines` of `[lessOf, less]` at the
inline-closure header. `toIntOf`, a caller of `toInt` (a call of `Int.ofNat`), is certified on the
contract module route with `lean_nat_to_int` as a call target: `toIntOf.certified.refines` is the
`EndToEnd.ContractModuleCallRefines` of `[toIntOf, toInt]`. Each is one example of the route, which
takes every module whose bodies pass `ContractLine.check [] []` and call the Nat arithmetic, a
comparison of the registry or (in a module of more than one declaration) `Int.ofNat`.

`plusIfLess` joins `Int.decLt` with a call of the member `plusSelf`, whose borrowed argument it
increments (a nonpersistent `inc`): `plusIfLess.certified.refines` is the
`EndToEnd.CountedNatArithModuleCallRefines` of `[plusIfLess, plusSelf]`, with count steps and the
Nat arithmetic of `lean.h`, one example of the route.
-/

namespace CertiLean.Tactic.ContractCallerTests

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd
open CertiLean.Tactic.ContractCalleeTests

/-- The table of the one row of `sameInt`. -/
noncomputable abbrev sameIntTable : List CalleeRow :=
  [⟨sameInt.certified.declaration, sameInt.certified.code, sameInt.certified.function⟩]

/-- Every call of `sameInt` over the primitives of the source model with the typed calls of its
table and the `Array` calls returns a value of the result type of `sameInt`. -/
theorem sameInt_rowCallResultTyped :
    ∀ arguments state finalState result,
      (CalleeRow.withCalls [sameInt.certified.declaration] sameIntTable
          Source.Model.prims).withArrayCalls.call sameInt.certified.declaration.name arguments
        state finalState result →
        GeneratedValueType result sameInt.certified.declaration.type :=
  CalleeRow.rowCall_resultTyped
    (row := ⟨sameInt.certified.declaration, sameInt.certified.code, sameInt.certified.function⟩)
    (by simp [CalleeRow.find, List.find?]) rfl
    (fun _ _ _ _ primitive =>
      sameInt.certified.ready.notExtern (Source.Model.Prim.mem_primNames primitive))
    (by decide)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sameInt_rowCallResultTyped

/-- No call of the primitives of the source model names the row of `sameInt`. -/
theorem sameInt_named :
    ∀ name arguments state finalState result,
      Source.Model.prims.call name arguments state finalState result →
        CalleeRow.find sameIntTable name = none := by
  intro name _ _ _ _ call
  have primitive := Source.Model.Prim.mem_primNames call
  cases named : (sameInt.certified.declaration.name == name)
  · simp [CalleeRow.find, List.find?, named]
  · exact absurd ((beq_iff_eq.1 named) ▸ primitive) sameInt.certified.ready.notExtern

/-- The primitive calls of the source model joined with the typed calls of the table of `sameInt`
refine at the function map of the table, under `MpzTied` in the contract runtime of its program,
at every entry world `entry` and entry heap `entryHeap`. -/
theorem sameInt_typedRefineAt (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) sameInt.certified.program
      (contractRuntime sameInt.certified.program entry entryHeap) dispatcherIds []
      (fun name => (none : Option CertiLean.CompCert.V318.Clight.Function).or
        (CalleeRow.functions sameIntTable name))
      (CalleeRow.withCalls [sameInt.certified.declaration] sameIntTable
        Source.Model.prims).call :=
  CallsRefineAt.orCalls (fun _ _ _ _ _ _ _ mapped => nomatch mapped)
    (CalleeRow.callsTypedRefineAt (base := fun _ => dispatcher sameInt.certified.program)
      (projectionIds := dispatcherIds)
      (fun _ member => by
        rcases List.mem_singleton.1 member with rfl
        exact sameInt.certified.refines)
      (fun _ _ _ member => absurd member List.not_mem_nil) entry entryHeap)
    (fun name _ _ _ _ call => by simp [CalleeRow.functions, sameInt_named name _ _ _ _ call])
    (fun _ _ _ _ _ _ => rfl)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sameInt_typedRefineAt

/-- `sameInt_typedRefineAt` over the contract runtime of the program of `sameInt` with the
contracts of the Nat arithmetic added as external calls (`CallsRefineAt.externalUnion`): the
runtime of the rows of the Nat arithmetic contract route. -/
theorem sameInt_typedRefineAt_natArith (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) sameInt.certified.program
      (CertiLean.Tactic.Header.NatArithRun.extend
        (contractRuntime sameInt.certified.program entry entryHeap)
        (MpzGhost.withWord entry entryHeap)) dispatcherIds []
      (fun name => (none : Option CertiLean.CompCert.V318.Clight.Function).or
        (CalleeRow.functions sameIntTable name))
      (CalleeRow.withCalls [sameInt.certified.declaration] sameIntTable
        Source.Model.prims).call :=
  (sameInt_typedRefineAt entry entryHeap).externalUnion _

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sameInt_typedRefineAt_natArith

/-- The row of `sameInt` over the runtime of the rows of the Nat arithmetic contract route,
`NatArithRun.extend (dispatcher program)`: its claim over the dispatcher of its program with the
Nat arithmetic contracts added (`ContractModuleCallRefinesOver.externalUnion`). So a table can
join `sameInt` with the `Nat.add` callees, whose claims are over that runtime. -/
theorem sameInt_natArithRows :
    ∀ row ∈ sameIntTable,
      ContractModuleCallRefinesOver
        (CertiLean.Tactic.Header.NatArithRun.extend (dispatcher sameInt.certified.program))
        sameInt.certified.program dispatcherIds [sameInt.certified.declaration] row.function row.decl
        row.code := by
  intro _ member
  rcases List.mem_singleton.1 member with rfl
  exact ContractModuleCallRefinesOver.externalUnion
    (base := fun _ => dispatcher sameInt.certified.program) sameInt.certified.refines fun ghost =>
      ContractLayer.Call Contract.NatArith.family.entries ghost (dispatcher sameInt.certified.program)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sameInt_natArithRows

/-- The profile of a caller of `sameInt` at the runtime of the Nat arithmetic contract route,
`EndToEnd.natArithRuntime`, the runtime of the rows of `sameInt_natArithRows`: the profile
`BodyProfile.natArith` with the table of `sameInt`. Its primitives are those of the claim of a
caller, the calls of the table with the partial applications. -/
noncomputable def sameIntNatArithProfile (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) :
    BodyProfile sameInt.certified.program
      (EndToEnd.natArithRuntime sameInt.certified.program entry entryHeap) dispatcherIds
      EndToEnd.Config.lp64Facts.header
      ((CalleeRow.withCalls [sameInt.certified.declaration] sameIntTable
        Source.Model.prims).withPartialApply (CertiLean.GlobalInfo.ofDecls [])) :=
  BodyProfile.withRows
    (BodyProfile.natArith sameInt.certified.program (CertiLean.GlobalInfo.ofDecls []) entry
      entryHeap)
    [sameInt.certified.declaration] sameIntTable sameInt_named (fun row member => by
      rcases List.mem_singleton.1 member with rfl
      decide)

/-- The profile of a caller of `sameInt` with the result types of its table
(`EndToEnd.CalleeRow.moduleResultTyped`): the field `rowResults` that the node `rowCall` of the
body validator reads. -/
noncomputable def sameIntCallerProfile
    (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface) :
    BodyProfile sameInt.certified.program runtime dispatcherIds EndToEnd.Config.lp64Facts.header
      (CalleeRow.withCalls [sameInt.certified.declaration] sameIntTable Source.Model.prims) where
  rowResults :=
    some ⟨sameIntTable.map CalleeRow.decl,
      ⟨CalleeRow.moduleResultTyped sameInt_named (fun row member => by
        rcases List.mem_singleton.1 member with rfl
        decide)⟩⟩

/-- The profile `sameIntCallerProfile` has the result types of the table of `sameInt`. -/
theorem sameIntCallerProfile_rowResults
    (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface) :
    (sameIntCallerProfile runtime).rowResults.map PSigma.fst =
      some [sameInt.certified.declaration] :=
  rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sameInt_named

/-- The sum of a natural with itself in a function of its own: a call of `Nat.add`. -/
@[noinline] def plusSelf (n : Nat) : Nat := n + n

/-- A caller of `plusSelf`: the module `[plusSelfOf, plusSelf]`, certified with the Nat arithmetic
of `lean.h`. -/
def plusSelfOf (n : Nat) : Nat := plusSelf n

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean plusSelfOf

/-- The claim of `plusSelfOf` at its module. -/
example : NatArithModuleCallRefines plusSelfOf.certified.program
    (List.map Closing.Input.declaration
      [plusSelfOf.certified.input,
        plusSelfOf.certified.callee.CertiLean.Tactic.ContractCallerTests.plusSelf.input])
    plusSelfOf.certified.function plusSelfOf.certified.declaration plusSelfOf.certified.code :=
  plusSelfOf.certified.refines

/-- Two naturals. -/
structure NatPair where
  /-- The first natural. -/
  first : Nat
  /-- The second natural. -/
  second : Nat

/-- The difference of two naturals in a function of its own: a call of `Nat.sub`. -/
@[noinline] def less (m n : Nat) : Nat := m - n

/-- A caller of `less` on the fields of a pair: the module `[lessOf, less]` at the inline-closure
header, certified with the Nat arithmetic of `lean.h`. -/
def lessOf (p : NatPair) : Nat := less p.first p.second

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean lessOf

/-- The claim of `lessOf` at its module. -/
example : HeaderNatArithModuleCallRefines lessOf.certified.program
    (List.map Closing.Input.declaration
      [lessOf.certified.input,
        lessOf.certified.callee.CertiLean.Tactic.ContractCallerTests.less.input])
    lessOf.certified.function lessOf.certified.declaration lessOf.certified.code :=
  lessOf.certified.refines

/-- A natural as an integer in a function of its own: a call of `Int.ofNat`. -/
@[noinline] def toInt (n : Nat) : Int := Int.ofNat n

/-- A caller of `toInt`: the module `[toIntOf, toInt]`, certified with `lean_nat_to_int` as a call
target. -/
def toIntOf (n : Nat) : Int := toInt n

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean toIntOf

/-- The claim of `toIntOf` at its module. -/
example : ContractModuleCallRefines toIntOf.certified.program
    (List.map Closing.Input.declaration
      [toIntOf.certified.input,
        toIntOf.certified.callee.CertiLean.Tactic.ContractCallerTests.toInt.input])
    toIntOf.certified.function toIntOf.certified.declaration toIntOf.certified.code :=
  toIntOf.certified.refines

/-- The larger of two integers in a function of its own: it increments the integer it returns
(a nonpersistent `inc`), so its module is certified with count steps. -/
@[noinline] def imax (a b : Int) : Int := if a ≤ b then b else a

/-- A caller of `imax`: the module `[imaxOf, imax]`, certified with count steps at the comparison
`Int.decLe`. -/
def imaxOf (a b : Int) : Int := imax a b

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean imaxOf

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms imaxOf.certified.refines imaxOf.certified.total

/-- The claim of `imaxOf` at its module. -/
example : CountedContractModuleCallRefines imaxOf.certified.program
    (List.map Closing.Input.declaration
      [imaxOf.certified.input,
        imaxOf.certified.callee.CertiLean.Tactic.ContractCallerTests.imax.input])
    imaxOf.certified.function imaxOf.certified.declaration imaxOf.certified.code :=
  imaxOf.certified.refines

/-- A caller of `plusSelf` with a comparison of integers: the module `[plusIfLess, plusSelf]`,
certified with count steps and the Nat arithmetic of `lean.h`. -/
def plusIfLess (n : Nat) (i j : Int) : Nat := if i < j then plusSelf n else n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean plusIfLess

/-- The claim of `plusIfLess` at its module. -/
example : CountedNatArithModuleCallRefines plusIfLess.certified.program
    (List.map Closing.Input.declaration
      [plusIfLess.certified.input,
        plusIfLess.certified.callee.CertiLean.Tactic.ContractCallerTests.plusSelf.input])
    plusIfLess.certified.function plusIfLess.certified.declaration plusIfLess.certified.code :=
  plusIfLess.certified.refines

end CertiLean.Tactic.ContractCallerTests

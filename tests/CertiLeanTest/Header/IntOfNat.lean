/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the tied contract route of `Int.ofNat`

The C of a function that calls `Int.ofNat` calls `lean_nat_to_int` (lean.h:1977-1987): on a
tagged natural at most `LEAN_MAX_SMALL_INT` it returns the argument, on a larger tagged natural the
fresh MPZ object of the runtime function `lean_big_size_t_to_int`, and on an MPZ natural the
argument. The lowering defines its Clight1 body and declares `lean_big_size_t_to_int`
(`ToClight.natToIntDefinitions`), and `certilean` certifies `ofNat` (`Int.ofNat n`),
`Offset.ofNat` and the instance `instOfNatOffset` on the tied contract route (the fragment `contract`): for
`ofNat`, the generated theorem `ofNat.certified.refines` is
`EndToEnd.ContractCallRefinesTied` at `EndToEnd.dispatcher` and `EndToEnd.dispatcherIds` over the
generated program, function, declaration and body: compiler IR → C refinement under the contract scope, under
the memory-reading invariant `MpzTied (MpzGhost.withWord entry entryHeap) entry` at every entry
world and entry heap. The ghost's word reading (`MpzGhost.withWord`) is a satisfiability model of
the contracts, not the runtime MPZ layout. The program is assembled with the LP64 header, whose
`lean_unbox` is the external function that the lowered body calls (`Contract.IntOfNat.Slice.lp64`).

`withNat` (`(Int.ofNat n, n)`) increments `n` before the call, since `lean_nat_to_int` takes a
reference of its argument: a count step. Its claim is `EndToEnd.CountedContractCallRefines`, by
`Closing.Input.CalleeEntryReady.countedContractCallRefines_withInt`, under `WithCounts 0` of the
tie; it is one example of that theorem, which covers every body with count steps whose holes call
`Int.ofNat` or a comparison of the registry and which passes `ContractLine.checkCounted`.
-/

namespace CertiLeanTest.Header.IntOfNat

/-- `n` as an `Int`: its compiled body is the call of `Int.ofNat`. -/
def ofNat (n : Nat) : Int := Int.ofNat n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ofNat

/-- The claim of `ofNat`: its Clight function refines its body under the contracts and the
memory-reading invariant, at the dispatcher. -/
theorem ofNat_contractCallRefinesTied :
    CertiLean.EndToEnd.ContractCallRefinesTied ofNat.certified.program
      (CertiLean.EndToEnd.dispatcher ofNat.certified.program) CertiLean.EndToEnd.dispatcherIds
      ofNat.certified.function ofNat.certified.declaration ofNat.certified.code :=
  ofNat.certified.refines

/-- The program of `ofNat` is assembled with the LP64 header. -/
example : ofNat.certified.input.inlineClosure = false := rfl

/-- An `Int` under another name, as `Std.Time.Day.Offset` is. -/
def Offset : Type := Int

/-- The natural `n` as an `Offset`, as `Std.Time.Day.Offset.ofNat` is: its compiled body is the
call of `Int.ofNat`. -/
def Offset.ofNat (n : Nat) : Offset := Int.ofNat n

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Offset.ofNat

/-- The numerals of `Offset`, as `Init.Data.Int.Basic.instOfNat` is for `Int`: its compiled body
is the call of `Int.ofNat` on the numeral. -/
instance instOfNatOffset {n : Nat} : OfNat Offset n := ⟨Int.ofNat n⟩

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instOfNatOffset

/-- `n` as an `Int` beside `n`: the compiled body increments `n` (a nonpersistent `inc`) and
then calls `Int.ofNat`. -/
def withNat (n : Nat) : Int × Nat := (Int.ofNat n, n)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean withNat

/-- The claim of `withNat`: the body refines under the counts of the heap and the tie, with
`lean_nat_to_int` and the contract of `lean_big_size_t_to_int`. -/
theorem withNat_countedContractCallRefines :
    CertiLean.EndToEnd.CountedContractCallRefines withNat.certified.program
      withNat.certified.function withNat.certified.declaration withNat.certified.code :=
  withNat.certified.refines

end CertiLeanTest.Header.IntOfNat

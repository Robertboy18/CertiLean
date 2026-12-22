/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.NumberClosing
import CertiLeanCertify.Claim

/-!
# Unary number calls

Each refinement is over the compiled body at arbitrary represented inputs.
Only the consuming operation requires a caller count invariant.
-/

namespace CertiLeanTest.Certify.NumberRoute

/-- Borrow an arbitrary integer, including an MPZ input. -/
def count (x : @& Int) : Nat := x.trailingZeros

/-- Interpret a word as a signed integer. -/
def signed (x : Int64) : Int := x.toInt

/-- The natural input is owned by this constructor. -/
def negative (n : Nat) : Int := Int.negSucc n

/-- The generated C call omits the bound proof. -/
def bounded (n : @& Nat) (h : n < UInt64.size) : UInt64 := UInt64.ofNatLT n h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean count

example : CertiLean.EndToEnd.BorrowedNumbersRefine count.certified.program
    [count.certified.declaration]
    count.certified.function count.certified.declaration count.certified.code :=
  count.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean signed

example : CertiLean.EndToEnd.BorrowedNumbersRefine signed.certified.program
    [signed.certified.declaration]
    signed.certified.function signed.certified.declaration signed.certified.code :=
  signed.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean negative

example : CertiLean.EndToEnd.NumberCallRefines negative.certified.program
    negative.certified.function negative.certified.declaration negative.certified.code :=
  negative.certified.refines

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean bounded

example : CertiLean.EndToEnd.BorrowedNumbersRefine bounded.certified.program
    [bounded.certified.declaration]
    bounded.certified.function bounded.certified.declaration bounded.certified.code :=
  bounded.certified.refines

/--
info: some #[]
---
info: some #["NumberExternal.Counts (Number.consumes program) caller"]
-/
#guard_msgs in
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  Lean.logInfo m!"{repr (CertiLeanCertify.claimPremises env ``signed.certified.refines)}"
  Lean.logInfo m!"{repr (CertiLeanCertify.claimPremises env ``negative.certified.refines)}"

end CertiLeanTest.Certify.NumberRoute

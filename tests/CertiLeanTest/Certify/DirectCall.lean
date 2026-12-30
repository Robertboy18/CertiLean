/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Run
import Std.Http.Data.Chunk
import Std.Time.Internal.Bounded
import Std.Time.Internal.UnitVal
import Std.Time.Time.Unit.Second
import Init.Data.BitVec.Basic
import Init.Data.String.Lemmas.Splits

/-!
# Imported declarations with a single call

These examples fix the actual source result, its input positions and the
runtime representation. The string comparison includes a derived Boolean
equality. Numeric examples use both signed and natural MPZ readings.
-/

namespace CertiLean.Tactic.DirectCallTests

open EmitC Header.Inline Std.Time.Internal

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean System.instDecidableEqFilePath

-- The proposition is equality of paths, including any UTF-8 content.
example (x y : System.FilePath) :
    TextTest.Computes System.instDecidableEqFilePath.certified.input
      ((BinaryTest.inspect System.instDecidableEqFilePath.certified.function).get
        (by decide +kernel)) x.toString y.toString (decide (x = y)) :=
  System.instDecidableEqFilePath.certified.total x y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Http.Chunk.instBEqExtensionName.beq

-- The two proof-bearing objects are compared through their string fields.
example (x y : Std.Http.Chunk.ExtensionName) :
    TextTest.Computes Std.Http.Chunk.instBEqExtensionName.beq.certified.input
      ((BinaryTest.inspect Std.Http.Chunk.instBEqExtensionName.beq.certified.function).get
        (by decide +kernel)) x.value y.value (x == y) :=
  Std.Http.Chunk.instBEqExtensionName.beq.certified.total x y

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.endPos

-- The stored byte size determines the complete dependent position.
example (x : String) :
    TextMeasure.Computes String.endPos.certified.input
      ⟨1, [0], rfl, by decide, by decide⟩ .bytes x
      (fun y : x.Pos => y.offset.byteIdx)
      (fun _ _ h => String.Pos.ext (String.Pos.Raw.ext h)) x.endPos :=
  String.endPos.certified.total x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Fin.modn

-- This includes a zero divisor with a heap numerator retained by the call.
example {n : Nat} (x : Fin n) (d : Nat) :
    Arithmetic.Computes Fin.modn.certified.input Numbers.nat [x.val, d]
      ⟨3, [1, 2], rfl, by decide, by decide⟩ Numbers.nat
      Fin.val (fun _ _ h => Fin.ext h) (x.modn d) :=
  Fin.modn.certified.total x d

-- Reversing the operand slots fails the caller check.
example :
    ¬ (⟨3, [2, 1], rfl, by decide, by decide⟩ : DirectCall.Slots 2).Matches
      ((DirectCall.inspect Fin.modn.certified.function).get (by decide +kernel)) := by
  intro h
  have bad := congrArg (fun xs => xs.head?.join.map Prod.fst) h.2
  revert bad
  decide +kernel

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Internal.UnitVal.tdiv

-- Truncating division retains its signed source semantics for all divisors.
example {a : Rat} (x : UnitVal a) (d : Int) :
    Arithmetic.Computes UnitVal.tdiv.certified.input Numbers.int [x.val, d]
      ⟨3, [1, 2], rfl, by decide, by decide⟩ Numbers.int
      (fun y : UnitVal (a * d) => y.val) (by
        intro u v h
        cases u
        cases v
        cases h
        rfl) (x.tdiv d) :=
  UnitVal.tdiv.certified.total x d

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Internal.Bounded.LE.ofNat'

-- Bounds and the proof survive as source binders, but the only runtime
-- operand is the natural at index 2. It need not fit a signed scalar.
example {lo hi : Nat} (x : Nat) (h : lo ≤ x ∧ x ≤ hi) :
    Arithmetic.Computes Bounded.LE.ofNat'.certified.input Numbers.nat [x]
      ⟨4, [2], rfl, by decide, by decide⟩ Numbers.int
      (fun y : Bounded.LE lo hi => y.val) (by
        intro u v h
        cases u
        cases v
        cases h
        rfl) (Bounded.LE.ofNat' x h) :=
  Bounded.LE.ofNat'.certified.total x h

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean BitVec.ushiftRight

-- The C shift has a guard. It includes large exponents with zero result.
example {n : Nat} (x : BitVec n) (s : Nat) (safe : s < 2 ^ 32 ∨ x.toNat >>> s = 0) :
    Arithmetic.Computes BitVec.ushiftRight.certified.input Numbers.nat [x.toNat, s]
      ⟨3, [1, 2], rfl, by decide, by decide⟩ Numbers.nat
      BitVec.toNat (fun _ _ h => BitVec.eq_of_toNat_eq h) (x.ushiftRight s) :=
  BitVec.ushiftRight.certified.total x s safe

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Time.Second.Ordinal.ofFin

-- The leap flag selects a bound. The compiled conversion works in both
-- cases and supplies the same integer payload for either source type.
example {leap : Bool} (x : Fin (if leap then 61 else 60)) :
    Arithmetic.Computes Std.Time.Second.Ordinal.ofFin.certified.input Numbers.nat [x.val]
      ⟨2, [1], rfl, by decide, by decide⟩ Numbers.int
      (fun y : Std.Time.Second.Ordinal leap => y.val) (by
        intro u v h
        cases u
        cases v
        cases h
        rfl) (Std.Time.Second.Ordinal.ofFin x) :=
  Std.Time.Second.Ordinal.ofFin.certified.total x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean UInt64.toFin

-- The original file lacks the slow path. The proof must link its exact
-- declaration before it can run the wrapper over the entire input type.
example : Source.Claim.lookupKey (LP64ClightContext.sourceIdentifier "lean_big_uint64_to_nat").toNat
    UInt64.toFin.certified.input.program.input.definitions = none := by decide +kernel

-- This includes every value with its high bit set, for which the result
-- requires an allocated integer.
example (x : UInt64) :
    WidenCall.Computes (WidenCall.withAllocator UInt64.toFin.certified.input rfl)
      .uint64 x Fin.val (fun _ _ => Fin.ext) (UInt64.toFin x) :=
  UInt64.toFin.certified.total x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ISize.toBitVec

-- Retain the source width of a signed input while passing its bits to C.
example (x : ISize) :
    WidenCall.Computes ISize.toBitVec.certified.input .usize x.toUSize.toUInt64
      BitVec.toNat (fun _ _ => BitVec.eq_of_toNat_eq) x.toBitVec :=
  ISize.toBitVec.certified.total x

-- The optimized code branches before returning. The source chooses a
-- number inside the result. All comparisons must agree for every scalar.
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Char.utf8Size

-- The erased length and element type take no C input. The sole live
-- argument is the vector's array, as is the observable part of the result.
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Vector.markLinear

example {α : Type u} {n : Nat} (xs : Vector α n) :
    @DirectCall.Delegates (Σ' α : Type u, Array α) (fun p => Array p.1) 1
      Vector.markLinear.certified.input `Array.markLinear
      ((DirectCall.inspect Vector.markLinear.certified.function).get (by decide +kernel)).callee
      ((DirectCall.target? Vector.markLinear.certified.input []).get (by decide +kernel))
      [] ⟨3, [2], rfl, by decide, by decide⟩ []
      (fun p => PSigma.casesOn p fun _ a => a.markLinear)
      ⟨α, xs.toArray⟩ _ _ id Vector.toArray xs.markLinear :=
  Vector.markLinear.certified.total xs

-- A different source name cannot claim the same call site.
example : ¬ DirectCall.Resolves Vector.markLinear.certified.input `Array.set!
    ((DirectCall.inspect Vector.markLinear.certified.function).get (by decide +kernel)).callee
    ((DirectCall.target? Vector.markLinear.certified.input []).get (by decide +kernel)) := by
  intro h
  have missing : Vector.markLinear.certified.input.resolved.functions.lookup `Array.set! = none :=
    rfl
  have resolved := h.1
  rw [missing] at resolved
  contradiction

-- Leave the function argument in the body so that the call needs an
-- allocation. Without this attribute the compiler hoists it into a global.
@[noinline, nospecialize] def applyFn (f : Nat → Nat) (a : Nat) : Nat := f a
@[noinline, never_extract] def succ (x : Nat) := x + 1
def step (a : Nat) : Nat := applyFn succ a

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean step

-- The fresh closure must reach the first slot and the parameter the second.
example (a : Nat) :
    let i := step.certified.input
    let ops := [some `CertiLean.Tactic.DirectCallTests.succ._boxed]
    let call := (DirectCall.prepared? i ops).get (by decide +kernel)
    @DirectCall.Delegates (Σ' _ : Nat → Nat, Nat) (fun _ => Nat) 2
      i ``applyFn call.1.callee ((DirectCall.target? i ops).get (by decide +kernel)) call.2
      ⟨2, [0, 1], rfl, by decide, by decide⟩
      [call.1.callee]
      (fun p => PSigma.casesOn p applyFn) ⟨succ, a⟩ _ _ id id (step a) :=
  step.certified.total a

-- Replacing the allocation by a global read fails before any call is accepted.
example : (DirectCall.prepared? step.certified.input [none]).isNone = true := by
  decide +kernel

end CertiLean.Tactic.DirectCallTests

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Certify.Verdict

/-!
# Products and quotients by a power of two

The compiler writes `x <<< k` for `x * 2 ^ k` and `2 ^ k * x`, and `x >>> k` for `x / 2 ^ k`. The value
that the C code returns is then not that of the Lean function by definition, and the return equations
rewrite the products and the quotients of the Lean function to the same shifts
(`CertiLean.PowerOfTwo.shiftStep`).

* The equations of `CertiLean.PowerOfTwo` at each of the five types of words and at `Nat`.
* What `shiftStep` rewrites: neither a product by `1`, which the compiler folds to `x`, nor one by a
  number that is no power of two, nor a `USize` product by `2 ^ 32`, which is `0` on a platform of 32
  bits.
* `scaled32`, `scaled64`: a product on each side and a quotient, with `certified.total`. `scaledTest` has
  the product in a condition, and `scaledLong` a factor of `2 ^ 20`, about which the kernel is not asked
  (`Tactic.Certify.Calls.kernelNotAsked`). There is none on `USize`: certify gives no `certified.total`
  for arithmetic at that type, a sum included.
* What counts as folded by the compiler (`Tactic.Certify.Calls.foldedOperation`), and `scaledChain`, 40
  additions around a product by `4`: certify looks for a proof before it asks the kernel, whose work for
  a no would grow with the square of the number of additions.
-/

namespace CertiLeanTest.Certify.Calls

open CertiLean CertiLean.Source.Claim CertiLean.EndToEnd CertiLean.PowerOfTwo

/-! ## The equations -/

example (x : UInt8) : (x * 128 : UInt8) = x <<< 7 := mul_two_pow x rfl (by decide)
example (x : UInt16) : (4 * x : UInt16) = x <<< 2 := two_pow_mul x rfl (by decide)
example (x : UInt32) : (x / 8 : UInt32) = x >>> 3 := div_two_pow x rfl (by decide)
example (x : UInt64) : (x * 9223372036854775808 : UInt64) = x <<< 63 := mul_two_pow x rfl (by decide)
example (x : USize) : (x / 2147483648 : USize) = x >>> 31 := div_two_pow x rfl (by decide)
example (x : Nat) : x / 1024 = x >>> 10 := nat_div_two_pow x rfl

section Step

open Lean Meta

/-- The right side of the definition `f x := t`, rewritten by `simp` with `shiftStep` alone. The proof
of the equation is checked. -/
def shiftsOf (f : Name) : MetaM MessageData := do
  lambdaTelescope (← getConstInfoDefn f).value fun _ body => do
    let context ← Simp.mkContext (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
    let (result, _) ← simp body context (simprocs := #[withShifts {}])
    if let some proof := result.proof? then
      check proof
      unless ← isDefEq (← inferType proof) (← mkEq body result.expr) do throwError "not a proof"
    addMessageContext m!"{result.expr}"

def products (x : UInt8) (y : USize) (n : Nat) : List UInt8 × List USize × List Nat :=
  ([x * 2, 64 * x, x / 16, x * 1, x * 6], [y * 2147483648, y / 4, y * 4294967296], [n / 8, n * 8])

/-- info: ([x <<< 1, x <<< 6, x >>> 4, x * 1, x * 6], [y <<< 31, y >>> 2, y * 4294967296], [n >>> 3, n * 8]) -/
#guard_msgs in
run_meta logInfo (← shiftsOf ``products)

/-- Operations that the compiler folds. -/
def folded (x y : UInt32) : List UInt32 :=
  [x * 4, 8 * y, x / 16, x * 1, 0 * y, x + 0, 0 ||| y, x % 0, x % 1, x <<< 0, x - x, x % x,
    y ^^^ y, y &&& y]

/-- Operations that the compiler keeps. -/
def kept (x y : UInt32) : List UInt32 :=
  [x * 3, x / 10, x + 1, x + x, x * x, x - y, y ^^^ 2, x % 8, x <<< 3]

/-- `foldedOperation` at each element of the list `f x y`. -/
def foldedOf (f : Name) : MetaM (List Bool) := do
  lambdaTelescope (← getConstInfoDefn f).value fun _ body => do
    let some (_, elements) := body.listLit? | throwError "not a list: {body}"
    return elements.map Tactic.Certify.Calls.foldedOperation

run_meta do
  let folded ← foldedOf ``folded
  let kept ← foldedOf ``kept
  unless folded.length == 14 && folded.all id do throwError "not folded: {folded}"
  unless kept.length == 9 && !kept.any id do throwError "not kept: {kept}"

end Step

/-! ## Functions with such products -/

/-- Products by `4` and `16` and a quotient by `8`. -/
def scaled32 (x y : UInt32) : UInt32 := (x * 4 + 16 * y) / 8

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean scaled32

/-- Lean source → C correctness for `scaled32`, whose C file shifts. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem scaled32.certified.program runtime scaled32.certified.function)
      (clightCallInputs scaled32.certified.program runtime fun a : UInt32 × UInt32 =>
        List.map scalarValue [.uint32 a.1, .uint32 a.2])
      (clightOutputs scaled32.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => scaled32 a.1 a.2) :=
  scaled32.certified.total runtime

/-- info: 'CertiLeanTest.Certify.Calls.scaled32.certified.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scaled32.certified.total

/-- `scaled32` on `UInt64`. -/
def scaled64 (x y : UInt64) : UInt64 := (x * 4 + 16 * y) / 8

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean scaled64

/-- Lean source → C correctness for `scaled64`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem scaled64.certified.program runtime scaled64.certified.function)
      (clightCallInputs scaled64.certified.program runtime fun a : UInt64 × UInt64 =>
        List.map scalarValue [.uint64 a.1, .uint64 a.2])
      (clightOutputs scaled64.certified.program runtime (fun b => scalarValue (.uint64 b))
        fun _ _ h => by cases h; rfl)
      (fun a => scaled64 a.1 a.2) :=
  scaled64.certified.total runtime

/-- The product is in the condition as well as in a result. -/
def scaledTest (x y : UInt32) : UInt32 := if x * 4 < y then x * 4 else y / 2

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean scaledTest

/-- Lean source → C correctness for `scaledTest`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem scaledTest.certified.program runtime scaledTest.certified.function)
      (clightCallInputs scaledTest.certified.program runtime fun a : UInt32 × UInt32 =>
        List.map scalarValue [.uint32 a.1, .uint32 a.2])
      (clightOutputs scaledTest.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => scaledTest a.1 a.2) :=
  scaledTest.certified.total runtime

/-- A product by `2 ^ 20`. -/
def scaledLong (x : UInt32) : UInt32 := x * 1048576 + 3

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean scaledLong

/-- Lean source → C correctness for `scaledLong`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem scaledLong.certified.program runtime scaledLong.certified.function)
      (clightCallInputs scaledLong.certified.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs scaledLong.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => scaledLong a) :=
  scaledLong.certified.total runtime

/-- `x + 1 + ⋯ + 1` with `n` additions of `1`. -/
local macro "sum% " x:term:max n:num : term => do
  let mut sum : Lean.TSyntax `term := x
  for _ in [0 : n.getNat] do sum ← `($sum + 1)
  return sum

/-- Forty additions around a product by `4`. -/
def scaledChain (x : UInt32) : UInt32 := sum% (x * 4) 40

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean scaledChain

/-- Lean source → C correctness for `scaledChain`. -/
example (runtime : CompCert.V318.Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem scaledChain.certified.program runtime scaledChain.certified.function)
      (clightCallInputs scaledChain.certified.program runtime fun a : UInt32 =>
        List.map scalarValue [.uint32 a])
      (clightOutputs scaledChain.certified.program runtime (fun b => scalarValue (.uint32 b))
        uint32Value_injective)
      (fun a => scaledChain a) :=
  scaledChain.certified.total runtime

end CertiLeanTest.Certify.Calls

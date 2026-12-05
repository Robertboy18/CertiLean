/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Literal probes for the Rocq re-check

Small closed facts about Nat, Int and BitVec literals, proved by `rfl` or
`decide +kernel` in Lean's kernel (which computes with GMP numbers).
`audit/bridge/run.sh` compiles this file outside the Lake build, exports it with
lean4export and imports it into Rocq (`rocq/ImportLiterals.v`), where Lean's Nat
functions are unary: the import log shows which of these certificates Rocq's
kernel re-checks (audit/bridge/README.md, "Literals").
-/

namespace BridgeLiterals

/-- `3 * 7 = 21`, by kernel evaluation of `Nat.decEq`. -/
theorem nat_small_mul : 3 * 7 = 21 := by decide +kernel

/-- `100 * 100 = 10000`, by `rfl`. -/
theorem nat_mid_mul : (100 : Nat) * 100 = 10000 := rfl

/-- `4999 + 2 = 5001`, by `rfl`: the sum crosses the plugin's unary bound 5000. -/
theorem nat_big_add : (4999 : Nat) + 2 = 5001 := rfl

/-- `2 ^ 32 = 4294967296`, by `rfl`. -/
theorem nat_pow32 : (2 : Nat) ^ 32 = 4294967296 := rfl

/-- `2 ^ 64 = 18446744073709551616`, by `rfl`. -/
theorem nat_pow64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl

/-- `5 + 7 = 12` in `BitVec 8`, by `decide +kernel`. -/
theorem bitvec8_add : (5 : BitVec 8) + 7 = 12 := by decide +kernel

/-- `5 + 7 = 12` in `BitVec 16`, by `decide +kernel`. -/
theorem bitvec16_add : (5 : BitVec 16) + 7 = 12 := by decide +kernel

/-- `5 + 7 = 12` in `BitVec 32`, by `decide +kernel`. -/
theorem bitvec32_add : (5 : BitVec 32) + 7 = 12 := by decide +kernel

/-- `-3 * 4 = -12` in `Int`, by `decide +kernel`. -/
theorem int_neg : (-3 : Int) * 4 = -12 := by decide +kernel

/-- The Boolean `3 < 2 ^ 64`. -/
def lt64 : Bool := decide ((3 : Nat) < 2 ^ 64)

/-- `lt64` evaluates to `true`, by `decide +kernel`. -/
theorem lt64_true : lt64 = true := by decide +kernel

end BridgeLiterals

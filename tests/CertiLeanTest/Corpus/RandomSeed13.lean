/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Scalar programs from seed 13

Keep the functions used by the assembly and source checks, including
their callees. The entry points are listed in `packages/Asm/scripts/random.tsv`.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Corpus.RandomSeed13

/-- Sample 2 of seed 13. -/
def sample02 (x0 : Bool) (x1 : UInt16) : UInt32 :=
  200

/-- Sample 11 of seed 13. -/
def sample11 (x0 : UInt32) (x1 : UInt32) : UInt8 :=
  (let y11 : UInt8 := 200; 0)

/-- Sample 17 of seed 13. -/
def sample17 (x0 : UInt8) (x1 : UInt64) : Bool :=
  (x0 < (sample11 ((0 - 4294967295)) (1)) : Bool)

/-- Sample 21 of seed 13. -/
def sample21 (x0 : USize) (x1 : UInt8) (x2 : UInt64) : Bool :=
  true

/-- Sample 26 of seed 13. -/
def sample26 (x0 : Nat) : UInt32 :=
  7

/-- Sample 30 of seed 13. -/
def sample30 (x0 : UInt32) : Bool :=
  (x0 < 200 : Bool)

/-- Sample 32 of seed 13. -/
def sample32 (x0 : Option UInt32) : UInt64 :=
  18446744073709551615

/-- Sample 34 of seed 13. -/
def sample34 (x0 : UInt64) (x1 : UInt64) : USize :=
  (if x0 < (sample32 (some 7)) then (200 - 0) else (200 ||| 0))

/-- Sample 51 of seed 13. -/
def sample51 (x0 : USize) (x1 : Bool) : USize :=
  x0

/-- Sample 58 of seed 13. -/
def sample58 (x0 : Nat) (x1 : Option UInt32) (x2 : Nat) : UInt32 :=
  7

/-- Sample 69 of seed 13. -/
def sample69 (x0 : Bool) (x1 : UInt64) : UInt16 :=
  7

/-- Sample 88 of seed 13. -/
def sample88 (x0 : UInt8) : UInt32 :=
  (sample26 ((if x0 < x0 then 1 else 1)))

/-- Sample 94 of seed 13. -/
def sample94 (x0 : UInt32) (x1 : UInt32) (x2 : USize) : UInt32 :=
  (if x0 < (x1 * (sample58 (1180591620717411303424) (some 7) (2))) then ((x0 ||| x1) * (x0 ||| x1)) else ((if x2 < x2 then x0 else 1) - 0))

/-- Sample 119 of seed 13. -/
def sample119 (x0 : UInt64) (x1 : UInt64) : Bool :=
  (x1 < (18446744073709551615 &&& x1) : Bool)

/-- Sample 121 of seed 13. -/
def sample121 (x0 : UInt64) : UInt64 :=
  x0

end CertiLeanTest.Corpus.RandomSeed13

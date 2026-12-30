/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Scalar programs from seed 14

Keep the functions used by the assembly and source checks, including
their callees. The entry points are listed in `packages/Asm/scripts/random.tsv`.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Corpus.RandomSeed14

/-- Sample 22 of seed 14. -/
def sample22 (x0 : UInt32) : UInt8 :=
  7

/-- Sample 23 of seed 14. -/
def sample23 (x0 : Bool) (x1 : USize) : UInt32 :=
  (let y2 : UInt16 := (if !x0 then (let y3 : Nat := 42; 200) else (1 * 7)); ((0 &&& 0) ^^^ 7))

/-- Sample 34 of seed 14. -/
def sample34 (x0 : UInt8) : USize :=
  200

/-- Sample 57 of seed 14. -/
def sample57 (x0 : Bool) (x1 : USize) : UInt64 :=
  ((1 &&& 7) * (let y8 : UInt64 := 200; 18446744073709551615))

/-- Sample 63 of seed 14. -/
def sample63 (x0 : UInt8) : UInt8 :=
  x0

/-- Sample 70 of seed 14. -/
def sample70 (x0 : UInt8) : UInt16 :=
  (if x0 < x0 then 0 else 7)

/-- Sample 90 of seed 14. -/
def sample90 (x0 : UInt16) (x1 : USize) : USize :=
  x1

/-- Sample 110 of seed 14. -/
def sample110 (x0 : UInt64) (x1 : UInt8) : UInt8 :=
  (sample63 ((let y25 : USize := 7; x1)))

/-- Sample 122 of seed 14. -/
def sample122 (x0 : UInt32) (x1 : UInt8) (x2 : Bool) : UInt32 :=
  (let y35 : UInt64 := (let y36 : USize := 1; 18446744073709551615); (let y37 : Nat := 4294967296; x0))

end CertiLeanTest.Corpus.RandomSeed14

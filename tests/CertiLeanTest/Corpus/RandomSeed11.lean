/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Scalar programs from seed 11

Keep the functions used by the assembly and source checks, including
their callees. The entry points are listed in `packages/Asm/scripts/random.tsv`.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Corpus.RandomSeed11

/-- Sample 1 of seed 11. -/
def sample01 (x0 : UInt64) (x1 : UInt64) : Bool :=
  (if x1 == 200 then (if x1 < x0 then false else true) else true)

/-- Sample 8 of seed 11. -/
def sample08 (x0 : Bool) : Nat :=
  (if x0 then (255 + 1) else (65535 : UInt16).toNat)

/-- Sample 9 of seed 11. -/
def sample09 (x0 : UInt32) (x1 : Nat) : UInt16 :=
  (let y6 : Nat := (sample08 ((sample01 (200) (200)))); (0 + 1))

/-- Sample 20 of seed 11. -/
def sample20 (x0 : UInt64) : UInt64 :=
  x0

/-- Sample 32 of seed 11. -/
def sample32 (x0 : UInt8) : UInt16 :=
  (sample09 (7) (255))

/-- Sample 51 of seed 11. -/
def sample51 (x0 : Bool) : Bool :=
  false

/-- Sample 55 of seed 11. -/
def sample55 (x0 : UInt8) : UInt32 :=
  (4294967295 + (if x0 < x0 then 200 else 200))

/-- Sample 57 of seed 11. -/
def sample57 (x0 : Bool) (x1 : USize) (x2 : UInt32) : UInt64 :=
  (if x2 == 0 then ((sample20 (7)) ||| (if x0 then 18446744073709551615 else 0)) else (7 ^^^ (let y21 : UInt32 := 7; 7)))

/-- Sample 58 of seed 11. -/
def sample58 (x0 : Bool) : Bool :=
  x0

/-- Sample 67 of seed 11. -/
def sample67 (x0 : UInt16) (x1 : USize) : Bool :=
  (let y23 : UInt8 := 200; true)

/-- Sample 70 of seed 11. -/
def sample70 (x0 : UInt8) (x1 : UInt64) : UInt16 :=
  ((if x0 < 200 then 7 else 200) * (sample32 (1)))

/-- Sample 71 of seed 11. -/
def sample71 (x0 : UInt32) (x1 : Bool) : UInt16 :=
  ((65535 * 65535) - 65535)

/-- Sample 73 of seed 11. -/
def sample73 (x0 : Option UInt32) (x1 : UInt16) : Bool :=
  (x1 == 1 : Bool)

/-- Sample 91 of seed 11. -/
def sample91 (x0 : USize) (x1 : Bool) : UInt64 :=
  (1 - 7)

/-- Sample 101 of seed 11. -/
def sample101 (x0 : Option UInt32) (x1 : UInt16) : UInt16 :=
  (x1 - (65535 ^^^ 1))

end CertiLeanTest.Corpus.RandomSeed11

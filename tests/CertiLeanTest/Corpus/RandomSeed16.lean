/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Scalar programs from seed 16

Keep the functions used by the assembly and source checks, including
their callees. The entry points are listed in `packages/Asm/scripts/random.tsv`.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Corpus.RandomSeed16

/-- Sample 3 of seed 16. -/
def sample03 (x0 : UInt32) (x1 : USize) : USize :=
  x1

/-- Sample 12 of seed 16. -/
def sample12 (x0 : USize) : Bool :=
  (x0 < (x0 ||| 7) : Bool)

/-- Sample 21 of seed 16. -/
def sample21 (x0 : Option UInt32) (x1 : UInt32) : USize :=
  ((1 + 4294967295) ||| 7)

/-- Sample 36 of seed 16. -/
def sample36 (x0 : Bool) : UInt64 :=
  1

/-- Sample 47 of seed 16. -/
def sample47 (x0 : Bool) : UInt8 :=
  (let y16 : USize := 7; (0 ||| 1))

/-- Sample 57 of seed 16. -/
def sample57 (x0 : Option UInt32) : UInt32 :=
  1

/-- Sample 74 of seed 16. -/
def sample74 (x0 : Bool) : UInt8 :=
  (1 ||| 255)

/-- Sample 77 of seed 16. -/
def sample77 (x0 : USize) : UInt32 :=
  (sample57 ((if x0 == 7 then (let y25 : UInt8 := 255; some 7) else (let y26 : USize := x0; some 7))))

/-- Sample 92 of seed 16. -/
def sample92 (x0 : UInt8) (x1 : USize) : UInt32 :=
  (200 - 200)

/-- Sample 119 of seed 16. -/
def sample119 (x0 : UInt16) : Bool :=
  false

/-- Sample 123 of seed 16. -/
def sample123 (x0 : UInt16) (x1 : UInt64) : UInt32 :=
  0

/-- Sample 124 of seed 16. -/
def sample124 (x0 : USize) (x1 : UInt16) : USize :=
  4294967295

end CertiLeanTest.Corpus.RandomSeed16

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Scalar programs from seed 12

Keep the functions used by the assembly and source checks, including
their callees. The entry points are listed in `packages/Asm/scripts/random.tsv`.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Corpus.RandomSeed12

/-- Sample 0 of seed 12. -/
def sample00 (x0 : USize) (x1 : Bool) : UInt16 :=
  7

/-- Sample 24 of seed 12. -/
def sample24 (x0 : UInt32) : UInt64 :=
  ((0 * 1) ||| (let y10 : UInt8 := 200; 0))

/-- Sample 43 of seed 12. -/
def sample43 (x0 : UInt32) (x1 : UInt32) (x2 : Bool) : UInt16 :=
  1

/-- Sample 54 of seed 12. -/
def sample54 (x0 : Bool) : UInt8 :=
  0

/-- Sample 91 of seed 12. -/
def sample91 (x0 : Bool) : UInt64 :=
  7

/-- Sample 93 of seed 12. -/
def sample93 (x0 : Bool) (x1 : USize) : UInt64 :=
  1

/-- Sample 116 of seed 12. -/
def sample116 (x0 : UInt16) (x1 : UInt8) : UInt16 :=
  x0

/-- Sample 121 of seed 12. -/
def sample121 (x0 : Bool) : UInt16 :=
  (65535 ||| 1)

end CertiLeanTest.Corpus.RandomSeed12

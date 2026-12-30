/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Scalar programs from seed 8

Keep the functions used by the assembly and source checks, including
their callees. The entry points are listed in `packages/Asm/scripts/random.tsv`.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Corpus.Random

/-- Sample 1 of seed 8. -/
def sample01 (x0 : UInt8) (x1 : Option UInt32) : UInt64 :=
  ((match x1 with | some y1 => 200 | none => 1) - (18446744073709551615 * 200))

/-- Sample 5 of seed 8. -/
def sample05 (x0 : UInt32) (x1 : Bool) : USize :=
  (if x0 < (if x0 == 1 then x0 else x0) then (200 - 0) else (if x1 then 0 else 200))

/-- Sample 10 of seed 8. -/
def sample10 (x0 : UInt64) : UInt64 :=
  (1 + (x0 ^^^ x0))

/-- Sample 15 of seed 8. -/
def sample15 (x0 : Option UInt32) : UInt32 :=
  1

/-- Sample 16 of seed 8. -/
def sample16 (x0 : Nat) (x1 : Nat) : Nat :=
  x1

/-- Sample 30 of seed 8. -/
def sample30 (x0 : Bool) : Bool :=
  x0

/-- Sample 34 of seed 8. -/
def sample34 (x0 : UInt64) (x1 : Option UInt32) (x2 : Nat) : UInt8 :=
  (if x0 < (match x1 with | some y10 => x0 | none => 7) then 200 else (let y11 : UInt16 := 0; 200))

/-- Sample 37 of seed 8. -/
def sample37 (x0 : UInt32) (x1 : USize) : UInt8 :=
  ((sample34 (200) (none) (255)) - 0)

/-- Sample 39 of seed 8. -/
def sample39 (x0 : Bool) (x1 : UInt64) : UInt8 :=
  255

end CertiLeanTest.Corpus.Random

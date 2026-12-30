/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Scalar programs from seed 9

Keep the functions used by the assembly and source checks, including
their callees. The entry points are listed in `packages/Asm/scripts/random.tsv`.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Corpus.RandomSeed9

/-- Sample 2 of seed 9. -/
def sample02 (x0 : Nat) : UInt8 :=
  ((if true then 200 else 0) * (0 - 1))

/-- Sample 8 of seed 9. -/
def sample08 (x0 : Bool) (x1 : UInt64) : USize :=
  1

/-- Sample 18 of seed 9. -/
def sample18 (x0 : Option UInt32) : UInt64 :=
  200

/-- Sample 20 of seed 9. -/
def sample20 (x0 : USize) : UInt8 :=
  (7 + 0)

/-- Sample 21 of seed 9. -/
def sample21 (x0 : Bool) : UInt64 :=
  200

/-- Sample 27 of seed 9. -/
def sample27 (x0 : Option UInt32) : UInt64 :=
  (let y11 : UInt32 := 7; (if y11 < (if y11 < y11 then y11 else y11) then (let y12 : USize := 1; 18446744073709551615) else (sample18 (some 7))))

/-- Sample 29 of seed 9. -/
def sample29 (x0 : UInt8) : Bool :=
  (let y14 : UInt16 := 65535; (let y15 : Bool := true; (y15 : Bool)))

/-- Sample 36 of seed 9. -/
def sample36 (x0 : Option UInt32) (x1 : UInt8) : UInt32 :=
  7

/-- Sample 52 of seed 9. -/
def sample52 (x0 : Bool) (x1 : UInt64) : Bool :=
  (if x1 < (x1 * x1) then (let y20 : UInt64 := 0; x0) else (if x1 < 200 then x0 else x0))

/-- Sample 58 of seed 9. -/
def sample58 (x0 : UInt32) : UInt64 :=
  (1 * 7)

/-- Sample 60 of seed 9. -/
def sample60 (x0 : USize) (x1 : UInt16) : USize :=
  (let y24 : Nat := (let y25 : UInt32 := 200; 1180591620717411303424); x0)

/-- Sample 75 of seed 9. -/
def sample75 (x0 : UInt8) : UInt8 :=
  7

/-- Sample 82 of seed 9. -/
def sample82 (x0 : USize) : UInt32 :=
  (let y33 : UInt8 := (sample02 (4294967296)); ((sample36 (some 7) (255)) * (let y34 : Nat := 1180591620717411303424; 200)))

/-- Sample 83 of seed 9. -/
def sample83 (x0 : UInt64) (x1 : UInt32) : Bool :=
  (x0 < (sample27 ((if x1 < 1 then none else some 7))) : Bool)

/-- Sample 90 of seed 9. -/
def sample90 (x0 : UInt64) (x1 : UInt32) : Bool :=
  (sample83 (x0) (0))

/-- Sample 117 of seed 9. -/
def sample117 (x0 : UInt16) : Bool :=
  true

end CertiLeanTest.Corpus.RandomSeed9

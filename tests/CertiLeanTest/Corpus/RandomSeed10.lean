/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Scalar programs from seed 10

Keep the functions used by the assembly and source checks, including
their callees. The entry points are listed in `packages/Asm/scripts/random.tsv`.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Corpus.RandomSeed10

/-- Sample 2 of seed 10. -/
def sample02 (x0 : UInt16) (x1 : UInt64) : Bool :=
  true

/-- Sample 10 of seed 10. -/
def sample10 (x0 : Option UInt32) (x1 : UInt16) : UInt16 :=
  (match x0 with | some y5 => (x1 * 65535) | none => (match x0 with | some y6 => 200 | none => x1))

/-- Sample 12 of seed 10. -/
def sample12 (x0 : UInt64) (x1 : USize) : UInt8 :=
  255

/-- Sample 14 of seed 10. -/
def sample14 (x0 : Bool) : UInt16 :=
  65535

/-- Sample 26 of seed 10. -/
def sample26 (x0 : Nat) (x1 : UInt16) : UInt32 :=
  (let y11 : UInt64 := 200; 7)

/-- Sample 45 of seed 10. -/
def sample45 (x0 : Option UInt32) (x1 : USize) (x2 : Bool) : UInt32 :=
  (sample26 (65536) (200))

/-- Sample 48 of seed 10. -/
def sample48 (x0 : UInt8) (x1 : UInt32) : UInt16 :=
  (if x0 == 1 then (200 + 0) else 200)

/-- Sample 58 of seed 10. -/
def sample58 (x0 : UInt32) : USize :=
  (if x0 == 200 then (let y26 : UInt32 := (sample45 (none) (0) (true)); (let y27 : USize := 4294967295; 1)) else 7)

/-- Sample 62 of seed 10. -/
def sample62 (x0 : UInt16) (x1 : UInt16) : UInt8 :=
  (let y29 : USize := (let y30 : Nat := 0; 4294967295); (sample12 (7) (y29)))

/-- Sample 63 of seed 10. -/
def sample63 (x0 : Bool) : UInt8 :=
  (let y31 : UInt64 := 200; (if y31 < y31 then 1 else 200))

/-- Sample 79 of seed 10. -/
def sample79 (x0 : UInt64) (x1 : UInt32) : UInt8 :=
  7

/-- Sample 80 of seed 10. -/
def sample80 (x0 : UInt16) (x1 : UInt32) : Bool :=
  (if x0 < x0 then (x1 == 0 : Bool) else (sample02 ((let y32 : USize := 4294967295; 0)) ((7 ^^^ 0))))

/-- Sample 94 of seed 10. -/
def sample94 (x0 : UInt16) : UInt64 :=
  (let y36 : UInt8 := 200; (if y36 < (sample79 (7) (200)) then (if y36 < 7 then 1 else 0) else (let y37 : UInt16 := x0; 7)))

end CertiLeanTest.Corpus.RandomSeed10

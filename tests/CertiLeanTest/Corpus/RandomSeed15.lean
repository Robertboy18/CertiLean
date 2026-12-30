/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# Scalar programs from seed 15

Keep the functions used by the assembly and source checks, including
their callees. The entry points are listed in `packages/Asm/scripts/random.tsv`.
-/

set_option linter.unusedVariables false

namespace CertiLeanTest.Corpus.RandomSeed15

/-- Sample 8 of seed 15. -/
def sample08 (x0 : USize) : Bool :=
  false

/-- Sample 9 of seed 15. -/
def sample09 (x0 : UInt8) : UInt64 :=
  7

/-- Sample 24 of seed 15. -/
def sample24 (x0 : UInt16) (x1 : UInt8) (x2 : USize) : Nat :=
  7

/-- Sample 26 of seed 15. -/
def sample26 (x0 : Bool) (x1 : Nat) : Bool :=
  (!x0 : Bool)

/-- Sample 32 of seed 15. -/
def sample32 (x0 : Bool) (x1 : UInt32) (x2 : UInt32) : UInt16 :=
  0

/-- Sample 37 of seed 15. -/
def sample37 (x0 : Option UInt32) : Bool :=
  (let y11 : Nat := (255 + 1); (false : Bool))

/-- Sample 40 of seed 15. -/
def sample40 (x0 : UInt8) : UInt16 :=
  ((65535 ||| 1) * (let y13 : UInt32 := 200; 7))

/-- Sample 52 of seed 15. -/
def sample52 (x0 : UInt16) (x1 : UInt32) (x2 : UInt8) : UInt64 :=
  (sample09 ((255 - 200)))

/-- Sample 54 of seed 15. -/
def sample54 (x0 : Bool) : USize :=
  (let y19 : USize := (if false then 1 else 200); 1)

/-- Sample 72 of seed 15. -/
def sample72 (x0 : UInt16) : UInt32 :=
  (7 ||| 0)

/-- Sample 77 of seed 15. -/
def sample77 (x0 : UInt64) (x1 : Bool) : UInt8 :=
  200

/-- Sample 79 of seed 15. -/
def sample79 (x0 : UInt16) (x1 : UInt32) : UInt16 :=
  (if x1 == 0 then x0 else (let y32 : UInt8 := 7; (65535 &&& x0)))

/-- Sample 80 of seed 15. -/
def sample80 (x0 : USize) : UInt8 :=
  (sample77 ((let y33 : Bool := (x0 == 4294967295 : Bool); (sample52 (0) (200) (255)))) ((sample26 ((let y34 : UInt64 := 18446744073709551615; true)) ((sample24 (7) (200) (x0))))))

/-- Sample 82 of seed 15. -/
def sample82 (x0 : USize) (x1 : UInt8) : Bool :=
  (let y35 : USize := (let y36 : Bool := true; (7 - 4294967295)); (sample37 (none)))

/-- Sample 106 of seed 15. -/
def sample106 (x0 : Bool) : UInt64 :=
  (1 &&& (sample09 (200)))

/-- Sample 109 of seed 15. -/
def sample109 (x0 : UInt64) : UInt8 :=
  (1 &&& 1)

end CertiLeanTest.Corpus.RandomSeed15

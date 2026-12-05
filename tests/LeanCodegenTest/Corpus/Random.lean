/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A random sample of typed Lean functions

Generated at random from seed 8 (40 samples); do not edit by hand.
The functions take parameters among the fixed-width scalar types, `Bool`, `Nat` and
`Option UInt32`, and combine literals, `if`, `match` on an option, `let`, fixed-width
arithmetic, `toNat` and calls of earlier samples. They are inputs of `lake exe certify`.
The module imports only `Init`.
-/

set_option linter.unusedVariables false

namespace LeanCodegenTest.Corpus.Random

/-- Sample 0 of seed 8. -/
def sample00 (x0 : Bool) : UInt64 :=
  (if x0 then 18446744073709551615 else 1)

/-- Sample 1 of seed 8. -/
def sample01 (x0 : UInt8) (x1 : Option UInt32) : UInt64 :=
  ((match x1 with | some y1 => 200 | none => 1) - (18446744073709551615 * 200))

/-- Sample 2 of seed 8. -/
def sample02 (x0 : Nat) (x1 : UInt16) : Bool :=
  true

/-- Sample 3 of seed 8. -/
def sample03 (x0 : Nat) (x1 : UInt16) : Bool :=
  false

/-- Sample 4 of seed 8. -/
def sample04 (x0 : UInt16) : UInt64 :=
  (let y2 : USize := ((if x0 == 1 then 4294967295 else 200) + (4294967295 * 7)); ((18446744073709551615 + 7) - (sample01 (255) (none))))

/-- Sample 5 of seed 8. -/
def sample05 (x0 : UInt32) (x1 : Bool) : USize :=
  (if x0 < (if x0 == 1 then x0 else x0) then (200 - 0) else (if x1 then 0 else 200))

/-- Sample 6 of seed 8. -/
def sample06 (x0 : UInt32) (x1 : Nat) : UInt16 :=
  (200 &&& 0)

/-- Sample 7 of seed 8. -/
def sample07 (x0 : UInt16) (x1 : USize) (x2 : UInt16) : UInt8 :=
  0

/-- Sample 8 of seed 8. -/
def sample08 (x0 : Bool) (x1 : UInt32) (x2 : Option UInt32) : Bool :=
  (if !x0 then x0 else false)

/-- Sample 9 of seed 8. -/
def sample09 (x0 : Bool) (x1 : UInt8) : Bool :=
  (sample02 ((2 + 1)) ((0 &&& 0)))

/-- Sample 10 of seed 8. -/
def sample10 (x0 : UInt64) : UInt64 :=
  (1 + (x0 ^^^ x0))

/-- Sample 11 of seed 8. -/
def sample11 (x0 : UInt64) (x1 : UInt8) : UInt16 :=
  200

/-- Sample 12 of seed 8. -/
def sample12 (x0 : UInt16) : UInt16 :=
  0

/-- Sample 13 of seed 8. -/
def sample13 (x0 : Nat) (x1 : UInt16) : Bool :=
  (sample03 (x0) ((sample06 (4294967295) ((if x1 < 200 then x0 else x0)))))

/-- Sample 14 of seed 8. -/
def sample14 (x0 : Bool) (x1 : USize) : Bool :=
  x0

/-- Sample 15 of seed 8. -/
def sample15 (x0 : Option UInt32) : UInt32 :=
  1

/-- Sample 16 of seed 8. -/
def sample16 (x0 : Nat) (x1 : Nat) : Nat :=
  x1

/-- Sample 17 of seed 8. -/
def sample17 (x0 : UInt64) (x1 : Option UInt32) : Nat :=
  (if x0 == 0 then (sample16 ((sample16 (42) (42))) ((sample16 (42) (65536)))) else (let y3 : UInt16 := (1 &&& 1); (1 : USize).toNat))

/-- Sample 18 of seed 8. -/
def sample18 (x0 : Option UInt32) (x1 : UInt16) : Nat :=
  65536

/-- Sample 19 of seed 8. -/
def sample19 (x0 : UInt32) : Nat :=
  (if x0 < (sample15 (some 7)) then (sample17 ((if x0 < 0 then 7 else 0)) ((if x0 < 0 then none else none))) else 7)

/-- Sample 20 of seed 8. -/
def sample20 (x0 : Bool) (x1 : Bool) : UInt8 :=
  (sample07 ((let y4 : UInt32 := (let y5 : UInt64 := 0; 0); (if y4 == 7 then 1 else 0))) ((if true then (7 ^^^ 7) else (sample05 (0) (x0)))) ((sample06 ((let y6 : UInt64 := 1; 1)) (4294967296))))

/-- Sample 21 of seed 8. -/
def sample21 (x0 : Option UInt32) : USize :=
  (match x0 with | some y7 => ((7 &&& 4294967295) * 200) | none => (sample05 ((4294967295 ||| 7)) ((false : Bool))))

/-- Sample 22 of seed 8. -/
def sample22 (x0 : Option UInt32) : Bool :=
  false

/-- Sample 23 of seed 8. -/
def sample23 (x0 : UInt8) : Nat :=
  255

/-- Sample 24 of seed 8. -/
def sample24 (x0 : UInt8) (x1 : UInt32) : Nat :=
  2

/-- Sample 25 of seed 8. -/
def sample25 (x0 : UInt32) (x1 : Nat) : USize :=
  (if x0 == 4294967295 then 7 else 7)

/-- Sample 26 of seed 8. -/
def sample26 (x0 : Option UInt32) : Nat :=
  (match x0 with | some y8 => 255 | none => 255)

/-- Sample 27 of seed 8. -/
def sample27 (x0 : Bool) (x1 : UInt8) : Bool :=
  x0

/-- Sample 28 of seed 8. -/
def sample28 (x0 : UInt64) : USize :=
  ((let y9 : Bool := false; 0) ||| (sample21 (some 7)))

/-- Sample 29 of seed 8. -/
def sample29 (x0 : USize) (x1 : USize) : UInt64 :=
  (sample00 ((x0 == 4294967295 : Bool)))

/-- Sample 30 of seed 8. -/
def sample30 (x0 : Bool) : Bool :=
  x0

/-- Sample 31 of seed 8. -/
def sample31 (x0 : Nat) (x1 : UInt64) (x2 : UInt32) : Nat :=
  (if x2 < x2 then x0 else 0)

/-- Sample 32 of seed 8. -/
def sample32 (x0 : Option UInt32) : Bool :=
  (if true then true else false)

/-- Sample 33 of seed 8. -/
def sample33 (x0 : UInt8) (x1 : UInt8) : Nat :=
  (if x0 == 0 then 1 else 1180591620717411303424)

/-- Sample 34 of seed 8. -/
def sample34 (x0 : UInt64) (x1 : Option UInt32) (x2 : Nat) : UInt8 :=
  (if x0 < (match x1 with | some y10 => x0 | none => 7) then 200 else (let y11 : UInt16 := 0; 200))

/-- Sample 35 of seed 8. -/
def sample35 (x0 : USize) (x1 : USize) : USize :=
  ((sample21 (none)) - 200)

/-- Sample 36 of seed 8. -/
def sample36 (x0 : Bool) : UInt16 :=
  (((7 ||| 65535) ^^^ 1) * (let y12 : USize := (4294967295 - 1); (65535 ^^^ 1)))

/-- Sample 37 of seed 8. -/
def sample37 (x0 : UInt32) (x1 : USize) : UInt8 :=
  ((sample34 (200) (none) (255)) - 0)

/-- Sample 38 of seed 8. -/
def sample38 (x0 : Nat) : Bool :=
  (true : Bool)

/-- Sample 39 of seed 8. -/
def sample39 (x0 : Bool) (x1 : UInt64) : UInt8 :=
  255

end LeanCodegenTest.Corpus.Random

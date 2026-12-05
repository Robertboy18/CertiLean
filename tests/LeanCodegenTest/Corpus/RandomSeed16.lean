/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A random sample of typed Lean functions

Generated at random from seed 16 (125 samples); do not edit by hand.
The functions take parameters among the fixed-width scalar types, `Bool`, `Nat` and
`Option UInt32`, and combine literals, `if`, `match` on an option, `let`, fixed-width
arithmetic, `toNat` and calls of earlier samples. They are inputs of `lake exe certify`.
The module imports only `Init`.
-/

set_option linter.unusedVariables false

namespace LeanCodegenTest.Corpus.RandomSeed16

/-- Sample 0 of seed 16. -/
def sample00 (x0 : Option UInt32) (x1 : Option UInt32) : UInt32 :=
  (if false then (let y1 : UInt8 := 7; 7) else (4294967295 - 7))

/-- Sample 1 of seed 16. -/
def sample01 (x0 : UInt64) : USize :=
  1

/-- Sample 2 of seed 16. -/
def sample02 (x0 : UInt8) (x1 : Option UInt32) (x2 : Option UInt32) : USize :=
  (let y2 : Nat := 65536; 200)

/-- Sample 3 of seed 16. -/
def sample03 (x0 : UInt32) (x1 : USize) : USize :=
  x1

/-- Sample 4 of seed 16. -/
def sample04 (x0 : Bool) : UInt16 :=
  7

/-- Sample 5 of seed 16. -/
def sample05 (x0 : Option UInt32) (x1 : UInt16) : UInt16 :=
  (sample04 ((match x0 with | some y3 => (match x0 with | some y4 => false | none => true) | none => (if x1 < 7 then true else true))))

/-- Sample 6 of seed 16. -/
def sample06 (x0 : Bool) (x1 : Option UInt32) : USize :=
  (sample03 ((sample00 ((if true then x1 else x1)) ((if true then some 7 else x1)))) (((let y5 : UInt8 := 0; 1) + (match x1 with | some y6 => 200 | none => 200))))

/-- Sample 7 of seed 16. -/
def sample07 (x0 : Option UInt32) (x1 : USize) : UInt8 :=
  0

/-- Sample 8 of seed 16. -/
def sample08 (x0 : Nat) : Bool :=
  (true : Bool)

/-- Sample 9 of seed 16. -/
def sample09 (x0 : Nat) : Bool :=
  false

/-- Sample 10 of seed 16. -/
def sample10 (x0 : Option UInt32) : UInt64 :=
  (let y7 : UInt16 := 1; 200)

/-- Sample 11 of seed 16. -/
def sample11 (x0 : UInt64) (x1 : Nat) : UInt16 :=
  (let y8 : Nat := (200 : UInt8).toNat; 0)

/-- Sample 12 of seed 16. -/
def sample12 (x0 : USize) : Bool :=
  (x0 < (x0 ||| 7) : Bool)

/-- Sample 13 of seed 16. -/
def sample13 (x0 : Option UInt32) : UInt8 :=
  (if false then (if false then 200 else 7) else (let y9 : UInt16 := 200; 1))

/-- Sample 14 of seed 16. -/
def sample14 (x0 : UInt8) : UInt16 :=
  (0 - (if x0 < x0 then 65535 else 0))

/-- Sample 15 of seed 16. -/
def sample15 (x0 : UInt64) (x1 : Option UInt32) (x2 : Option UInt32) : UInt32 :=
  (1 ^^^ 0)

/-- Sample 16 of seed 16. -/
def sample16 (x0 : UInt8) : UInt8 :=
  (sample07 ((if x0 < 1 then some 7 else none)) ((if x0 < x0 then 4294967295 else 1)))

/-- Sample 17 of seed 16. -/
def sample17 (x0 : UInt32) : Nat :=
  1

/-- Sample 18 of seed 16. -/
def sample18 (x0 : Nat) (x1 : USize) : UInt8 :=
  (let y10 : UInt32 := 200; 1)

/-- Sample 19 of seed 16. -/
def sample19 (x0 : UInt64) : UInt64 :=
  (if x0 < (sample10 (none)) then (x0 * x0) else (if x0 == 200 then 200 else 0))

/-- Sample 20 of seed 16. -/
def sample20 (x0 : UInt8) : UInt16 :=
  (let y11 : Bool := (sample12 ((0 + 0))); (1 ||| (65535 + 65535)))

/-- Sample 21 of seed 16. -/
def sample21 (x0 : Option UInt32) (x1 : UInt32) : USize :=
  ((1 + 4294967295) ||| 7)

/-- Sample 22 of seed 16. -/
def sample22 (x0 : Option UInt32) (x1 : Bool) : UInt8 :=
  255

/-- Sample 23 of seed 16. -/
def sample23 (x0 : UInt8) (x1 : UInt16) : UInt8 :=
  ((1 * x0) * (if x0 < 200 then x0 else 200))

/-- Sample 24 of seed 16. -/
def sample24 (x0 : UInt16) (x1 : USize) (x2 : UInt8) : UInt32 :=
  (7 * 1)

/-- Sample 25 of seed 16. -/
def sample25 (x0 : UInt64) : Nat :=
  (0 + 1)

/-- Sample 26 of seed 16. -/
def sample26 (x0 : UInt16) : Nat :=
  (let y12 : UInt8 := 200; (if y12 < (if y12 == 255 then y12 else 7) then (sample17 (1)) else 1))

/-- Sample 27 of seed 16. -/
def sample27 (x0 : UInt8) : Bool :=
  (x0 < 7 : Bool)

/-- Sample 28 of seed 16. -/
def sample28 (x0 : Bool) (x1 : Bool) : Nat :=
  (let y13 : UInt64 := 0; (200 : USize).toNat)

/-- Sample 29 of seed 16. -/
def sample29 (x0 : Nat) (x1 : UInt16) (x2 : UInt32) : Bool :=
  (if x1 < x1 then false else false)

/-- Sample 30 of seed 16. -/
def sample30 (x0 : Option UInt32) : UInt16 :=
  (match x0 with | some y14 => 7 | none => 1)

/-- Sample 31 of seed 16. -/
def sample31 (x0 : Nat) (x1 : UInt8) : UInt64 :=
  1

/-- Sample 32 of seed 16. -/
def sample32 (x0 : UInt32) (x1 : UInt8) : UInt16 :=
  (sample05 (none) ((let y15 : USize := (0 * 200); 7)))

/-- Sample 33 of seed 16. -/
def sample33 (x0 : Bool) (x1 : Bool) : Nat :=
  (42 + 1)

/-- Sample 34 of seed 16. -/
def sample34 (x0 : USize) : UInt32 :=
  0

/-- Sample 35 of seed 16. -/
def sample35 (x0 : UInt8) (x1 : USize) : Bool :=
  (x0 < 255 : Bool)

/-- Sample 36 of seed 16. -/
def sample36 (x0 : Bool) : UInt64 :=
  1

/-- Sample 37 of seed 16. -/
def sample37 (x0 : UInt16) (x1 : Bool) : UInt32 :=
  1

/-- Sample 38 of seed 16. -/
def sample38 (x0 : UInt16) (x1 : UInt64) (x2 : UInt16) : USize :=
  (1 ||| 4294967295)

/-- Sample 39 of seed 16. -/
def sample39 (x0 : UInt32) (x1 : UInt64) (x2 : UInt32) : Nat :=
  (4294967296 + 1)

/-- Sample 40 of seed 16. -/
def sample40 (x0 : UInt64) (x1 : UInt64) (x2 : UInt32) : UInt64 :=
  (if x2 < x2 then (sample10 ((if x2 < 1 then none else none))) else x1)

/-- Sample 41 of seed 16. -/
def sample41 (x0 : UInt32) : UInt16 :=
  (sample20 ((sample22 (some 7) (true))))

/-- Sample 42 of seed 16. -/
def sample42 (x0 : USize) (x1 : Nat) (x2 : UInt32) : UInt32 :=
  x2

/-- Sample 43 of seed 16. -/
def sample43 (x0 : UInt32) (x1 : Nat) : UInt16 :=
  ((sample11 (1) (x1)) ||| (200 ||| 0))

/-- Sample 44 of seed 16. -/
def sample44 (x0 : UInt64) : UInt64 :=
  x0

/-- Sample 45 of seed 16. -/
def sample45 (x0 : UInt32) : UInt32 :=
  x0

/-- Sample 46 of seed 16. -/
def sample46 (x0 : USize) (x1 : UInt8) : Nat :=
  65536

/-- Sample 47 of seed 16. -/
def sample47 (x0 : Bool) : UInt8 :=
  (let y16 : USize := 7; (0 ||| 1))

/-- Sample 48 of seed 16. -/
def sample48 (x0 : UInt8) (x1 : UInt64) : UInt8 :=
  (x0 * x0)

/-- Sample 49 of seed 16. -/
def sample49 (x0 : Bool) (x1 : Option UInt32) : UInt16 :=
  65535

/-- Sample 50 of seed 16. -/
def sample50 (x0 : USize) (x1 : UInt64) : UInt8 :=
  1

/-- Sample 51 of seed 16. -/
def sample51 (x0 : USize) (x1 : USize) : Bool :=
  (x1 < 7 : Bool)

/-- Sample 52 of seed 16. -/
def sample52 (x0 : Option UInt32) (x1 : Bool) : Nat :=
  1180591620717411303424

/-- Sample 53 of seed 16. -/
def sample53 (x0 : Bool) (x1 : USize) : UInt8 :=
  ((if x0 then 7 else 0) * (200 ^^^ 7))

/-- Sample 54 of seed 16. -/
def sample54 (x0 : UInt64) (x1 : USize) : Bool :=
  (x1 == 7 : Bool)

/-- Sample 55 of seed 16. -/
def sample55 (x0 : UInt16) : UInt16 :=
  (if x0 < x0 then (let y17 : UInt16 := 1; x0) else (let y18 : Bool := false; x0))

/-- Sample 56 of seed 16. -/
def sample56 (x0 : UInt64) (x1 : Option UInt32) (x2 : UInt8) : USize :=
  (if x0 < (if x0 < x0 then 0 else 200) then 0 else 7)

/-- Sample 57 of seed 16. -/
def sample57 (x0 : Option UInt32) : UInt32 :=
  1

/-- Sample 58 of seed 16. -/
def sample58 (x0 : UInt64) (x1 : UInt32) : UInt64 :=
  x0

/-- Sample 59 of seed 16. -/
def sample59 (x0 : UInt8) : UInt16 :=
  200

/-- Sample 60 of seed 16. -/
def sample60 (x0 : UInt32) (x1 : Bool) : UInt8 :=
  (if x1 then (sample07 (some 7) ((if x0 == 0 then 200 else 1))) else (if x0 < x0 then 1 else (if x0 < 0 then 255 else 7)))

/-- Sample 61 of seed 16. -/
def sample61 (x0 : UInt8) : Nat :=
  (7 + 1)

/-- Sample 62 of seed 16. -/
def sample62 (x0 : UInt32) : Bool :=
  (let y19 : UInt64 := ((200 * 7) ^^^ (sample10 (none))); false)

/-- Sample 63 of seed 16. -/
def sample63 (x0 : USize) (x1 : UInt32) : UInt64 :=
  200

/-- Sample 64 of seed 16. -/
def sample64 (x0 : Nat) (x1 : UInt32) : UInt32 :=
  (let y20 : UInt8 := (sample23 ((0 &&& 7)) ((200 - 7))); (if x1 < x1 then (x1 ^^^ 0) else x1))

/-- Sample 65 of seed 16. -/
def sample65 (x0 : USize) (x1 : UInt64) (x2 : UInt16) : USize :=
  (x0 &&& 7)

/-- Sample 66 of seed 16. -/
def sample66 (x0 : Option UInt32) : Bool :=
  false

/-- Sample 67 of seed 16. -/
def sample67 (x0 : USize) (x1 : UInt64) (x2 : UInt64) : Bool :=
  true

/-- Sample 68 of seed 16. -/
def sample68 (x0 : UInt64) : USize :=
  4294967295

/-- Sample 69 of seed 16. -/
def sample69 (x0 : Nat) (x1 : USize) (x2 : UInt64) : UInt16 :=
  (((let y21 : UInt64 := x2; 7) - (sample30 (none))) * ((if x2 < 7 then 200 else 7) - 200))

/-- Sample 70 of seed 16. -/
def sample70 (x0 : Bool) (x1 : UInt32) : UInt64 :=
  200

/-- Sample 71 of seed 16. -/
def sample71 (x0 : UInt16) (x1 : USize) : Nat :=
  (1 + 1)

/-- Sample 72 of seed 16. -/
def sample72 (x0 : UInt64) (x1 : UInt16) : UInt64 :=
  1

/-- Sample 73 of seed 16. -/
def sample73 (x0 : USize) : USize :=
  (let y22 : UInt8 := (if x0 < x0 then 255 else 200); (x0 ^^^ x0))

/-- Sample 74 of seed 16. -/
def sample74 (x0 : Bool) : UInt8 :=
  (1 ||| 255)

/-- Sample 75 of seed 16. -/
def sample75 (x0 : Option UInt32) (x1 : Nat) : UInt64 :=
  ((match x0 with | some y23 => 7 | none => 18446744073709551615) * (let y24 : UInt64 := 1; y24))

/-- Sample 76 of seed 16. -/
def sample76 (x0 : Option UInt32) (x1 : Option UInt32) : Bool :=
  false

/-- Sample 77 of seed 16. -/
def sample77 (x0 : USize) : UInt32 :=
  (sample57 ((if x0 == 7 then (let y25 : UInt8 := 255; some 7) else (let y26 : USize := x0; some 7))))

/-- Sample 78 of seed 16. -/
def sample78 (x0 : UInt8) : Nat :=
  ((let y27 : Nat := 1; y27) + 1)

/-- Sample 79 of seed 16. -/
def sample79 (x0 : UInt32) : UInt16 :=
  ((if x0 < x0 then 1 else 65535) * (200 - 1))

/-- Sample 80 of seed 16. -/
def sample80 (x0 : UInt16) (x1 : UInt8) : UInt8 :=
  x1

/-- Sample 81 of seed 16. -/
def sample81 (x0 : Nat) (x1 : Nat) : USize :=
  0

/-- Sample 82 of seed 16. -/
def sample82 (x0 : UInt32) (x1 : Option UInt32) : Bool :=
  false

/-- Sample 83 of seed 16. -/
def sample83 (x0 : UInt16) (x1 : UInt8) : Nat :=
  2

/-- Sample 84 of seed 16. -/
def sample84 (x0 : Nat) : Bool :=
  true

/-- Sample 85 of seed 16. -/
def sample85 (x0 : Option UInt32) : UInt8 :=
  (if false then (255 - 1) else 7)

/-- Sample 86 of seed 16. -/
def sample86 (x0 : Nat) (x1 : Option UInt32) : UInt32 :=
  0

/-- Sample 87 of seed 16. -/
def sample87 (x0 : Nat) : Bool :=
  (sample67 (1) ((if true then 1 else 1)) (1))

/-- Sample 88 of seed 16. -/
def sample88 (x0 : Nat) (x1 : Option UInt32) : USize :=
  ((if false then 200 else 7) ^^^ 4294967295)

/-- Sample 89 of seed 16. -/
def sample89 (x0 : UInt16) : USize :=
  (sample02 ((let y28 : USize := (let y29 : UInt16 := x0; 7); 1)) ((if x0 < (let y30 : UInt16 := x0; 0) then some 7 else (let y31 : UInt64 := 200; some 7))) (some 7))

/-- Sample 90 of seed 16. -/
def sample90 (x0 : Option UInt32) (x1 : Option UInt32) (x2 : UInt64) : UInt16 :=
  (if x2 == 18446744073709551615 then (let y32 : UInt16 := 200; y32) else (match x0 with | some y33 => 200 | none => 0))

/-- Sample 91 of seed 16. -/
def sample91 (x0 : UInt32) (x1 : UInt16) : UInt64 :=
  18446744073709551615

/-- Sample 92 of seed 16. -/
def sample92 (x0 : UInt8) (x1 : USize) : UInt32 :=
  (200 - 200)

/-- Sample 93 of seed 16. -/
def sample93 (x0 : UInt64) (x1 : Option UInt32) (x2 : Option UInt32) : UInt8 :=
  (if x0 < x0 then (if x0 < 18446744073709551615 then (let y34 : USize := 4294967295; 0) else (7 ||| 255)) else (if x0 == 1 then (match x1 with | some y35 => 7 | none => 200) else (let y36 : UInt16 := 65535; 255)))

/-- Sample 94 of seed 16. -/
def sample94 (x0 : Option UInt32) : USize :=
  (let y37 : UInt16 := (sample04 (true)); (1 * 200))

/-- Sample 95 of seed 16. -/
def sample95 (x0 : UInt64) (x1 : Nat) : UInt32 :=
  200

/-- Sample 96 of seed 16. -/
def sample96 (x0 : Bool) (x1 : UInt16) (x2 : USize) : USize :=
  (let y38 : UInt16 := x1; 200)

/-- Sample 97 of seed 16. -/
def sample97 (x0 : UInt8) (x1 : UInt32) (x2 : UInt16) : Bool :=
  (if x0 < (x0 &&& x0) then false else true)

/-- Sample 98 of seed 16. -/
def sample98 (x0 : UInt64) (x1 : Bool) (x2 : UInt64) : UInt8 :=
  (7 * 7)

/-- Sample 99 of seed 16. -/
def sample99 (x0 : UInt8) (x1 : Option UInt32) : UInt32 :=
  (let y39 : USize := (if x0 == 200 then (sample56 (200) (some 7) (x0)) else 7); (7 + (sample57 (x1))))

/-- Sample 100 of seed 16. -/
def sample100 (x0 : UInt16) : Nat :=
  ((sample44 (200)) : UInt64).toNat

/-- Sample 101 of seed 16. -/
def sample101 (x0 : UInt64) (x1 : Nat) : Nat :=
  x1

/-- Sample 102 of seed 16. -/
def sample102 (x0 : Nat) : UInt8 :=
  (let y40 : USize := 1; 1)

/-- Sample 103 of seed 16. -/
def sample103 (x0 : UInt16) (x1 : UInt8) : UInt32 :=
  200

/-- Sample 104 of seed 16. -/
def sample104 (x0 : UInt32) (x1 : Option UInt32) : UInt16 :=
  (sample41 (((match x1 with | some y41 => y41 | none => 1) * 0)))

/-- Sample 105 of seed 16. -/
def sample105 (x0 : USize) (x1 : UInt8) : UInt8 :=
  x1

/-- Sample 106 of seed 16. -/
def sample106 (x0 : Option UInt32) (x1 : UInt32) (x2 : USize) : USize :=
  (x2 ^^^ (200 ||| x2))

/-- Sample 107 of seed 16. -/
def sample107 (x0 : UInt32) (x1 : UInt64) : Nat :=
  42

/-- Sample 108 of seed 16. -/
def sample108 (x0 : UInt8) (x1 : Nat) (x2 : Bool) : UInt8 :=
  1

/-- Sample 109 of seed 16. -/
def sample109 (x0 : USize) : UInt8 :=
  0

/-- Sample 110 of seed 16. -/
def sample110 (x0 : UInt16) (x1 : UInt64) (x2 : Nat) : Nat :=
  (if x1 == 200 then (if x0 == 65535 then (x2 + 1) else x2) else (let y42 : Nat := (let y43 : Bool := false; 2); (0 + 1)))

/-- Sample 111 of seed 16. -/
def sample111 (x0 : Bool) (x1 : Option UInt32) (x2 : Option UInt32) : UInt8 :=
  (sample108 (1) ((1 + 1)) ((sample12 (0))))

/-- Sample 112 of seed 16. -/
def sample112 (x0 : Option UInt32) : Bool :=
  false

/-- Sample 113 of seed 16. -/
def sample113 (x0 : UInt16) : Bool :=
  (x0 < (x0 - 0) : Bool)

/-- Sample 114 of seed 16. -/
def sample114 (x0 : UInt8) (x1 : UInt32) : UInt64 :=
  18446744073709551615

/-- Sample 115 of seed 16. -/
def sample115 (x0 : Nat) (x1 : USize) : Nat :=
  2

/-- Sample 116 of seed 16. -/
def sample116 (x0 : UInt16) : UInt64 :=
  (let y44 : UInt32 := 1; 200)

/-- Sample 117 of seed 16. -/
def sample117 (x0 : Nat) (x1 : Bool) : UInt8 :=
  (if x1 then 0 else 200)

/-- Sample 118 of seed 16. -/
def sample118 (x0 : Bool) : Bool :=
  (true : Bool)

/-- Sample 119 of seed 16. -/
def sample119 (x0 : UInt16) : Bool :=
  false

/-- Sample 120 of seed 16. -/
def sample120 (x0 : Nat) (x1 : UInt32) (x2 : UInt64) : Bool :=
  false

/-- Sample 121 of seed 16. -/
def sample121 (x0 : UInt32) (x1 : Nat) : UInt64 :=
  7

/-- Sample 122 of seed 16. -/
def sample122 (x0 : Option UInt32) : Nat :=
  42

/-- Sample 123 of seed 16. -/
def sample123 (x0 : UInt16) (x1 : UInt64) : UInt32 :=
  0

/-- Sample 124 of seed 16. -/
def sample124 (x0 : USize) (x1 : UInt16) : USize :=
  4294967295

end LeanCodegenTest.Corpus.RandomSeed16

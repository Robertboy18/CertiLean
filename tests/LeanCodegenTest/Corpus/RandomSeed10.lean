/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A random sample of typed Lean functions

Generated at random from seed 10 (125 samples); do not edit by hand.
The functions take parameters among the fixed-width scalar types, `Bool`, `Nat` and
`Option UInt32`, and combine literals, `if`, `match` on an option, `let`, fixed-width
arithmetic, `toNat` and calls of earlier samples. They are inputs of `lake exe certify`.
The module imports only `Init`.
-/

set_option linter.unusedVariables false

namespace LeanCodegenTest.Corpus.RandomSeed10

/-- Sample 0 of seed 10. -/
def sample00 (x0 : UInt8) (x1 : Nat) (x2 : Option UInt32) : USize :=
  1

/-- Sample 1 of seed 10. -/
def sample01 (x0 : Option UInt32) (x1 : USize) : Bool :=
  false

/-- Sample 2 of seed 10. -/
def sample02 (x0 : UInt16) (x1 : UInt64) : Bool :=
  true

/-- Sample 3 of seed 10. -/
def sample03 (x0 : Bool) (x1 : Nat) (x2 : Nat) : UInt32 :=
  (let y1 : Bool := x0; (let y2 : UInt64 := (if true then 1 else 1); 4294967295))

/-- Sample 4 of seed 10. -/
def sample04 (x0 : UInt64) (x1 : Bool) : Bool :=
  (!x1 : Bool)

/-- Sample 5 of seed 10. -/
def sample05 (x0 : UInt64) : UInt64 :=
  x0

/-- Sample 6 of seed 10. -/
def sample06 (x0 : UInt16) (x1 : UInt32) (x2 : Nat) : USize :=
  (let y3 : UInt8 := (if x0 == 1 then 7 else 200); (7 - 1))

/-- Sample 7 of seed 10. -/
def sample07 (x0 : UInt32) (x1 : UInt16) (x2 : USize) : UInt64 :=
  (sample05 ((7 * 200)))

/-- Sample 8 of seed 10. -/
def sample08 (x0 : UInt8) : USize :=
  7

/-- Sample 9 of seed 10. -/
def sample09 (x0 : UInt16) : UInt32 :=
  (let y4 : UInt64 := (1 ^^^ 18446744073709551615); 4294967295)

/-- Sample 10 of seed 10. -/
def sample10 (x0 : Option UInt32) (x1 : UInt16) : UInt16 :=
  (match x0 with | some y5 => (x1 * 65535) | none => (match x0 with | some y6 => 200 | none => x1))

/-- Sample 11 of seed 10. -/
def sample11 (x0 : UInt16) (x1 : UInt32) : UInt8 :=
  ((7 ||| (7 &&& 255)) - (let y7 : Bool := (sample01 (none) (4294967295)); (0 + 7)))

/-- Sample 12 of seed 10. -/
def sample12 (x0 : UInt64) (x1 : USize) : UInt8 :=
  255

/-- Sample 13 of seed 10. -/
def sample13 (x0 : UInt16) (x1 : USize) (x2 : UInt32) : Bool :=
  false

/-- Sample 14 of seed 10. -/
def sample14 (x0 : Bool) : UInt16 :=
  65535

/-- Sample 15 of seed 10. -/
def sample15 (x0 : Nat) : UInt16 :=
  7

/-- Sample 16 of seed 10. -/
def sample16 (x0 : Nat) (x1 : Option UInt32) : Bool :=
  false

/-- Sample 17 of seed 10. -/
def sample17 (x0 : UInt8) : UInt16 :=
  ((0 + 7) ^^^ (1 &&& 7))

/-- Sample 18 of seed 10. -/
def sample18 (x0 : USize) (x1 : Option UInt32) : USize :=
  (x0 * (sample06 (65535) (200) (1)))

/-- Sample 19 of seed 10. -/
def sample19 (x0 : Bool) (x1 : Nat) (x2 : UInt32) : USize :=
  (if x2 < x2 then 200 else 4294967295)

/-- Sample 20 of seed 10. -/
def sample20 (x0 : UInt64) : UInt16 :=
  0

/-- Sample 21 of seed 10. -/
def sample21 (x0 : UInt16) : UInt64 :=
  (0 ||| 200)

/-- Sample 22 of seed 10. -/
def sample22 (x0 : Bool) : Nat :=
  (0 + 1)

/-- Sample 23 of seed 10. -/
def sample23 (x0 : UInt8) (x1 : UInt8) (x2 : Bool) : Nat :=
  (sample22 ((if x1 < 0 then false else x2)))

/-- Sample 24 of seed 10. -/
def sample24 (x0 : Bool) (x1 : UInt8) (x2 : UInt32) : Nat :=
  ((1 : USize).toNat + 1)

/-- Sample 25 of seed 10. -/
def sample25 (x0 : Nat) (x1 : Bool) : USize :=
  (let y8 : UInt8 := (let y9 : UInt8 := (let y10 : Bool := false; 7); (if y9 < y9 then y9 else y9)); 0)

/-- Sample 26 of seed 10. -/
def sample26 (x0 : Nat) (x1 : UInt16) : UInt32 :=
  (let y11 : UInt64 := 200; 7)

/-- Sample 27 of seed 10. -/
def sample27 (x0 : UInt32) : Nat :=
  (65535 : UInt16).toNat

/-- Sample 28 of seed 10. -/
def sample28 (x0 : UInt16) (x1 : Nat) : Nat :=
  x1

/-- Sample 29 of seed 10. -/
def sample29 (x0 : USize) (x1 : UInt16) : UInt32 :=
  ((if x0 < (x0 ^^^ x0) then 7 else 1) - (200 ||| (if x1 < x1 then 0 else 7)))

/-- Sample 30 of seed 10. -/
def sample30 (x0 : Option UInt32) (x1 : UInt32) : UInt8 :=
  1

/-- Sample 31 of seed 10. -/
def sample31 (x0 : UInt64) : UInt64 :=
  ((if x0 < 1 then x0 else (sample21 (1))) &&& (if x0 < x0 then (let y12 : UInt8 := 200; 200) else (sample07 (0) (1) (7))))

/-- Sample 32 of seed 10. -/
def sample32 (x0 : UInt32) (x1 : UInt16) : UInt64 :=
  1

/-- Sample 33 of seed 10. -/
def sample33 (x0 : UInt16) (x1 : USize) : UInt16 :=
  x0

/-- Sample 34 of seed 10. -/
def sample34 (x0 : Bool) (x1 : UInt8) (x2 : USize) : Bool :=
  (sample02 ((sample10 (none) ((let y13 : UInt16 := 7; 200)))) ((if x1 == 200 then (1 - 0) else (let y14 : UInt64 := 1; y14))))

/-- Sample 35 of seed 10. -/
def sample35 (x0 : UInt8) : UInt64 :=
  ((let y15 : UInt64 := (sample32 (4294967295) (200)); 7) ^^^ 1)

/-- Sample 36 of seed 10. -/
def sample36 (x0 : Option UInt32) : UInt8 :=
  (255 ||| (sample11 ((1 + 0)) (200)))

/-- Sample 37 of seed 10. -/
def sample37 (x0 : Option UInt32) : Nat :=
  ((if false then (match x0 with | some y16 => 2 | none => 2) else (match x0 with | some y17 => 7 | none => 2)) + 1)

/-- Sample 38 of seed 10. -/
def sample38 (x0 : UInt64) (x1 : Option UInt32) : Bool :=
  (let y18 : UInt8 := ((1 ||| 0) - (match x1 with | some y19 => 1 | none => 0)); (sample02 ((1 - 7)) (x0)))

/-- Sample 39 of seed 10. -/
def sample39 (x0 : Option UInt32) : UInt64 :=
  7

/-- Sample 40 of seed 10. -/
def sample40 (x0 : UInt8) (x1 : Nat) (x2 : USize) : UInt64 :=
  (if x2 == 0 then 0 else 200)

/-- Sample 41 of seed 10. -/
def sample41 (x0 : UInt16) : Nat :=
  (if x0 < (if x0 == 200 then 1 else x0) then (200 : USize).toNat else 1180591620717411303424)

/-- Sample 42 of seed 10. -/
def sample42 (x0 : Option UInt32) : UInt16 :=
  (200 &&& 7)

/-- Sample 43 of seed 10. -/
def sample43 (x0 : Option UInt32) (x1 : UInt8) (x2 : Bool) : Bool :=
  x2

/-- Sample 44 of seed 10. -/
def sample44 (x0 : UInt64) : UInt32 :=
  (if x0 < x0 then (let y20 : UInt8 := 0; (if x0 < 200 then 7 else 0)) else (sample26 ((let y21 : UInt32 := 0; 2)) ((sample14 (true)))))

/-- Sample 45 of seed 10. -/
def sample45 (x0 : Option UInt32) (x1 : USize) (x2 : Bool) : UInt32 :=
  (sample26 (65536) (200))

/-- Sample 46 of seed 10. -/
def sample46 (x0 : Option UInt32) (x1 : Nat) : UInt64 :=
  18446744073709551615

/-- Sample 47 of seed 10. -/
def sample47 (x0 : Bool) : UInt32 :=
  4294967295

/-- Sample 48 of seed 10. -/
def sample48 (x0 : UInt8) (x1 : UInt32) : UInt16 :=
  (if x0 == 1 then (200 + 0) else 200)

/-- Sample 49 of seed 10. -/
def sample49 (x0 : UInt16) : UInt16 :=
  (((sample17 (200)) - (let y22 : Bool := false; x0)) &&& (let y23 : Nat := (sample22 (true)); (sample42 (none))))

/-- Sample 50 of seed 10. -/
def sample50 (x0 : UInt64) (x1 : Bool) (x2 : Bool) : Nat :=
  ((sample23 (200) (1) (x2)) + 1)

/-- Sample 51 of seed 10. -/
def sample51 (x0 : UInt16) (x1 : Nat) (x2 : UInt16) : UInt16 :=
  x0

/-- Sample 52 of seed 10. -/
def sample52 (x0 : UInt64) (x1 : USize) : Bool :=
  false

/-- Sample 53 of seed 10. -/
def sample53 (x0 : Bool) : Nat :=
  (let y24 : Bool := x0; ((let y25 : USize := 1; y25) : USize).toNat)

/-- Sample 54 of seed 10. -/
def sample54 (x0 : UInt16) (x1 : UInt32) : UInt8 :=
  1

/-- Sample 55 of seed 10. -/
def sample55 (x0 : Option UInt32) : Bool :=
  (if true then false else false)

/-- Sample 56 of seed 10. -/
def sample56 (x0 : UInt32) (x1 : Option UInt32) : Bool :=
  false

/-- Sample 57 of seed 10. -/
def sample57 (x0 : UInt16) (x1 : USize) : Bool :=
  (x0 == 7 : Bool)

/-- Sample 58 of seed 10. -/
def sample58 (x0 : UInt32) : USize :=
  (if x0 == 200 then (let y26 : UInt32 := (sample45 (none) (0) (true)); (let y27 : USize := 4294967295; 1)) else 7)

/-- Sample 59 of seed 10. -/
def sample59 (x0 : Option UInt32) (x1 : Bool) : UInt32 :=
  7

/-- Sample 60 of seed 10. -/
def sample60 (x0 : UInt16) : Bool :=
  (sample56 ((0 * (7 ^^^ 200))) ((if x0 == 200 then some 7 else (let y28 : UInt32 := 4294967295; some 7))))

/-- Sample 61 of seed 10. -/
def sample61 (x0 : UInt64) : UInt64 :=
  x0

/-- Sample 62 of seed 10. -/
def sample62 (x0 : UInt16) (x1 : UInt16) : UInt8 :=
  (let y29 : USize := (let y30 : Nat := 0; 4294967295); (sample12 (7) (y29)))

/-- Sample 63 of seed 10. -/
def sample63 (x0 : Bool) : UInt8 :=
  (let y31 : UInt64 := 200; (if y31 < y31 then 1 else 200))

/-- Sample 64 of seed 10. -/
def sample64 (x0 : USize) (x1 : UInt8) : UInt64 :=
  0

/-- Sample 65 of seed 10. -/
def sample65 (x0 : Nat) (x1 : Nat) : USize :=
  (sample00 (255) ((sample28 ((65535 ||| 200)) (x0))) (none))

/-- Sample 66 of seed 10. -/
def sample66 (x0 : UInt8) (x1 : UInt32) (x2 : UInt8) : UInt16 :=
  (sample14 (false))

/-- Sample 67 of seed 10. -/
def sample67 (x0 : UInt8) (x1 : Option UInt32) : UInt32 :=
  1

/-- Sample 68 of seed 10. -/
def sample68 (x0 : UInt64) : Bool :=
  true

/-- Sample 69 of seed 10. -/
def sample69 (x0 : Option UInt32) (x1 : Nat) (x2 : UInt16) : Nat :=
  x1

/-- Sample 70 of seed 10. -/
def sample70 (x0 : Option UInt32) (x1 : USize) : Nat :=
  4294967296

/-- Sample 71 of seed 10. -/
def sample71 (x0 : UInt8) (x1 : Bool) : UInt8 :=
  x0

/-- Sample 72 of seed 10. -/
def sample72 (x0 : UInt16) : Nat :=
  (sample24 (true) ((if x0 < (if x0 == 7 then 65535 else 65535) then (200 * 0) else (if x0 == 65535 then 0 else 200))) ((sample45 (none) (4294967295) ((x0 == 1 : Bool)))))

/-- Sample 73 of seed 10. -/
def sample73 (x0 : Bool) : UInt64 :=
  7

/-- Sample 74 of seed 10. -/
def sample74 (x0 : Bool) : UInt8 :=
  (sample11 (0) ((sample45 (none) (4294967295) (x0))))

/-- Sample 75 of seed 10. -/
def sample75 (x0 : Nat) (x1 : Option UInt32) (x2 : Bool) : Bool :=
  true

/-- Sample 76 of seed 10. -/
def sample76 (x0 : UInt64) (x1 : Bool) : UInt32 :=
  200

/-- Sample 77 of seed 10. -/
def sample77 (x0 : Option UInt32) : UInt16 :=
  7

/-- Sample 78 of seed 10. -/
def sample78 (x0 : Nat) : UInt8 :=
  1

/-- Sample 79 of seed 10. -/
def sample79 (x0 : UInt64) (x1 : UInt32) : UInt8 :=
  7

/-- Sample 80 of seed 10. -/
def sample80 (x0 : UInt16) (x1 : UInt32) : Bool :=
  (if x0 < x0 then (x1 == 0 : Bool) else (sample02 ((let y32 : USize := 4294967295; 0)) ((7 ^^^ 0))))

/-- Sample 81 of seed 10. -/
def sample81 (x0 : UInt16) (x1 : USize) : Bool :=
  (let y33 : UInt64 := 7; false)

/-- Sample 82 of seed 10. -/
def sample82 (x0 : Nat) : UInt8 :=
  7

/-- Sample 83 of seed 10. -/
def sample83 (x0 : Bool) : UInt16 :=
  65535

/-- Sample 84 of seed 10. -/
def sample84 (x0 : Nat) (x1 : UInt64) (x2 : Option UInt32) : UInt64 :=
  x1

/-- Sample 85 of seed 10. -/
def sample85 (x0 : UInt16) (x1 : UInt32) (x2 : UInt64) : UInt32 :=
  0

/-- Sample 86 of seed 10. -/
def sample86 (x0 : Nat) (x1 : UInt8) : Nat :=
  x0

/-- Sample 87 of seed 10. -/
def sample87 (x0 : UInt64) : UInt64 :=
  ((if x0 < 1 then x0 else 7) ||| x0)

/-- Sample 88 of seed 10. -/
def sample88 (x0 : UInt32) : Nat :=
  4294967296

/-- Sample 89 of seed 10. -/
def sample89 (x0 : Nat) (x1 : Option UInt32) : UInt32 :=
  (sample67 (255) ((if false then x1 else x1)))

/-- Sample 90 of seed 10. -/
def sample90 (x0 : Option UInt32) : USize :=
  0

/-- Sample 91 of seed 10. -/
def sample91 (x0 : UInt32) (x1 : UInt64) (x2 : Bool) : USize :=
  (if x1 < x1 then 0 else 1)

/-- Sample 92 of seed 10. -/
def sample92 (x0 : UInt16) (x1 : UInt8) : UInt16 :=
  (let y34 : UInt16 := (if x0 == 0 then (if x0 < x0 then x0 else 0) else (sample51 (7) (2) (x0))); ((let y35 : USize := 200; 65535) - y34))

/-- Sample 93 of seed 10. -/
def sample93 (x0 : Bool) : UInt8 :=
  (if false then (7 + 1) else 1)

/-- Sample 94 of seed 10. -/
def sample94 (x0 : UInt16) : UInt64 :=
  (let y36 : UInt8 := 200; (if y36 < (sample79 (7) (200)) then (if y36 < 7 then 1 else 0) else (let y37 : UInt16 := x0; 7)))

/-- Sample 95 of seed 10. -/
def sample95 (x0 : UInt16) (x1 : Bool) : Nat :=
  1180591620717411303424

/-- Sample 96 of seed 10. -/
def sample96 (x0 : Bool) (x1 : UInt16) : UInt64 :=
  ((if x1 < x1 then 200 else 18446744073709551615) ||| (if x1 < x1 then 200 else 0))

/-- Sample 97 of seed 10. -/
def sample97 (x0 : UInt16) (x1 : UInt32) : Bool :=
  false

/-- Sample 98 of seed 10. -/
def sample98 (x0 : UInt64) (x1 : UInt16) (x2 : Nat) : UInt64 :=
  ((if x1 < x1 then 18446744073709551615 else x0) + (x0 ^^^ x0))

/-- Sample 99 of seed 10. -/
def sample99 (x0 : Bool) (x1 : Option UInt32) (x2 : Bool) : UInt64 :=
  18446744073709551615

/-- Sample 100 of seed 10. -/
def sample100 (x0 : UInt32) (x1 : USize) : UInt16 :=
  (1 ||| 7)

/-- Sample 101 of seed 10. -/
def sample101 (x0 : Option UInt32) (x1 : Bool) : UInt8 :=
  (let y38 : Bool := x1; 255)

/-- Sample 102 of seed 10. -/
def sample102 (x0 : USize) (x1 : Bool) (x2 : UInt32) : Nat :=
  42

/-- Sample 103 of seed 10. -/
def sample103 (x0 : Option UInt32) (x1 : Nat) : Nat :=
  1180591620717411303424

/-- Sample 104 of seed 10. -/
def sample104 (x0 : Option UInt32) (x1 : Option UInt32) : UInt32 :=
  (let y39 : UInt32 := (sample89 (0) (none)); (sample03 (true) (0) (7)))

/-- Sample 105 of seed 10. -/
def sample105 (x0 : Bool) (x1 : Option UInt32) (x2 : Nat) : Nat :=
  x2

/-- Sample 106 of seed 10. -/
def sample106 (x0 : Nat) (x1 : UInt8) : Bool :=
  (x1 < 1 : Bool)

/-- Sample 107 of seed 10. -/
def sample107 (x0 : Nat) (x1 : Nat) : Bool :=
  (sample04 ((if true then (sample05 (0)) else 18446744073709551615)) ((false : Bool)))

/-- Sample 108 of seed 10. -/
def sample108 (x0 : UInt16) (x1 : UInt32) (x2 : Bool) : UInt64 :=
  ((let y40 : Nat := 1180591620717411303424; (let y41 : UInt8 := 7; 1)) &&& 1)

/-- Sample 109 of seed 10. -/
def sample109 (x0 : UInt16) (x1 : Nat) (x2 : UInt16) : UInt64 :=
  (200 ^^^ 0)

/-- Sample 110 of seed 10. -/
def sample110 (x0 : UInt8) : USize :=
  (sample58 ((sample104 ((let y42 : UInt8 := x0; some 7)) (some 7))))

/-- Sample 111 of seed 10. -/
def sample111 (x0 : Nat) (x1 : Bool) : UInt64 :=
  18446744073709551615

/-- Sample 112 of seed 10. -/
def sample112 (x0 : UInt16) (x1 : UInt64) : UInt16 :=
  (let y43 : Nat := 255; x0)

/-- Sample 113 of seed 10. -/
def sample113 (x0 : UInt16) (x1 : Nat) : UInt64 :=
  (1 + 1)

/-- Sample 114 of seed 10. -/
def sample114 (x0 : Nat) (x1 : Nat) : Nat :=
  x1

/-- Sample 115 of seed 10. -/
def sample115 (x0 : UInt8) (x1 : Nat) : Bool :=
  false

/-- Sample 116 of seed 10. -/
def sample116 (x0 : UInt16) : UInt8 :=
  ((if x0 < x0 then 1 else 7) + (if x0 == 200 then 7 else 200))

/-- Sample 117 of seed 10. -/
def sample117 (x0 : Option UInt32) (x1 : Option UInt32) (x2 : UInt8) : UInt16 :=
  1

/-- Sample 118 of seed 10. -/
def sample118 (x0 : UInt64) (x1 : Option UInt32) (x2 : Option UInt32) : UInt16 :=
  200

/-- Sample 119 of seed 10. -/
def sample119 (x0 : UInt32) (x1 : USize) : UInt8 :=
  200

/-- Sample 120 of seed 10. -/
def sample120 (x0 : Option UInt32) : UInt8 :=
  (let y44 : USize := 4294967295; (if y44 < (y44 * 0) then (7 ^^^ 7) else (let y45 : UInt32 := 0; 200)))

/-- Sample 121 of seed 10. -/
def sample121 (x0 : UInt64) (x1 : Nat) (x2 : UInt8) : USize :=
  1

/-- Sample 122 of seed 10. -/
def sample122 (x0 : USize) (x1 : UInt8) : UInt8 :=
  x1

/-- Sample 123 of seed 10. -/
def sample123 (x0 : UInt8) : UInt8 :=
  x0

/-- Sample 124 of seed 10. -/
def sample124 (x0 : UInt16) (x1 : USize) : UInt64 :=
  18446744073709551615

end LeanCodegenTest.Corpus.RandomSeed10

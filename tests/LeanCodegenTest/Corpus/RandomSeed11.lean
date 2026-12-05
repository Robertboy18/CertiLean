/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A random sample of typed Lean functions

Generated at random from seed 11 (125 samples); do not edit by hand.
The functions take parameters among the fixed-width scalar types, `Bool`, `Nat` and
`Option UInt32`, and combine literals, `if`, `match` on an option, `let`, fixed-width
arithmetic, `toNat` and calls of earlier samples. They are inputs of `lake exe certify`.
The module imports only `Init`.
-/

set_option linter.unusedVariables false

namespace LeanCodegenTest.Corpus.RandomSeed11

/-- Sample 0 of seed 11. -/
def sample00 (x0 : Option UInt32) (x1 : Option UInt32) : USize :=
  ((let y1 : UInt8 := (let y2 : UInt8 := 255; 0); (match x1 with | some y3 => 4294967295 | none => 1)) &&& (1 + (200 + 7)))

/-- Sample 1 of seed 11. -/
def sample01 (x0 : UInt64) (x1 : UInt64) : Bool :=
  (if x1 == 200 then (if x1 < x0 then false else true) else true)

/-- Sample 2 of seed 11. -/
def sample02 (x0 : UInt16) (x1 : USize) : UInt64 :=
  0

/-- Sample 3 of seed 11. -/
def sample03 (x0 : UInt64) : UInt16 :=
  200

/-- Sample 4 of seed 11. -/
def sample04 (x0 : Nat) (x1 : Nat) : UInt8 :=
  7

/-- Sample 5 of seed 11. -/
def sample05 (x0 : USize) : UInt32 :=
  200

/-- Sample 6 of seed 11. -/
def sample06 (x0 : UInt32) : UInt16 :=
  0

/-- Sample 7 of seed 11. -/
def sample07 (x0 : Option UInt32) (x1 : UInt32) : Bool :=
  (x1 < (match x0 with | some y4 => (let y5 : UInt8 := 7; 4294967295) | none => (if x1 < x1 then x1 else x1)) : Bool)

/-- Sample 8 of seed 11. -/
def sample08 (x0 : Bool) : Nat :=
  (if x0 then (255 + 1) else (65535 : UInt16).toNat)

/-- Sample 9 of seed 11. -/
def sample09 (x0 : UInt32) (x1 : Nat) : UInt16 :=
  (let y6 : Nat := (sample08 ((sample01 (200) (200)))); (0 + 1))

/-- Sample 10 of seed 11. -/
def sample10 (x0 : USize) (x1 : Nat) : Nat :=
  ((sample08 (false)) + 1)

/-- Sample 11 of seed 11. -/
def sample11 (x0 : UInt16) (x1 : USize) (x2 : UInt64) : UInt16 :=
  x0

/-- Sample 12 of seed 11. -/
def sample12 (x0 : UInt8) : UInt8 :=
  (0 ||| x0)

/-- Sample 13 of seed 11. -/
def sample13 (x0 : UInt32) (x1 : UInt8) : UInt8 :=
  (sample12 ((if x0 < x0 then x1 else x1)))

/-- Sample 14 of seed 11. -/
def sample14 (x0 : UInt32) : Nat :=
  (sample10 ((200 + 4294967295)) (65536))

/-- Sample 15 of seed 11. -/
def sample15 (x0 : UInt8) (x1 : UInt16) : UInt8 :=
  7

/-- Sample 16 of seed 11. -/
def sample16 (x0 : Bool) (x1 : Nat) : Bool :=
  (true : Bool)

/-- Sample 17 of seed 11. -/
def sample17 (x0 : UInt8) (x1 : USize) (x2 : UInt16) : UInt64 :=
  1

/-- Sample 18 of seed 11. -/
def sample18 (x0 : Option UInt32) : Nat :=
  (match x0 with | some y7 => 42 | none => 7)

/-- Sample 19 of seed 11. -/
def sample19 (x0 : UInt32) (x1 : Bool) (x2 : Option UInt32) : UInt64 :=
  (1 * 200)

/-- Sample 20 of seed 11. -/
def sample20 (x0 : UInt64) : UInt64 :=
  x0

/-- Sample 21 of seed 11. -/
def sample21 (x0 : UInt32) : UInt64 :=
  (if x0 < x0 then 200 else (let y8 : Nat := 65536; 200))

/-- Sample 22 of seed 11. -/
def sample22 (x0 : Option UInt32) (x1 : Bool) (x2 : Option UInt32) : UInt32 :=
  0

/-- Sample 23 of seed 11. -/
def sample23 (x0 : UInt8) (x1 : USize) : USize :=
  ((x1 &&& x1) + (sample00 (some 7) (none)))

/-- Sample 24 of seed 11. -/
def sample24 (x0 : Bool) (x1 : UInt16) (x2 : UInt64) : UInt16 :=
  (sample03 ((x2 ^^^ x2)))

/-- Sample 25 of seed 11. -/
def sample25 (x0 : UInt32) (x1 : Nat) (x2 : UInt64) : UInt8 :=
  (sample15 (200) ((if x2 == 200 then 7 else 1)))

/-- Sample 26 of seed 11. -/
def sample26 (x0 : UInt16) : UInt16 :=
  (if x0 == 7 then 0 else x0)

/-- Sample 27 of seed 11. -/
def sample27 (x0 : Option UInt32) : UInt32 :=
  200

/-- Sample 28 of seed 11. -/
def sample28 (x0 : UInt64) : Nat :=
  65536

/-- Sample 29 of seed 11. -/
def sample29 (x0 : UInt32) : USize :=
  (let y9 : UInt64 := 18446744073709551615; (200 ^^^ 200))

/-- Sample 30 of seed 11. -/
def sample30 (x0 : UInt16) (x1 : UInt64) (x2 : Option UInt32) : USize :=
  (((7 * 200) ||| (sample29 (1))) ||| (let y10 : USize := (1 &&& 200); (0 + y10)))

/-- Sample 31 of seed 11. -/
def sample31 (x0 : Nat) (x1 : UInt16) (x2 : Option UInt32) : UInt8 :=
  ((sample15 ((match x2 with | some y11 => 1 | none => 7)) ((sample11 (x1) (1) (200)))) &&& 1)

/-- Sample 32 of seed 11. -/
def sample32 (x0 : UInt8) : UInt16 :=
  (sample09 (7) (255))

/-- Sample 33 of seed 11. -/
def sample33 (x0 : Option UInt32) : UInt8 :=
  (if false then (200 ||| 0) else (match x0 with | some y12 => 255 | none => 1))

/-- Sample 34 of seed 11. -/
def sample34 (x0 : UInt64) (x1 : UInt64) (x2 : UInt32) : UInt16 :=
  1

/-- Sample 35 of seed 11. -/
def sample35 (x0 : Bool) (x1 : UInt64) : UInt16 :=
  (let y13 : UInt16 := 1; 7)

/-- Sample 36 of seed 11. -/
def sample36 (x0 : UInt16) (x1 : Nat) : Nat :=
  (sample10 ((sample00 (none) (none))) (x1))

/-- Sample 37 of seed 11. -/
def sample37 (x0 : Bool) : USize :=
  (if true then 4294967295 else (1 &&& 1))

/-- Sample 38 of seed 11. -/
def sample38 (x0 : USize) : Bool :=
  true

/-- Sample 39 of seed 11. -/
def sample39 (x0 : Option UInt32) : UInt8 :=
  7

/-- Sample 40 of seed 11. -/
def sample40 (x0 : Option UInt32) (x1 : Nat) : USize :=
  (0 * (let y14 : UInt64 := 200; 7))

/-- Sample 41 of seed 11. -/
def sample41 (x0 : Nat) (x1 : UInt64) : USize :=
  0

/-- Sample 42 of seed 11. -/
def sample42 (x0 : UInt16) (x1 : Nat) : USize :=
  (7 * (sample40 ((let y15 : UInt16 := 65535; some 7)) ((let y16 : UInt64 := 1; 1))))

/-- Sample 43 of seed 11. -/
def sample43 (x0 : USize) (x1 : Option UInt32) : UInt8 :=
  7

/-- Sample 44 of seed 11. -/
def sample44 (x0 : UInt8) (x1 : UInt64) (x2 : USize) : Bool :=
  (x0 < (1 ||| 200) : Bool)

/-- Sample 45 of seed 11. -/
def sample45 (x0 : UInt8) (x1 : UInt16) (x2 : UInt16) : Bool :=
  (x0 < 200 : Bool)

/-- Sample 46 of seed 11. -/
def sample46 (x0 : UInt16) : UInt32 :=
  4294967295

/-- Sample 47 of seed 11. -/
def sample47 (x0 : Nat) (x1 : UInt16) (x2 : Option UInt32) : Nat :=
  x0

/-- Sample 48 of seed 11. -/
def sample48 (x0 : UInt32) (x1 : Nat) : UInt64 :=
  (18446744073709551615 ||| 0)

/-- Sample 49 of seed 11. -/
def sample49 (x0 : Option UInt32) (x1 : Nat) : UInt32 :=
  7

/-- Sample 50 of seed 11. -/
def sample50 (x0 : USize) (x1 : Option UInt32) (x2 : USize) : USize :=
  (4294967295 * x2)

/-- Sample 51 of seed 11. -/
def sample51 (x0 : Bool) : Bool :=
  false

/-- Sample 52 of seed 11. -/
def sample52 (x0 : UInt64) : UInt64 :=
  (let y17 : UInt8 := (sample39 (none)); (if y17 < (let y18 : Nat := 0; y17) then x0 else x0))

/-- Sample 53 of seed 11. -/
def sample53 (x0 : UInt32) (x1 : USize) : Bool :=
  (if x1 < 4294967295 then false else false)

/-- Sample 54 of seed 11. -/
def sample54 (x0 : UInt64) (x1 : USize) : Nat :=
  (let y19 : USize := 1; 0)

/-- Sample 55 of seed 11. -/
def sample55 (x0 : UInt8) : UInt32 :=
  (4294967295 + (if x0 < x0 then 200 else 200))

/-- Sample 56 of seed 11. -/
def sample56 (x0 : UInt64) (x1 : Bool) : UInt32 :=
  (if !x1 then (let y20 : UInt64 := x0; 200) else 1)

/-- Sample 57 of seed 11. -/
def sample57 (x0 : Bool) (x1 : USize) (x2 : UInt32) : UInt64 :=
  (if x2 == 0 then ((sample20 (7)) ||| (if x0 then 18446744073709551615 else 0)) else (7 ^^^ (let y21 : UInt32 := 7; 7)))

/-- Sample 58 of seed 11. -/
def sample58 (x0 : Bool) : Bool :=
  x0

/-- Sample 59 of seed 11. -/
def sample59 (x0 : USize) (x1 : Option UInt32) (x2 : Bool) : UInt16 :=
  (7 ||| 200)

/-- Sample 60 of seed 11. -/
def sample60 (x0 : Nat) (x1 : UInt64) (x2 : Bool) : Nat :=
  ((let y22 : UInt8 := 200; 42) + 1)

/-- Sample 61 of seed 11. -/
def sample61 (x0 : UInt64) : USize :=
  4294967295

/-- Sample 62 of seed 11. -/
def sample62 (x0 : USize) : UInt8 :=
  (255 + 0)

/-- Sample 63 of seed 11. -/
def sample63 (x0 : UInt16) (x1 : Bool) : UInt8 :=
  1

/-- Sample 64 of seed 11. -/
def sample64 (x0 : Nat) : UInt16 :=
  ((1 * (0 ^^^ 65535)) * ((if true then 200 else 65535) ^^^ (0 * 0)))

/-- Sample 65 of seed 11. -/
def sample65 (x0 : Nat) (x1 : UInt32) : UInt16 :=
  (sample32 (1))

/-- Sample 66 of seed 11. -/
def sample66 (x0 : Nat) (x1 : USize) : UInt32 :=
  200

/-- Sample 67 of seed 11. -/
def sample67 (x0 : UInt16) (x1 : USize) : Bool :=
  (let y23 : UInt8 := 200; true)

/-- Sample 68 of seed 11. -/
def sample68 (x0 : Option UInt32) (x1 : UInt8) (x2 : Bool) : UInt8 :=
  (let y24 : USize := 1; 200)

/-- Sample 69 of seed 11. -/
def sample69 (x0 : UInt64) (x1 : Option UInt32) (x2 : UInt32) : UInt32 :=
  (sample49 ((match x1 with | some y25 => x1 | none => some 7)) ((sample10 (200) (7))))

/-- Sample 70 of seed 11. -/
def sample70 (x0 : UInt8) (x1 : UInt64) : UInt16 :=
  ((if x0 < 200 then 7 else 200) * (sample32 (1)))

/-- Sample 71 of seed 11. -/
def sample71 (x0 : UInt32) (x1 : Bool) : UInt16 :=
  ((65535 * 65535) - 65535)

/-- Sample 72 of seed 11. -/
def sample72 (x0 : UInt8) : UInt16 :=
  (if x0 == 255 then 65535 else 0)

/-- Sample 73 of seed 11. -/
def sample73 (x0 : Option UInt32) (x1 : UInt16) : Bool :=
  (x1 == 1 : Bool)

/-- Sample 74 of seed 11. -/
def sample74 (x0 : UInt64) (x1 : UInt16) : Nat :=
  ((7 : UInt16).toNat + 1)

/-- Sample 75 of seed 11. -/
def sample75 (x0 : USize) (x1 : Nat) : UInt8 :=
  (0 ^^^ (if x0 < (sample23 (200) (x0)) then (7 - 255) else 0))

/-- Sample 76 of seed 11. -/
def sample76 (x0 : UInt32) : UInt32 :=
  (x0 ^^^ (if x0 == 1 then (if x0 == 7 then x0 else x0) else x0))

/-- Sample 77 of seed 11. -/
def sample77 (x0 : UInt32) : UInt16 :=
  (0 ||| 0)

/-- Sample 78 of seed 11. -/
def sample78 (x0 : UInt8) : UInt16 :=
  200

/-- Sample 79 of seed 11. -/
def sample79 (x0 : UInt16) (x1 : Bool) : Nat :=
  (let y26 : Bool := (let y27 : Nat := 65536; x1); (sample47 (255) (1) (none)))

/-- Sample 80 of seed 11. -/
def sample80 (x0 : Bool) (x1 : UInt64) : UInt32 :=
  (if x1 < x1 then (1 ^^^ 7) else 4294967295)

/-- Sample 81 of seed 11. -/
def sample81 (x0 : Bool) : USize :=
  (((let y28 : USize := 0; 1) ^^^ (let y29 : UInt16 := 200; 4294967295)) ^^^ 7)

/-- Sample 82 of seed 11. -/
def sample82 (x0 : Bool) : UInt32 :=
  (4294967295 ^^^ (4294967295 + 7))

/-- Sample 83 of seed 11. -/
def sample83 (x0 : Bool) : USize :=
  0

/-- Sample 84 of seed 11. -/
def sample84 (x0 : Bool) (x1 : UInt64) : Nat :=
  (let y30 : UInt16 := (if x1 == 200 then (sample24 (x0) (65535) (x1)) else (0 &&& 1)); (if y30 < (y30 - y30) then (let y31 : UInt64 := 18446744073709551615; 1) else (4294967295 : USize).toNat))

/-- Sample 85 of seed 11. -/
def sample85 (x0 : USize) (x1 : Option UInt32) : UInt64 :=
  (match x1 with | some y32 => ((match x1 with | some y33 => 0 | none => 7) * 18446744073709551615) | none => ((sample21 (4294967295)) &&& (let y34 : UInt8 := 200; 1)))

/-- Sample 86 of seed 11. -/
def sample86 (x0 : Nat) (x1 : UInt8) (x2 : Option UInt32) : Bool :=
  true

/-- Sample 87 of seed 11. -/
def sample87 (x0 : USize) (x1 : Nat) (x2 : UInt64) : UInt8 :=
  (sample31 (((let y35 : Bool := false; x0) : USize).toNat) (1) (some 7))

/-- Sample 88 of seed 11. -/
def sample88 (x0 : USize) : UInt16 :=
  1

/-- Sample 89 of seed 11. -/
def sample89 (x0 : Option UInt32) : UInt64 :=
  18446744073709551615

/-- Sample 90 of seed 11. -/
def sample90 (x0 : UInt8) : UInt32 :=
  200

/-- Sample 91 of seed 11. -/
def sample91 (x0 : USize) (x1 : Bool) : UInt64 :=
  (1 - 7)

/-- Sample 92 of seed 11. -/
def sample92 (x0 : UInt64) : UInt32 :=
  (if x0 < (let y36 : UInt16 := 0; 7) then 7 else (sample27 (some 7)))

/-- Sample 93 of seed 11. -/
def sample93 (x0 : Nat) (x1 : UInt16) : UInt16 :=
  (if x1 < x1 then x1 else 7)

/-- Sample 94 of seed 11. -/
def sample94 (x0 : UInt16) (x1 : UInt64) (x2 : USize) : UInt16 :=
  (let y37 : Bool := (x1 < (if x0 < x0 then x1 else 0) : Bool); (let y38 : UInt16 := (sample88 (x2)); (if y38 < 65535 then y38 else x0)))

/-- Sample 95 of seed 11. -/
def sample95 (x0 : Bool) (x1 : Bool) (x2 : Option UInt32) : Nat :=
  1180591620717411303424

/-- Sample 96 of seed 11. -/
def sample96 (x0 : UInt32) (x1 : UInt32) : UInt8 :=
  (sample39 ((let y39 : Nat := (sample18 (some 7)); (if x1 < x0 then none else some 7))))

/-- Sample 97 of seed 11. -/
def sample97 (x0 : Bool) : UInt16 :=
  200

/-- Sample 98 of seed 11. -/
def sample98 (x0 : Option UInt32) (x1 : USize) : Nat :=
  1

/-- Sample 99 of seed 11. -/
def sample99 (x0 : UInt32) : USize :=
  (sample30 ((if x0 == 0 then (65535 ^^^ 7) else (65535 + 1))) ((let y40 : UInt16 := (sample94 (200) (0) (7)); 1)) ((if x0 < (x0 - x0) then some 7 else (if x0 < x0 then some 7 else none))))

/-- Sample 100 of seed 11. -/
def sample100 (x0 : UInt64) : UInt32 :=
  1

/-- Sample 101 of seed 11. -/
def sample101 (x0 : Option UInt32) (x1 : UInt16) : UInt16 :=
  (x1 - (65535 ^^^ 1))

/-- Sample 102 of seed 11. -/
def sample102 (x0 : Nat) (x1 : UInt64) : UInt64 :=
  (let y41 : UInt64 := (let y42 : Nat := x0; x1); (y41 * 1))

/-- Sample 103 of seed 11. -/
def sample103 (x0 : UInt64) (x1 : Nat) : UInt64 :=
  x0

/-- Sample 104 of seed 11. -/
def sample104 (x0 : USize) (x1 : UInt8) : USize :=
  (x0 &&& x0)

/-- Sample 105 of seed 11. -/
def sample105 (x0 : UInt32) : Bool :=
  true

/-- Sample 106 of seed 11. -/
def sample106 (x0 : UInt8) : UInt32 :=
  ((0 ^^^ 7) * (let y43 : UInt64 := 0; 1))

/-- Sample 107 of seed 11. -/
def sample107 (x0 : UInt32) : UInt8 :=
  (255 &&& 1)

/-- Sample 108 of seed 11. -/
def sample108 (x0 : USize) (x1 : Bool) (x2 : Option UInt32) : Bool :=
  x1

/-- Sample 109 of seed 11. -/
def sample109 (x0 : Option UInt32) (x1 : Nat) (x2 : UInt32) : UInt64 :=
  (let y44 : UInt8 := 255; (if y44 < (sample62 (0)) then (let y45 : USize := 7; 0) else (sample48 (x2) (x1))))

/-- Sample 110 of seed 11. -/
def sample110 (x0 : Nat) : UInt64 :=
  200

/-- Sample 111 of seed 11. -/
def sample111 (x0 : Bool) (x1 : USize) : UInt64 :=
  (let y46 : UInt64 := (let y47 : UInt32 := (let y48 : USize := x1; 200); (7 ||| 18446744073709551615)); (if x1 == 7 then (y46 * 7) else y46))

/-- Sample 112 of seed 11. -/
def sample112 (x0 : UInt8) : UInt8 :=
  x0

/-- Sample 113 of seed 11. -/
def sample113 (x0 : UInt32) (x1 : Option UInt32) : UInt64 :=
  0

/-- Sample 114 of seed 11. -/
def sample114 (x0 : UInt64) (x1 : UInt16) (x2 : UInt8) : USize :=
  (((1 + 4294967295) &&& (200 * 0)) + 1)

/-- Sample 115 of seed 11. -/
def sample115 (x0 : UInt64) (x1 : USize) : Bool :=
  (if x1 < x1 then true else false)

/-- Sample 116 of seed 11. -/
def sample116 (x0 : Bool) (x1 : UInt16) : UInt8 :=
  (let y49 : Bool := (let y50 : UInt16 := 1; x0); 7)

/-- Sample 117 of seed 11. -/
def sample117 (x0 : USize) (x1 : Bool) : Bool :=
  (let y51 : Bool := x1; (let y52 : UInt8 := (if x0 < x0 then 255 else 200); false))

/-- Sample 118 of seed 11. -/
def sample118 (x0 : UInt8) (x1 : Bool) : UInt32 :=
  (sample90 ((sample43 (7) (some 7))))

/-- Sample 119 of seed 11. -/
def sample119 (x0 : Bool) : Nat :=
  (let y53 : USize := 200; 2)

/-- Sample 120 of seed 11. -/
def sample120 (x0 : USize) (x1 : UInt32) (x2 : UInt32) : UInt16 :=
  1

/-- Sample 121 of seed 11. -/
def sample121 (x0 : UInt8) : UInt64 :=
  (let y54 : UInt32 := ((1 &&& 0) * (if x0 < x0 then 200 else 7)); ((if y54 == 7 then 1 else 200) &&& (18446744073709551615 - 200)))

/-- Sample 122 of seed 11. -/
def sample122 (x0 : USize) : Nat :=
  (if x0 < 200 then 1 else 2)

/-- Sample 123 of seed 11. -/
def sample123 (x0 : UInt8) (x1 : USize) : USize :=
  7

/-- Sample 124 of seed 11. -/
def sample124 (x0 : UInt64) (x1 : UInt16) : UInt64 :=
  x0

end LeanCodegenTest.Corpus.RandomSeed11

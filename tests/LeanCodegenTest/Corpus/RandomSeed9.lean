/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A random sample of typed Lean functions

Generated at random from seed 9 (125 samples); do not edit by hand.
The functions take parameters among the fixed-width scalar types, `Bool`, `Nat` and
`Option UInt32`, and combine literals, `if`, `match` on an option, `let`, fixed-width
arithmetic, `toNat` and calls of earlier samples. They are inputs of `lake exe certify`.
The module imports only `Init`.
-/

set_option linter.unusedVariables false

namespace LeanCodegenTest.Corpus.RandomSeed9

/-- Sample 0 of seed 9. -/
def sample00 (x0 : Bool) (x1 : USize) : UInt16 :=
  (if x1 == 4294967295 then 0 else 7)

/-- Sample 1 of seed 9. -/
def sample01 (x0 : UInt8) (x1 : Nat) (x2 : UInt32) : Bool :=
  (x0 < (if x0 < 200 then 0 else 1) : Bool)

/-- Sample 2 of seed 9. -/
def sample02 (x0 : Nat) : UInt8 :=
  ((if true then 200 else 0) * (0 - 1))

/-- Sample 3 of seed 9. -/
def sample03 (x0 : UInt16) (x1 : UInt8) : UInt8 :=
  (let y1 : UInt32 := 0; 255)

/-- Sample 4 of seed 9. -/
def sample04 (x0 : Option UInt32) : USize :=
  (match x0 with | some y2 => 0 | none => 4294967295)

/-- Sample 5 of seed 9. -/
def sample05 (x0 : UInt32) : USize :=
  (if x0 == 7 then (200 + (let y3 : UInt16 := 65535; 4294967295)) else 7)

/-- Sample 6 of seed 9. -/
def sample06 (x0 : UInt16) (x1 : Bool) (x2 : UInt16) : Nat :=
  (let y4 : UInt64 := (18446744073709551615 ^^^ (1 + 1)); 1)

/-- Sample 7 of seed 9. -/
def sample07 (x0 : USize) (x1 : UInt16) : USize :=
  x0

/-- Sample 8 of seed 9. -/
def sample08 (x0 : Bool) (x1 : UInt64) : USize :=
  1

/-- Sample 9 of seed 9. -/
def sample09 (x0 : Nat) : USize :=
  (7 * 0)

/-- Sample 10 of seed 9. -/
def sample10 (x0 : UInt32) : UInt32 :=
  (x0 - x0)

/-- Sample 11 of seed 9. -/
def sample11 (x0 : UInt8) (x1 : Bool) : UInt32 :=
  1

/-- Sample 12 of seed 9. -/
def sample12 (x0 : USize) : Bool :=
  true

/-- Sample 13 of seed 9. -/
def sample13 (x0 : Option UInt32) (x1 : UInt32) : Bool :=
  (match x0 with | some y5 => false | none => (if x1 == 1 then (if x1 < 1 then true else false) else (x1 < x1 : Bool)))

/-- Sample 14 of seed 9. -/
def sample14 (x0 : USize) (x1 : UInt16) (x2 : UInt8) : USize :=
  (((if x2 < x2 then x0 else 0) ^^^ x0) * (sample04 ((if x0 == 200 then none else some 7))))

/-- Sample 15 of seed 9. -/
def sample15 (x0 : Option UInt32) (x1 : UInt64) (x2 : UInt8) : USize :=
  0

/-- Sample 16 of seed 9. -/
def sample16 (x0 : Nat) (x1 : UInt16) : UInt8 :=
  1

/-- Sample 17 of seed 9. -/
def sample17 (x0 : UInt16) : UInt8 :=
  ((sample02 (255)) ||| 7)

/-- Sample 18 of seed 9. -/
def sample18 (x0 : Option UInt32) : UInt64 :=
  200

/-- Sample 19 of seed 9. -/
def sample19 (x0 : UInt32) (x1 : UInt16) : UInt32 :=
  (let y6 : UInt16 := (if x0 < 0 then (sample00 (false) (4294967295)) else (sample00 (true) (0))); ((0 * 4294967295) ^^^ (if x1 == 7 then 1 else 7)))

/-- Sample 20 of seed 9. -/
def sample20 (x0 : USize) : UInt8 :=
  (7 + 0)

/-- Sample 21 of seed 9. -/
def sample21 (x0 : Bool) : UInt64 :=
  200

/-- Sample 22 of seed 9. -/
def sample22 (x0 : Bool) (x1 : Nat) (x2 : Nat) : UInt16 :=
  7

/-- Sample 23 of seed 9. -/
def sample23 (x0 : Option UInt32) (x1 : Option UInt32) : USize :=
  (match x0 with | some y7 => (if y7 == 1 then (if y7 < 1 then 0 else 7) else (200 ||| 1)) | none => (sample07 (4294967295) ((let y8 : Nat := 255; 65535))))

/-- Sample 24 of seed 9. -/
def sample24 (x0 : UInt16) (x1 : Option UInt32) (x2 : UInt8) : UInt32 :=
  (let y9 : UInt8 := x2; 7)

/-- Sample 25 of seed 9. -/
def sample25 (x0 : UInt16) : USize :=
  ((4294967295 - 7) &&& 1)

/-- Sample 26 of seed 9. -/
def sample26 (x0 : Nat) (x1 : UInt32) : Nat :=
  (let y10 : USize := 0; ((sample06 (0) (false) (7)) + 1))

/-- Sample 27 of seed 9. -/
def sample27 (x0 : Option UInt32) : UInt64 :=
  (let y11 : UInt32 := 7; (if y11 < (if y11 < y11 then y11 else y11) then (let y12 : USize := 1; 18446744073709551615) else (sample18 (some 7))))

/-- Sample 28 of seed 9. -/
def sample28 (x0 : Bool) (x1 : UInt8) : UInt32 :=
  ((let y13 : USize := 0; 1) ^^^ (if x1 == 1 then 200 else 4294967295))

/-- Sample 29 of seed 9. -/
def sample29 (x0 : UInt8) : Bool :=
  (let y14 : UInt16 := 65535; (let y15 : Bool := true; (y15 : Bool)))

/-- Sample 30 of seed 9. -/
def sample30 (x0 : Option UInt32) : UInt64 :=
  1

/-- Sample 31 of seed 9. -/
def sample31 (x0 : UInt64) : Bool :=
  (sample29 (((if x0 == 7 then 200 else 200) - (sample20 (0)))))

/-- Sample 32 of seed 9. -/
def sample32 (x0 : Option UInt32) (x1 : USize) (x2 : USize) : UInt32 :=
  (sample19 ((let y16 : Bool := false; (sample10 (1)))) ((let y17 : UInt64 := 7; (if y17 < 7 then 7 else 7))))

/-- Sample 33 of seed 9. -/
def sample33 (x0 : UInt32) (x1 : UInt8) : UInt16 :=
  (if x0 < 200 then ((if x1 < 1 then 0 else 1) ^^^ (200 ||| 7)) else (let y18 : Bool := (sample31 (200)); 65535))

/-- Sample 34 of seed 9. -/
def sample34 (x0 : USize) (x1 : Option UInt32) : UInt32 :=
  ((if x0 < 1 then 200 else 7) &&& 0)

/-- Sample 35 of seed 9. -/
def sample35 (x0 : UInt32) (x1 : UInt16) : Bool :=
  false

/-- Sample 36 of seed 9. -/
def sample36 (x0 : Option UInt32) (x1 : UInt8) : UInt32 :=
  7

/-- Sample 37 of seed 9. -/
def sample37 (x0 : Option UInt32) : UInt16 :=
  7

/-- Sample 38 of seed 9. -/
def sample38 (x0 : UInt16) : USize :=
  200

/-- Sample 39 of seed 9. -/
def sample39 (x0 : UInt16) (x1 : Nat) (x2 : USize) : Bool :=
  (if x2 < x2 then true else true)

/-- Sample 40 of seed 9. -/
def sample40 (x0 : Option UInt32) (x1 : USize) : Bool :=
  (x1 < (x1 &&& (if x1 == 0 then 1 else x1)) : Bool)

/-- Sample 41 of seed 9. -/
def sample41 (x0 : Nat) (x1 : Option UInt32) : UInt8 :=
  (((7 ^^^ 255) + (if false then 255 else 7)) * (let y19 : UInt16 := 7; (if y19 == 0 then 255 else 7)))

/-- Sample 42 of seed 9. -/
def sample42 (x0 : UInt8) (x1 : Nat) : Nat :=
  x1

/-- Sample 43 of seed 9. -/
def sample43 (x0 : Nat) (x1 : Option UInt32) : USize :=
  1

/-- Sample 44 of seed 9. -/
def sample44 (x0 : UInt16) : USize :=
  0

/-- Sample 45 of seed 9. -/
def sample45 (x0 : USize) : UInt8 :=
  (if x0 == 1 then 0 else 1)

/-- Sample 46 of seed 9. -/
def sample46 (x0 : Bool) (x1 : USize) : UInt16 :=
  (sample22 (x0) (65536) (42))

/-- Sample 47 of seed 9. -/
def sample47 (x0 : UInt64) (x1 : Nat) : Bool :=
  false

/-- Sample 48 of seed 9. -/
def sample48 (x0 : UInt32) (x1 : UInt32) : Nat :=
  65536

/-- Sample 49 of seed 9. -/
def sample49 (x0 : Option UInt32) : UInt64 :=
  18446744073709551615

/-- Sample 50 of seed 9. -/
def sample50 (x0 : Nat) : UInt64 :=
  1

/-- Sample 51 of seed 9. -/
def sample51 (x0 : Bool) : Nat :=
  (sample06 (0) (x0) (65535))

/-- Sample 52 of seed 9. -/
def sample52 (x0 : Bool) (x1 : UInt64) : Bool :=
  (if x1 < (x1 * x1) then (let y20 : UInt64 := 0; x0) else (if x1 < 200 then x0 else x0))

/-- Sample 53 of seed 9. -/
def sample53 (x0 : Nat) : UInt16 :=
  65535

/-- Sample 54 of seed 9. -/
def sample54 (x0 : UInt32) : UInt64 :=
  0

/-- Sample 55 of seed 9. -/
def sample55 (x0 : USize) (x1 : UInt16) (x2 : UInt8) : UInt16 :=
  (sample22 (false) ((sample42 (1) (1))) ((0 : UInt8).toNat))

/-- Sample 56 of seed 9. -/
def sample56 (x0 : UInt64) : UInt32 :=
  (if x0 == 18446744073709551615 then (if x0 < (x0 ^^^ x0) then (7 * 1) else 7) else (let y21 : Nat := (if x0 == 1 then 0 else 0); (sample32 (none) (1) (1))))

/-- Sample 57 of seed 9. -/
def sample57 (x0 : Option UInt32) : USize :=
  ((match x0 with | some y22 => 1 | none => 200) ||| (match x0 with | some y23 => 200 | none => 4294967295))

/-- Sample 58 of seed 9. -/
def sample58 (x0 : UInt32) : UInt64 :=
  (1 * 7)

/-- Sample 59 of seed 9. -/
def sample59 (x0 : UInt16) (x1 : UInt8) : UInt16 :=
  0

/-- Sample 60 of seed 9. -/
def sample60 (x0 : USize) (x1 : UInt16) : USize :=
  (let y24 : Nat := (let y25 : UInt32 := 200; 1180591620717411303424); x0)

/-- Sample 61 of seed 9. -/
def sample61 (x0 : UInt16) : UInt8 :=
  7

/-- Sample 62 of seed 9. -/
def sample62 (x0 : UInt16) (x1 : Option UInt32) (x2 : Nat) : Bool :=
  (x0 < (let y26 : Nat := 4294967296; x0) : Bool)

/-- Sample 63 of seed 9. -/
def sample63 (x0 : Option UInt32) (x1 : UInt64) : UInt8 :=
  (match x0 with | some y27 => (if x1 == 200 then 0 else 200) | none => (7 * 1))

/-- Sample 64 of seed 9. -/
def sample64 (x0 : Option UInt32) : Nat :=
  (if false then 65536 else 255)

/-- Sample 65 of seed 9. -/
def sample65 (x0 : UInt8) (x1 : Nat) : UInt32 :=
  (if x0 == 1 then 200 else (sample34 ((if x0 == 200 then 1 else 7)) ((if x0 < 0 then some 7 else none))))

/-- Sample 66 of seed 9. -/
def sample66 (x0 : USize) (x1 : USize) : UInt64 :=
  (200 - ((if x0 < 7 then 1 else 0) * (let y28 : USize := x1; 1)))

/-- Sample 67 of seed 9. -/
def sample67 (x0 : Bool) (x1 : UInt8) (x2 : UInt32) : UInt32 :=
  x2

/-- Sample 68 of seed 9. -/
def sample68 (x0 : UInt64) : USize :=
  (sample43 (65536) (none))

/-- Sample 69 of seed 9. -/
def sample69 (x0 : USize) : Nat :=
  65536

/-- Sample 70 of seed 9. -/
def sample70 (x0 : USize) : Nat :=
  (1 : UInt16).toNat

/-- Sample 71 of seed 9. -/
def sample71 (x0 : Bool) (x1 : USize) : Nat :=
  0

/-- Sample 72 of seed 9. -/
def sample72 (x0 : USize) (x1 : UInt16) : Bool :=
  (if x0 < (sample25 ((7 ^^^ x1))) then (x0 < (4294967295 * x0) : Bool) else (sample01 ((if x1 < x1 then 0 else 0)) ((sample42 (255) (0))) ((sample24 (x1) (none) (1)))))

/-- Sample 73 of seed 9. -/
def sample73 (x0 : UInt32) : UInt16 :=
  (1 + 65535)

/-- Sample 74 of seed 9. -/
def sample74 (x0 : Bool) (x1 : Nat) : UInt8 :=
  7

/-- Sample 75 of seed 9. -/
def sample75 (x0 : UInt8) : UInt8 :=
  7

/-- Sample 76 of seed 9. -/
def sample76 (x0 : Nat) (x1 : UInt64) (x2 : Nat) : Bool :=
  true

/-- Sample 77 of seed 9. -/
def sample77 (x0 : UInt16) (x1 : Nat) (x2 : UInt32) : UInt8 :=
  255

/-- Sample 78 of seed 9. -/
def sample78 (x0 : UInt16) : Bool :=
  (let y29 : Nat := 0; false)

/-- Sample 79 of seed 9. -/
def sample79 (x0 : UInt64) : UInt64 :=
  (let y30 : USize := 7; ((sample21 (false)) ^^^ x0))

/-- Sample 80 of seed 9. -/
def sample80 (x0 : USize) : Nat :=
  (((let y31 : Bool := true; 7) * (let y32 : USize := x0; 0)) : UInt16).toNat

/-- Sample 81 of seed 9. -/
def sample81 (x0 : UInt16) (x1 : UInt64) : Nat :=
  (if x0 < 200 then 65536 else 0)

/-- Sample 82 of seed 9. -/
def sample82 (x0 : USize) : UInt32 :=
  (let y33 : UInt8 := (sample02 (4294967296)); ((sample36 (some 7) (255)) * (let y34 : Nat := 1180591620717411303424; 200)))

/-- Sample 83 of seed 9. -/
def sample83 (x0 : UInt64) (x1 : UInt32) : Bool :=
  (x0 < (sample27 ((if x1 < 1 then none else some 7))) : Bool)

/-- Sample 84 of seed 9. -/
def sample84 (x0 : UInt8) (x1 : Nat) (x2 : UInt32) : Bool :=
  (x2 < x2 : Bool)

/-- Sample 85 of seed 9. -/
def sample85 (x0 : UInt8) (x1 : UInt8) (x2 : UInt16) : UInt16 :=
  (if x2 < (let y35 : UInt16 := 0; y35) then (if x0 < x0 then 200 else x2) else x2)

/-- Sample 86 of seed 9. -/
def sample86 (x0 : Option UInt32) (x1 : Bool) : UInt64 :=
  (sample66 ((4294967295 &&& 4294967295)) ((7 * 1)))

/-- Sample 87 of seed 9. -/
def sample87 (x0 : UInt32) (x1 : Option UInt32) : UInt32 :=
  x0

/-- Sample 88 of seed 9. -/
def sample88 (x0 : Bool) (x1 : Bool) (x2 : UInt8) : UInt32 :=
  200

/-- Sample 89 of seed 9. -/
def sample89 (x0 : UInt8) (x1 : Nat) (x2 : UInt64) : Nat :=
  x1

/-- Sample 90 of seed 9. -/
def sample90 (x0 : UInt64) (x1 : UInt32) : Bool :=
  (sample83 (x0) (0))

/-- Sample 91 of seed 9. -/
def sample91 (x0 : Bool) : Nat :=
  (sample70 ((200 ||| 200)))

/-- Sample 92 of seed 9. -/
def sample92 (x0 : UInt16) (x1 : USize) : Bool :=
  (if x1 < (let y36 : UInt64 := (sample86 (some 7) (true)); (let y37 : UInt8 := 200; 7)) then (if x0 == 1 then (if x1 == 200 then false else true) else true) else (x0 < (x0 - x0) : Bool))

/-- Sample 93 of seed 9. -/
def sample93 (x0 : UInt64) (x1 : USize) (x2 : Nat) : Bool :=
  false

/-- Sample 94 of seed 9. -/
def sample94 (x0 : UInt8) (x1 : Option UInt32) (x2 : Bool) : UInt32 :=
  200

/-- Sample 95 of seed 9. -/
def sample95 (x0 : UInt8) : UInt64 :=
  (if x0 == 0 then (0 &&& 200) else (7 &&& 18446744073709551615))

/-- Sample 96 of seed 9. -/
def sample96 (x0 : UInt64) : Bool :=
  (x0 < (sample66 (200) ((if x0 < 7 then 200 else 4294967295))) : Bool)

/-- Sample 97 of seed 9. -/
def sample97 (x0 : Nat) (x1 : UInt8) : UInt16 :=
  200

/-- Sample 98 of seed 9. -/
def sample98 (x0 : Option UInt32) (x1 : Option UInt32) : USize :=
  4294967295

/-- Sample 99 of seed 9. -/
def sample99 (x0 : UInt8) (x1 : Nat) (x2 : UInt32) : UInt16 :=
  (200 ^^^ 200)

/-- Sample 100 of seed 9. -/
def sample100 (x0 : UInt64) (x1 : UInt16) : Nat :=
  42

/-- Sample 101 of seed 9. -/
def sample101 (x0 : UInt64) (x1 : UInt8) : USize :=
  4294967295

/-- Sample 102 of seed 9. -/
def sample102 (x0 : USize) : UInt8 :=
  (let y38 : USize := (let y39 : Bool := false; 7); 0)

/-- Sample 103 of seed 9. -/
def sample103 (x0 : UInt32) : Bool :=
  (if x0 < (let y40 : Bool := true; 200) then (sample76 (0) (0) (2)) else false)

/-- Sample 104 of seed 9. -/
def sample104 (x0 : UInt16) : Bool :=
  (x0 < x0 : Bool)

/-- Sample 105 of seed 9. -/
def sample105 (x0 : UInt32) (x1 : Option UInt32) : UInt8 :=
  (match x1 with | some y41 => 255 | none => 0)

/-- Sample 106 of seed 9. -/
def sample106 (x0 : Bool) (x1 : Option UInt32) (x2 : USize) : Nat :=
  ((match x1 with | some y42 => 7 | none => 65535) : UInt16).toNat

/-- Sample 107 of seed 9. -/
def sample107 (x0 : UInt64) : Nat :=
  (sample06 (1) (false) ((let y43 : USize := (200 * 1); 7)))

/-- Sample 108 of seed 9. -/
def sample108 (x0 : UInt16) (x1 : Option UInt32) (x2 : Nat) : UInt64 :=
  (let y44 : Nat := (if x0 < x0 then x2 else x2); (let y45 : UInt16 := 7; 0))

/-- Sample 109 of seed 9. -/
def sample109 (x0 : UInt8) : Nat :=
  2

/-- Sample 110 of seed 9. -/
def sample110 (x0 : Bool) : UInt32 :=
  (1 + 0)

/-- Sample 111 of seed 9. -/
def sample111 (x0 : UInt16) (x1 : Bool) : UInt16 :=
  (let y46 : USize := 1; x0)

/-- Sample 112 of seed 9. -/
def sample112 (x0 : UInt8) (x1 : USize) (x2 : Option UInt32) : Nat :=
  (4294967295 : USize).toNat

/-- Sample 113 of seed 9. -/
def sample113 (x0 : Nat) (x1 : UInt8) : UInt16 :=
  65535

/-- Sample 114 of seed 9. -/
def sample114 (x0 : UInt32) (x1 : UInt64) (x2 : UInt32) : Nat :=
  (if x2 < (1 * x0) then (if x0 < x0 then 7 else 1) else 7)

/-- Sample 115 of seed 9. -/
def sample115 (x0 : Bool) (x1 : UInt16) : UInt8 :=
  200

/-- Sample 116 of seed 9. -/
def sample116 (x0 : UInt16) (x1 : UInt16) : USize :=
  (sample44 (x1))

/-- Sample 117 of seed 9. -/
def sample117 (x0 : UInt16) : Bool :=
  true

/-- Sample 118 of seed 9. -/
def sample118 (x0 : Nat) (x1 : Option UInt32) : UInt8 :=
  7

/-- Sample 119 of seed 9. -/
def sample119 (x0 : Nat) (x1 : UInt32) (x2 : UInt64) : UInt64 :=
  x2

/-- Sample 120 of seed 9. -/
def sample120 (x0 : Bool) (x1 : UInt32) (x2 : Bool) : USize :=
  0

/-- Sample 121 of seed 9. -/
def sample121 (x0 : Bool) (x1 : UInt8) : Nat :=
  ((if x1 < (let y47 : UInt8 := 1; x1) then (sample112 (x1) (200) (none)) else (1 : UInt32).toNat) + 1)

/-- Sample 122 of seed 9. -/
def sample122 (x0 : Option UInt32) (x1 : UInt32) : USize :=
  (1 + 1)

/-- Sample 123 of seed 9. -/
def sample123 (x0 : Option UInt32) (x1 : Nat) : UInt32 :=
  1

/-- Sample 124 of seed 9. -/
def sample124 (x0 : UInt8) (x1 : UInt16) : Bool :=
  false

end LeanCodegenTest.Corpus.RandomSeed9

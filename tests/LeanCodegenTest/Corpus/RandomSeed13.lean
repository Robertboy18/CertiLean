/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A random sample of typed Lean functions

Generated at random from seed 13 (125 samples); do not edit by hand.
The functions take parameters among the fixed-width scalar types, `Bool`, `Nat` and
`Option UInt32`, and combine literals, `if`, `match` on an option, `let`, fixed-width
arithmetic, `toNat` and calls of earlier samples. They are inputs of `lake exe certify`.
The module imports only `Init`.
-/

set_option linter.unusedVariables false

namespace LeanCodegenTest.Corpus.RandomSeed13

/-- Sample 0 of seed 13. -/
def sample00 (x0 : USize) (x1 : UInt32) : Bool :=
  (let y1 : Bool := true; y1)

/-- Sample 1 of seed 13. -/
def sample01 (x0 : UInt8) (x1 : Nat) : UInt16 :=
  (if x0 == 0 then 200 else (let y2 : Nat := x1; (200 ||| 7)))

/-- Sample 2 of seed 13. -/
def sample02 (x0 : Bool) (x1 : UInt16) : UInt32 :=
  200

/-- Sample 3 of seed 13. -/
def sample03 (x0 : UInt32) (x1 : Option UInt32) (x2 : Option UInt32) : USize :=
  (let y3 : USize := 7; y3)

/-- Sample 4 of seed 13. -/
def sample04 (x0 : USize) (x1 : Nat) : UInt16 :=
  (let y4 : USize := (let y5 : Bool := (if x0 == 200 then true else false); (if y5 then 200 else 1)); (sample01 (1) (x1)))

/-- Sample 5 of seed 13. -/
def sample05 (x0 : UInt64) (x1 : Option UInt32) (x2 : UInt64) : Nat :=
  0

/-- Sample 6 of seed 13. -/
def sample06 (x0 : Bool) (x1 : UInt32) : UInt32 :=
  (sample02 (true) (0))

/-- Sample 7 of seed 13. -/
def sample07 (x0 : UInt8) (x1 : Option UInt32) : Nat :=
  (x0 : UInt8).toNat

/-- Sample 8 of seed 13. -/
def sample08 (x0 : USize) (x1 : UInt16) : UInt64 :=
  (if x1 < ((x1 &&& x1) ||| (sample01 (1) (42))) then (let y6 : UInt32 := (let y7 : UInt32 := 1; y7); 200) else 200)

/-- Sample 9 of seed 13. -/
def sample09 (x0 : UInt16) (x1 : UInt16) : Nat :=
  0

/-- Sample 10 of seed 13. -/
def sample10 (x0 : UInt64) (x1 : Option UInt32) : UInt64 :=
  (if x0 == 1 then x0 else (let y8 : UInt32 := (match x1 with | some y9 => y9 | none => 0); (match x1 with | some y10 => x0 | none => x0)))

/-- Sample 11 of seed 13. -/
def sample11 (x0 : UInt32) (x1 : UInt32) : UInt8 :=
  (let y11 : UInt8 := 200; 0)

/-- Sample 12 of seed 13. -/
def sample12 (x0 : USize) (x1 : UInt64) : UInt8 :=
  (let y12 : USize := ((0 + x0) - x0); (0 * (let y13 : Bool := true; 0)))

/-- Sample 13 of seed 13. -/
def sample13 (x0 : USize) (x1 : UInt16) (x2 : Bool) : Nat :=
  ((sample09 ((if x2 then 200 else x1)) ((x1 * x1))) + 1)

/-- Sample 14 of seed 13. -/
def sample14 (x0 : UInt64) (x1 : UInt64) : Nat :=
  ((18446744073709551615 ||| x1) : UInt64).toNat

/-- Sample 15 of seed 13. -/
def sample15 (x0 : UInt64) (x1 : UInt8) : USize :=
  200

/-- Sample 16 of seed 13. -/
def sample16 (x0 : UInt32) (x1 : UInt32) (x2 : UInt16) : UInt8 :=
  0

/-- Sample 17 of seed 13. -/
def sample17 (x0 : UInt8) (x1 : UInt64) : Bool :=
  (x0 < (sample11 ((0 - 4294967295)) (1)) : Bool)

/-- Sample 18 of seed 13. -/
def sample18 (x0 : UInt8) (x1 : UInt16) : UInt16 :=
  (if x1 < x1 then (1 ^^^ 0) else 200)

/-- Sample 19 of seed 13. -/
def sample19 (x0 : UInt32) (x1 : Bool) : Bool :=
  (sample00 (7) (1))

/-- Sample 20 of seed 13. -/
def sample20 (x0 : UInt16) : UInt8 :=
  (((255 &&& 255) * (7 ||| 7)) ^^^ (if x0 < (if x0 == 7 then 0 else 200) then (0 ||| 0) else (if x0 < 65535 then 1 else 200)))

/-- Sample 21 of seed 13. -/
def sample21 (x0 : USize) (x1 : UInt8) (x2 : UInt64) : Bool :=
  true

/-- Sample 22 of seed 13. -/
def sample22 (x0 : UInt16) : USize :=
  1

/-- Sample 23 of seed 13. -/
def sample23 (x0 : UInt32) : Bool :=
  true

/-- Sample 24 of seed 13. -/
def sample24 (x0 : UInt32) (x1 : Nat) : Bool :=
  false

/-- Sample 25 of seed 13. -/
def sample25 (x0 : UInt32) (x1 : UInt16) (x2 : UInt8) : UInt32 :=
  1

/-- Sample 26 of seed 13. -/
def sample26 (x0 : Nat) : UInt32 :=
  7

/-- Sample 27 of seed 13. -/
def sample27 (x0 : Nat) (x1 : USize) (x2 : USize) : Bool :=
  (if x1 < x1 then (let y14 : USize := (if x2 == 4294967295 then x2 else x2); false) else false)

/-- Sample 28 of seed 13. -/
def sample28 (x0 : UInt16) : Nat :=
  ((sample18 (1) (x0)) : UInt16).toNat

/-- Sample 29 of seed 13. -/
def sample29 (x0 : Nat) (x1 : UInt8) : UInt32 :=
  1

/-- Sample 30 of seed 13. -/
def sample30 (x0 : UInt32) : Bool :=
  (x0 < 200 : Bool)

/-- Sample 31 of seed 13. -/
def sample31 (x0 : UInt64) (x1 : UInt32) : USize :=
  ((7 &&& 0) &&& (4294967295 - 4294967295))

/-- Sample 32 of seed 13. -/
def sample32 (x0 : Option UInt32) : UInt64 :=
  18446744073709551615

/-- Sample 33 of seed 13. -/
def sample33 (x0 : Option UInt32) (x1 : UInt32) (x2 : UInt8) : USize :=
  (let y15 : UInt64 := 7; (if x1 == 200 then (200 - 1) else (0 &&& 200)))

/-- Sample 34 of seed 13. -/
def sample34 (x0 : UInt64) (x1 : UInt64) : USize :=
  (if x0 < (sample32 (some 7)) then (200 - 0) else (200 ||| 0))

/-- Sample 35 of seed 13. -/
def sample35 (x0 : UInt8) (x1 : UInt8) (x2 : Option UInt32) : Bool :=
  (if x1 < 255 then true else false)

/-- Sample 36 of seed 13. -/
def sample36 (x0 : UInt8) (x1 : Nat) : Nat :=
  x1

/-- Sample 37 of seed 13. -/
def sample37 (x0 : UInt32) (x1 : UInt32) (x2 : UInt32) : Nat :=
  (let y16 : USize := 1; (let y17 : Bool := (if x1 < x0 then true else true); (sample07 (1) (none))))

/-- Sample 38 of seed 13. -/
def sample38 (x0 : Nat) : USize :=
  (7 ^^^ 1)

/-- Sample 39 of seed 13. -/
def sample39 (x0 : UInt32) (x1 : UInt32) : Nat :=
  (sample07 (255) (some 7))

/-- Sample 40 of seed 13. -/
def sample40 (x0 : UInt32) (x1 : Nat) (x2 : Nat) : UInt16 :=
  (if x0 < (sample06 (false) (x0)) then (65535 * 65535) else (sample18 (0) (65535)))

/-- Sample 41 of seed 13. -/
def sample41 (x0 : Nat) : UInt32 :=
  (if false then 7 else 0)

/-- Sample 42 of seed 13. -/
def sample42 (x0 : UInt8) : UInt32 :=
  0

/-- Sample 43 of seed 13. -/
def sample43 (x0 : Bool) : UInt8 :=
  (let y18 : Bool := (sample30 ((if true then 4294967295 else 7))); 0)

/-- Sample 44 of seed 13. -/
def sample44 (x0 : Nat) (x1 : UInt16) : USize :=
  (let y19 : UInt8 := 255; 1)

/-- Sample 45 of seed 13. -/
def sample45 (x0 : Nat) : USize :=
  200

/-- Sample 46 of seed 13. -/
def sample46 (x0 : Option UInt32) : UInt16 :=
  65535

/-- Sample 47 of seed 13. -/
def sample47 (x0 : Nat) (x1 : USize) (x2 : UInt8) : UInt8 :=
  (let y20 : UInt64 := 0; (if y20 == 7 then x2 else 7))

/-- Sample 48 of seed 13. -/
def sample48 (x0 : USize) : UInt64 :=
  1

/-- Sample 49 of seed 13. -/
def sample49 (x0 : Bool) (x1 : UInt8) (x2 : USize) : Bool :=
  (if x1 == 200 then x0 else (!x0 : Bool))

/-- Sample 50 of seed 13. -/
def sample50 (x0 : Option UInt32) (x1 : UInt64) (x2 : UInt8) : UInt8 :=
  (if x1 < (sample48 (4294967295)) then (if x1 < 7 then 0 else x2) else x2)

/-- Sample 51 of seed 13. -/
def sample51 (x0 : USize) (x1 : Bool) : USize :=
  x0

/-- Sample 52 of seed 13. -/
def sample52 (x0 : UInt16) (x1 : Option UInt32) : UInt16 :=
  x0

/-- Sample 53 of seed 13. -/
def sample53 (x0 : UInt64) (x1 : UInt32) : Bool :=
  false

/-- Sample 54 of seed 13. -/
def sample54 (x0 : UInt64) (x1 : UInt64) : USize :=
  (if x1 < ((x1 + x1) ^^^ (sample48 (200))) then ((if x0 == 7 then 7 else 200) - (4294967295 ^^^ 200)) else (if x0 < (sample48 (4294967295)) then 1 else 200))

/-- Sample 55 of seed 13. -/
def sample55 (x0 : Option UInt32) (x1 : UInt64) : UInt64 :=
  x1

/-- Sample 56 of seed 13. -/
def sample56 (x0 : Bool) : Nat :=
  (1 : UInt32).toNat

/-- Sample 57 of seed 13. -/
def sample57 (x0 : USize) (x1 : Bool) : Nat :=
  (if x0 == 1 then (sample14 (7) (18446744073709551615)) else (1 : UInt8).toNat)

/-- Sample 58 of seed 13. -/
def sample58 (x0 : Nat) (x1 : Option UInt32) (x2 : Nat) : UInt32 :=
  7

/-- Sample 59 of seed 13. -/
def sample59 (x0 : UInt64) : Nat :=
  0

/-- Sample 60 of seed 13. -/
def sample60 (x0 : UInt16) : UInt64 :=
  (let y21 : UInt64 := 1; 7)

/-- Sample 61 of seed 13. -/
def sample61 (x0 : Nat) : USize :=
  0

/-- Sample 62 of seed 13. -/
def sample62 (x0 : Nat) (x1 : UInt8) : UInt64 :=
  18446744073709551615

/-- Sample 63 of seed 13. -/
def sample63 (x0 : USize) (x1 : UInt64) : UInt8 :=
  (if x0 == 7 then (7 - 200) else (let y22 : USize := x0; 255))

/-- Sample 64 of seed 13. -/
def sample64 (x0 : Bool) (x1 : USize) : UInt64 :=
  (sample55 (none) (0))

/-- Sample 65 of seed 13. -/
def sample65 (x0 : UInt64) (x1 : Nat) : Nat :=
  x1

/-- Sample 66 of seed 13. -/
def sample66 (x0 : UInt64) (x1 : Nat) : USize :=
  ((7 + 0) &&& (if x0 < (let y23 : Bool := true; x0) then 200 else (let y24 : UInt8 := 0; 0)))

/-- Sample 67 of seed 13. -/
def sample67 (x0 : UInt8) : USize :=
  0

/-- Sample 68 of seed 13. -/
def sample68 (x0 : Option UInt32) (x1 : Option UInt32) (x2 : UInt16) : UInt32 :=
  (if x2 < (x2 &&& x2) then 4294967295 else (if x2 == 7 then 7 else 4294967295))

/-- Sample 69 of seed 13. -/
def sample69 (x0 : Bool) (x1 : UInt64) : UInt16 :=
  7

/-- Sample 70 of seed 13. -/
def sample70 (x0 : Nat) : UInt16 :=
  1

/-- Sample 71 of seed 13. -/
def sample71 (x0 : UInt64) (x1 : Option UInt32) (x2 : Option UInt32) : Bool :=
  true

/-- Sample 72 of seed 13. -/
def sample72 (x0 : UInt16) (x1 : USize) (x2 : Option UInt32) : UInt8 :=
  (200 ||| (if x0 < x0 then 1 else 7))

/-- Sample 73 of seed 13. -/
def sample73 (x0 : USize) (x1 : Bool) : UInt64 :=
  (let y25 : UInt16 := 200; (1 &&& 18446744073709551615))

/-- Sample 74 of seed 13. -/
def sample74 (x0 : UInt8) : UInt32 :=
  0

/-- Sample 75 of seed 13. -/
def sample75 (x0 : Option UInt32) (x1 : Bool) (x2 : Bool) : UInt8 :=
  255

/-- Sample 76 of seed 13. -/
def sample76 (x0 : USize) (x1 : Nat) : UInt16 :=
  (if x0 < x0 then 0 else (1 ^^^ 1))

/-- Sample 77 of seed 13. -/
def sample77 (x0 : UInt32) (x1 : Nat) : USize :=
  (let y26 : Bool := (sample53 (0) (x0)); (sample61 (x1)))

/-- Sample 78 of seed 13. -/
def sample78 (x0 : USize) (x1 : UInt64) : Bool :=
  false

/-- Sample 79 of seed 13. -/
def sample79 (x0 : UInt16) (x1 : Bool) : Bool :=
  (!x1 : Bool)

/-- Sample 80 of seed 13. -/
def sample80 (x0 : UInt64) (x1 : USize) : Nat :=
  (let y27 : UInt32 := 4294967295; 255)

/-- Sample 81 of seed 13. -/
def sample81 (x0 : UInt8) (x1 : Option UInt32) : UInt64 :=
  (sample62 ((0 : UInt64).toNat) (255))

/-- Sample 82 of seed 13. -/
def sample82 (x0 : Option UInt32) (x1 : UInt16) (x2 : UInt64) : Nat :=
  1

/-- Sample 83 of seed 13. -/
def sample83 (x0 : UInt16) (x1 : Option UInt32) : UInt64 :=
  (if x0 < (x0 + (sample46 (x1))) then ((match x1 with | some y28 => 1 | none => 1) ||| (1 ^^^ 7)) else (7 ||| (if x0 == 7 then 0 else 1)))

/-- Sample 84 of seed 13. -/
def sample84 (x0 : UInt64) (x1 : UInt8) : Bool :=
  true

/-- Sample 85 of seed 13. -/
def sample85 (x0 : UInt8) : UInt32 :=
  0

/-- Sample 86 of seed 13. -/
def sample86 (x0 : UInt32) : UInt8 :=
  0

/-- Sample 87 of seed 13. -/
def sample87 (x0 : UInt16) (x1 : Nat) (x2 : Bool) : USize :=
  200

/-- Sample 88 of seed 13. -/
def sample88 (x0 : UInt8) : UInt32 :=
  (sample26 ((if x0 < x0 then 1 else 1)))

/-- Sample 89 of seed 13. -/
def sample89 (x0 : USize) : UInt16 :=
  (65535 * (sample52 (65535) (none)))

/-- Sample 90 of seed 13. -/
def sample90 (x0 : UInt16) (x1 : Option UInt32) : Bool :=
  false

/-- Sample 91 of seed 13. -/
def sample91 (x0 : UInt8) (x1 : Option UInt32) (x2 : Option UInt32) : UInt32 :=
  (if x0 < 200 then (let y29 : Nat := (0 + 1); (let y30 : UInt32 := 4294967295; 4294967295)) else (let y31 : Nat := (sample65 (0) (255)); (let y32 : UInt16 := 1; 4294967295)))

/-- Sample 92 of seed 13. -/
def sample92 (x0 : UInt16) : UInt32 :=
  (let y33 : Bool := (sample90 ((x0 * x0)) ((if x0 < x0 then none else some 7))); (if x0 == 65535 then (let y34 : UInt32 := 1; 1) else (if x0 == 200 then 7 else 200)))

/-- Sample 93 of seed 13. -/
def sample93 (x0 : UInt64) (x1 : UInt64) : UInt8 :=
  (let y35 : UInt8 := (let y36 : UInt64 := x1; 200); (255 ||| y35))

/-- Sample 94 of seed 13. -/
def sample94 (x0 : UInt32) (x1 : UInt32) (x2 : USize) : UInt32 :=
  (if x0 < (x1 * (sample58 (1180591620717411303424) (some 7) (2))) then ((x0 ||| x1) * (x0 ||| x1)) else ((if x2 < x2 then x0 else 1) - 0))

/-- Sample 95 of seed 13. -/
def sample95 (x0 : UInt64) : UInt8 :=
  ((1 + 200) ^^^ (200 - 7))

/-- Sample 96 of seed 13. -/
def sample96 (x0 : UInt32) : UInt8 :=
  ((1 - 1) ||| (if x0 < 1 then 255 else 255))

/-- Sample 97 of seed 13. -/
def sample97 (x0 : UInt8) (x1 : UInt16) (x2 : UInt64) : USize :=
  1

/-- Sample 98 of seed 13. -/
def sample98 (x0 : Nat) (x1 : UInt32) (x2 : Nat) : Nat :=
  ((255 + 0) : UInt8).toNat

/-- Sample 99 of seed 13. -/
def sample99 (x0 : UInt8) : Nat :=
  ((if x0 < x0 then 42 else 4294967296) + 1)

/-- Sample 100 of seed 13. -/
def sample100 (x0 : Option UInt32) (x1 : Nat) : USize :=
  (sample51 ((sample54 (7) (18446744073709551615))) ((match x0 with | some y37 => false | none => true)))

/-- Sample 101 of seed 13. -/
def sample101 (x0 : UInt32) : UInt32 :=
  x0

/-- Sample 102 of seed 13. -/
def sample102 (x0 : UInt32) (x1 : UInt64) : UInt32 :=
  200

/-- Sample 103 of seed 13. -/
def sample103 (x0 : UInt8) (x1 : Nat) (x2 : UInt32) : UInt32 :=
  (x2 ^^^ (if x0 == 200 then x2 else (x2 + x2)))

/-- Sample 104 of seed 13. -/
def sample104 (x0 : UInt32) (x1 : UInt8) : Bool :=
  (sample21 ((sample67 (x1))) ((sample16 (x0) (7) (0))) (18446744073709551615))

/-- Sample 105 of seed 13. -/
def sample105 (x0 : UInt8) (x1 : UInt32) : UInt64 :=
  (let y38 : UInt64 := (sample81 ((let y39 : USize := 4294967295; x0)) ((let y40 : UInt16 := 0; some 7))); y38)

/-- Sample 106 of seed 13. -/
def sample106 (x0 : Nat) : UInt64 :=
  (sample10 (18446744073709551615) (none))

/-- Sample 107 of seed 13. -/
def sample107 (x0 : Option UInt32) : UInt32 :=
  1

/-- Sample 108 of seed 13. -/
def sample108 (x0 : Bool) (x1 : USize) : UInt32 :=
  (let y41 : Bool := true; ((sample02 (x0) (1)) - 0))

/-- Sample 109 of seed 13. -/
def sample109 (x0 : UInt32) : USize :=
  ((if x0 == 0 then 200 else 200) ^^^ (7 ^^^ 200))

/-- Sample 110 of seed 13. -/
def sample110 (x0 : UInt8) : UInt8 :=
  x0

/-- Sample 111 of seed 13. -/
def sample111 (x0 : Nat) (x1 : UInt32) : UInt64 :=
  0

/-- Sample 112 of seed 13. -/
def sample112 (x0 : UInt8) (x1 : Option UInt32) : Bool :=
  false

/-- Sample 113 of seed 13. -/
def sample113 (x0 : Bool) : UInt32 :=
  (sample101 ((let y42 : UInt16 := 0; 0)))

/-- Sample 114 of seed 13. -/
def sample114 (x0 : UInt8) (x1 : UInt8) : Nat :=
  ((let y43 : Nat := 2; 0) : UInt8).toNat

/-- Sample 115 of seed 13. -/
def sample115 (x0 : UInt32) : UInt32 :=
  x0

/-- Sample 116 of seed 13. -/
def sample116 (x0 : Nat) : Nat :=
  ((200 - 1) : USize).toNat

/-- Sample 117 of seed 13. -/
def sample117 (x0 : UInt8) (x1 : Bool) (x2 : Option UInt32) : Nat :=
  (1 : USize).toNat

/-- Sample 118 of seed 13. -/
def sample118 (x0 : USize) (x1 : USize) : UInt32 :=
  4294967295

/-- Sample 119 of seed 13. -/
def sample119 (x0 : UInt64) (x1 : UInt64) : Bool :=
  (x1 < (18446744073709551615 &&& x1) : Bool)

/-- Sample 120 of seed 13. -/
def sample120 (x0 : UInt16) : UInt16 :=
  (sample18 (1) ((65535 ^^^ (let y44 : UInt64 := 200; x0))))

/-- Sample 121 of seed 13. -/
def sample121 (x0 : UInt64) : UInt64 :=
  x0

/-- Sample 122 of seed 13. -/
def sample122 (x0 : UInt64) (x1 : USize) : UInt16 :=
  0

/-- Sample 123 of seed 13. -/
def sample123 (x0 : Bool) (x1 : Option UInt32) : Nat :=
  65536

/-- Sample 124 of seed 13. -/
def sample124 (x0 : USize) (x1 : UInt16) : UInt32 :=
  (if x0 < (sample03 (1) (some 7) (none)) then 1 else (if x0 < x0 then 200 else 7))

end LeanCodegenTest.Corpus.RandomSeed13

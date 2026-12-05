/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A random sample of typed Lean functions

Generated at random from seed 14 (125 samples); do not edit by hand.
The functions take parameters among the fixed-width scalar types, `Bool`, `Nat` and
`Option UInt32`, and combine literals, `if`, `match` on an option, `let`, fixed-width
arithmetic, `toNat` and calls of earlier samples. They are inputs of `lake exe certify`.
The module imports only `Init`.
-/

set_option linter.unusedVariables false

namespace LeanCodegenTest.Corpus.RandomSeed14

/-- Sample 0 of seed 14. -/
def sample00 (x0 : UInt64) : UInt32 :=
  (if x0 < ((if x0 == 7 then x0 else x0) &&& x0) then 0 else 7)

/-- Sample 1 of seed 14. -/
def sample01 (x0 : UInt16) : UInt32 :=
  (4294967295 &&& 200)

/-- Sample 2 of seed 14. -/
def sample02 (x0 : UInt16) (x1 : UInt16) (x2 : Bool) : UInt16 :=
  200

/-- Sample 3 of seed 14. -/
def sample03 (x0 : UInt64) (x1 : USize) (x2 : Option UInt32) : USize :=
  x1

/-- Sample 4 of seed 14. -/
def sample04 (x0 : UInt16) : Nat :=
  42

/-- Sample 5 of seed 14. -/
def sample05 (x0 : UInt16) (x1 : UInt8) : UInt16 :=
  (sample02 ((sample02 ((x0 * x0)) ((x0 - x0)) (false))) (200) (false))

/-- Sample 6 of seed 14. -/
def sample06 (x0 : USize) (x1 : Bool) : UInt32 :=
  (sample01 ((if x0 == 0 then (if x1 then 7 else 7) else 1)))

/-- Sample 7 of seed 14. -/
def sample07 (x0 : UInt8) : UInt16 :=
  1

/-- Sample 8 of seed 14. -/
def sample08 (x0 : UInt64) : USize :=
  7

/-- Sample 9 of seed 14. -/
def sample09 (x0 : UInt32) : USize :=
  200

/-- Sample 10 of seed 14. -/
def sample10 (x0 : UInt64) (x1 : Nat) : USize :=
  200

/-- Sample 11 of seed 14. -/
def sample11 (x0 : UInt8) (x1 : UInt64) (x2 : Nat) : UInt64 :=
  1

/-- Sample 12 of seed 14. -/
def sample12 (x0 : UInt8) : Bool :=
  (x0 == 255 : Bool)

/-- Sample 13 of seed 14. -/
def sample13 (x0 : UInt8) (x1 : UInt16) : UInt32 :=
  (1 &&& 1)

/-- Sample 14 of seed 14. -/
def sample14 (x0 : UInt8) : Bool :=
  true

/-- Sample 15 of seed 14. -/
def sample15 (x0 : Nat) (x1 : Option UInt32) (x2 : USize) : UInt64 :=
  (sample11 (255) ((sample11 (200) (0) (2))) (42))

/-- Sample 16 of seed 14. -/
def sample16 (x0 : UInt32) : UInt64 :=
  200

/-- Sample 17 of seed 14. -/
def sample17 (x0 : Option UInt32) (x1 : UInt8) : UInt32 :=
  7

/-- Sample 18 of seed 14. -/
def sample18 (x0 : USize) : Bool :=
  (if x0 < (if x0 == 0 then (x0 * x0) else (x0 ^^^ x0)) then true else false)

/-- Sample 19 of seed 14. -/
def sample19 (x0 : Nat) (x1 : USize) (x2 : Nat) : UInt16 :=
  200

/-- Sample 20 of seed 14. -/
def sample20 (x0 : UInt64) (x1 : Nat) : Nat :=
  (let y1 : Nat := x1; (if x0 == 0 then (sample04 (200)) else (sample04 (0))))

/-- Sample 21 of seed 14. -/
def sample21 (x0 : Bool) : UInt64 :=
  (if false then (sample15 ((42 + 1)) (some 7) (7)) else 18446744073709551615)

/-- Sample 22 of seed 14. -/
def sample22 (x0 : UInt32) : UInt8 :=
  7

/-- Sample 23 of seed 14. -/
def sample23 (x0 : Bool) (x1 : USize) : UInt32 :=
  (let y2 : UInt16 := (if !x0 then (let y3 : Nat := 42; 200) else (1 * 7)); ((0 &&& 0) ^^^ 7))

/-- Sample 24 of seed 14. -/
def sample24 (x0 : USize) : UInt16 :=
  1

/-- Sample 25 of seed 14. -/
def sample25 (x0 : USize) (x1 : Option UInt32) : UInt8 :=
  (match x1 with | some y4 => (0 - 255) | none => (255 ||| 200))

/-- Sample 26 of seed 14. -/
def sample26 (x0 : UInt16) : UInt16 :=
  (sample19 ((if x0 < 65535 then 7 else 7)) ((if x0 < x0 then 200 else 4294967295)) (255))

/-- Sample 27 of seed 14. -/
def sample27 (x0 : Bool) : Nat :=
  ((if false then 7 else 0) : UInt8).toNat

/-- Sample 28 of seed 14. -/
def sample28 (x0 : Nat) : UInt16 :=
  65535

/-- Sample 29 of seed 14. -/
def sample29 (x0 : USize) : UInt64 :=
  1

/-- Sample 30 of seed 14. -/
def sample30 (x0 : Nat) : Bool :=
  (let y5 : USize := (sample10 (1) (1180591620717411303424)); (y5 == 7 : Bool))

/-- Sample 31 of seed 14. -/
def sample31 (x0 : UInt32) : Bool :=
  true

/-- Sample 32 of seed 14. -/
def sample32 (x0 : UInt8) (x1 : UInt64) (x2 : UInt32) : UInt16 :=
  (let y6 : UInt16 := 7; y6)

/-- Sample 33 of seed 14. -/
def sample33 (x0 : Bool) : UInt16 :=
  7

/-- Sample 34 of seed 14. -/
def sample34 (x0 : UInt8) : USize :=
  200

/-- Sample 35 of seed 14. -/
def sample35 (x0 : UInt64) (x1 : UInt8) : UInt64 :=
  (sample16 (1))

/-- Sample 36 of seed 14. -/
def sample36 (x0 : USize) (x1 : UInt16) (x2 : Option UInt32) : Bool :=
  false

/-- Sample 37 of seed 14. -/
def sample37 (x0 : Bool) (x1 : USize) : USize :=
  (if x1 < (if !x0 then x1 else x1) then (if x1 == 0 then x1 else 4294967295) else (7 ^^^ x1))

/-- Sample 38 of seed 14. -/
def sample38 (x0 : Nat) (x1 : USize) : UInt32 :=
  7

/-- Sample 39 of seed 14. -/
def sample39 (x0 : Option UInt32) : Nat :=
  ((4294967296 + 1) + 1)

/-- Sample 40 of seed 14. -/
def sample40 (x0 : UInt8) : UInt16 :=
  (let y7 : USize := (sample08 (200)); 7)

/-- Sample 41 of seed 14. -/
def sample41 (x0 : UInt8) : UInt32 :=
  1

/-- Sample 42 of seed 14. -/
def sample42 (x0 : UInt16) : Bool :=
  true

/-- Sample 43 of seed 14. -/
def sample43 (x0 : Nat) : UInt16 :=
  7

/-- Sample 44 of seed 14. -/
def sample44 (x0 : Nat) (x1 : Nat) : Nat :=
  x0

/-- Sample 45 of seed 14. -/
def sample45 (x0 : UInt8) : UInt8 :=
  (0 ||| (if x0 < (sample25 (1) (none)) then x0 else (1 ^^^ x0)))

/-- Sample 46 of seed 14. -/
def sample46 (x0 : USize) : UInt64 :=
  200

/-- Sample 47 of seed 14. -/
def sample47 (x0 : Option UInt32) (x1 : UInt32) : UInt16 :=
  7

/-- Sample 48 of seed 14. -/
def sample48 (x0 : Bool) (x1 : UInt8) : UInt8 :=
  x1

/-- Sample 49 of seed 14. -/
def sample49 (x0 : UInt8) : UInt8 :=
  1

/-- Sample 50 of seed 14. -/
def sample50 (x0 : Option UInt32) (x1 : Nat) : Bool :=
  false

/-- Sample 51 of seed 14. -/
def sample51 (x0 : UInt16) : UInt16 :=
  ((sample26 ((7 * 65535))) - (65535 - (if x0 == 200 then x0 else 0)))

/-- Sample 52 of seed 14. -/
def sample52 (x0 : UInt64) (x1 : USize) : Nat :=
  4294967296

/-- Sample 53 of seed 14. -/
def sample53 (x0 : UInt8) (x1 : USize) : USize :=
  ((sample09 (7)) - (if x1 < x1 then x1 else x1))

/-- Sample 54 of seed 14. -/
def sample54 (x0 : UInt32) : UInt8 :=
  ((1 ||| 255) - (7 &&& 0))

/-- Sample 55 of seed 14. -/
def sample55 (x0 : Option UInt32) : UInt32 :=
  1

/-- Sample 56 of seed 14. -/
def sample56 (x0 : UInt32) (x1 : Nat) : UInt64 :=
  18446744073709551615

/-- Sample 57 of seed 14. -/
def sample57 (x0 : Bool) (x1 : USize) : UInt64 :=
  ((1 &&& 7) * (let y8 : UInt64 := 200; 18446744073709551615))

/-- Sample 58 of seed 14. -/
def sample58 (x0 : Option UInt32) (x1 : USize) (x2 : UInt32) : UInt8 :=
  (if x1 < 1 then (sample22 (x2)) else (200 - 1))

/-- Sample 59 of seed 14. -/
def sample59 (x0 : UInt32) (x1 : UInt64) (x2 : UInt8) : UInt64 :=
  x1

/-- Sample 60 of seed 14. -/
def sample60 (x0 : UInt16) (x1 : UInt32) : UInt8 :=
  (sample49 ((1 * 1)))

/-- Sample 61 of seed 14. -/
def sample61 (x0 : USize) (x1 : Option UInt32) : UInt32 :=
  (match x1 with | some y9 => y9 | none => (1 ||| (sample17 (x1) (255))))

/-- Sample 62 of seed 14. -/
def sample62 (x0 : Option UInt32) : UInt64 :=
  (200 - (200 + 200))

/-- Sample 63 of seed 14. -/
def sample63 (x0 : UInt8) : UInt8 :=
  x0

/-- Sample 64 of seed 14. -/
def sample64 (x0 : UInt32) (x1 : UInt8) (x2 : USize) : UInt64 :=
  (let y10 : Bool := false; 18446744073709551615)

/-- Sample 65 of seed 14. -/
def sample65 (x0 : Bool) : Nat :=
  (if !x0 then 65536 else 1180591620717411303424)

/-- Sample 66 of seed 14. -/
def sample66 (x0 : UInt8) (x1 : USize) : USize :=
  (sample03 ((0 * (18446744073709551615 * 0))) ((sample10 ((18446744073709551615 - 1)) ((x0 : UInt8).toNat))) (none))

/-- Sample 67 of seed 14. -/
def sample67 (x0 : UInt64) (x1 : UInt64) : UInt16 :=
  1

/-- Sample 68 of seed 14. -/
def sample68 (x0 : UInt64) : USize :=
  (1 &&& 4294967295)

/-- Sample 69 of seed 14. -/
def sample69 (x0 : UInt8) : UInt8 :=
  ((if x0 == 200 then x0 else (if x0 < x0 then x0 else x0)) * x0)

/-- Sample 70 of seed 14. -/
def sample70 (x0 : UInt8) : UInt16 :=
  (if x0 < x0 then 0 else 7)

/-- Sample 71 of seed 14. -/
def sample71 (x0 : UInt64) (x1 : Bool) : USize :=
  (sample66 (200) ((if x1 then 0 else 0)))

/-- Sample 72 of seed 14. -/
def sample72 (x0 : Option UInt32) : UInt64 :=
  ((sample46 ((match x0 with | some y11 => 7 | none => 1))) ||| (match x0 with | some y12 => 18446744073709551615 | none => 200))

/-- Sample 73 of seed 14. -/
def sample73 (x0 : Bool) : USize :=
  4294967295

/-- Sample 74 of seed 14. -/
def sample74 (x0 : Nat) : USize :=
  200

/-- Sample 75 of seed 14. -/
def sample75 (x0 : UInt64) (x1 : Bool) (x2 : Option UInt32) : Nat :=
  42

/-- Sample 76 of seed 14. -/
def sample76 (x0 : UInt8) (x1 : UInt16) (x2 : Bool) : UInt64 :=
  (if !x2 then (if x1 < (sample05 (x1) (200)) then (200 - 0) else (18446744073709551615 - 1)) else (sample16 ((200 - 1))))

/-- Sample 77 of seed 14. -/
def sample77 (x0 : UInt32) : Bool :=
  (x0 == 1 : Bool)

/-- Sample 78 of seed 14. -/
def sample78 (x0 : UInt32) (x1 : Nat) : UInt64 :=
  (1 ^^^ 18446744073709551615)

/-- Sample 79 of seed 14. -/
def sample79 (x0 : UInt16) : Nat :=
  (sample65 (false))

/-- Sample 80 of seed 14. -/
def sample80 (x0 : UInt16) : UInt16 :=
  65535

/-- Sample 81 of seed 14. -/
def sample81 (x0 : Bool) : Bool :=
  x0

/-- Sample 82 of seed 14. -/
def sample82 (x0 : UInt64) (x1 : UInt32) (x2 : Option UInt32) : Nat :=
  (match x2 with | some y13 => 1180591620717411303424 | none => 2)

/-- Sample 83 of seed 14. -/
def sample83 (x0 : Bool) (x1 : Option UInt32) : UInt16 :=
  (if x0 then (0 &&& 1) else (7 &&& 0))

/-- Sample 84 of seed 14. -/
def sample84 (x0 : UInt8) : Nat :=
  255

/-- Sample 85 of seed 14. -/
def sample85 (x0 : UInt8) : Bool :=
  false

/-- Sample 86 of seed 14. -/
def sample86 (x0 : Option UInt32) (x1 : Option UInt32) : USize :=
  ((if true then (sample03 (0) (0) (x1)) else (sample73 (false))) ||| (sample10 ((let y14 : UInt16 := 0; 18446744073709551615)) ((42 + 1))))

/-- Sample 87 of seed 14. -/
def sample87 (x0 : UInt64) (x1 : UInt64) (x2 : USize) : UInt16 :=
  7

/-- Sample 88 of seed 14. -/
def sample88 (x0 : UInt64) (x1 : USize) : UInt8 :=
  7

/-- Sample 89 of seed 14. -/
def sample89 (x0 : UInt16) (x1 : USize) (x2 : UInt32) : USize :=
  (sample34 (((1 - 0) ^^^ 200)))

/-- Sample 90 of seed 14. -/
def sample90 (x0 : UInt16) (x1 : USize) : USize :=
  x1

/-- Sample 91 of seed 14. -/
def sample91 (x0 : Bool) (x1 : Option UInt32) (x2 : USize) : Bool :=
  (if x2 < (if !x0 then x2 else (match x1 with | some y15 => 7 | none => 200)) then (match x1 with | some y16 => (let y17 : Nat := 4294967296; true) | none => (match x1 with | some y18 => false | none => x0)) else x0)

/-- Sample 92 of seed 14. -/
def sample92 (x0 : UInt16) (x1 : Nat) : Bool :=
  (if x0 < (x0 ^^^ 65535) then (x0 < x0 : Bool) else (x0 < x0 : Bool))

/-- Sample 93 of seed 14. -/
def sample93 (x0 : UInt32) (x1 : UInt64) : Bool :=
  false

/-- Sample 94 of seed 14. -/
def sample94 (x0 : Bool) (x1 : UInt64) (x2 : UInt16) : UInt8 :=
  1

/-- Sample 95 of seed 14. -/
def sample95 (x0 : Option UInt32) (x1 : UInt32) (x2 : UInt64) : Nat :=
  1180591620717411303424

/-- Sample 96 of seed 14. -/
def sample96 (x0 : UInt8) : UInt64 :=
  (let y19 : UInt16 := 0; 0)

/-- Sample 97 of seed 14. -/
def sample97 (x0 : Option UInt32) : UInt16 :=
  65535

/-- Sample 98 of seed 14. -/
def sample98 (x0 : UInt32) : Nat :=
  0

/-- Sample 99 of seed 14. -/
def sample99 (x0 : UInt64) : Nat :=
  (sample39 ((if x0 < (sample16 (0)) then none else (let y20 : Nat := 0; none))))

/-- Sample 100 of seed 14. -/
def sample100 (x0 : UInt16) (x1 : USize) : UInt8 :=
  (200 - (sample54 ((7 ^^^ 4294967295))))

/-- Sample 101 of seed 14. -/
def sample101 (x0 : UInt8) (x1 : Nat) : USize :=
  200

/-- Sample 102 of seed 14. -/
def sample102 (x0 : UInt64) (x1 : USize) (x2 : Bool) : UInt32 :=
  (if x1 == 4294967295 then 4294967295 else ((if x0 < x0 then 1 else 4294967295) + (let y21 : Nat := 2; 1)))

/-- Sample 103 of seed 14. -/
def sample103 (x0 : UInt8) (x1 : UInt32) : UInt64 :=
  (7 ^^^ 1)

/-- Sample 104 of seed 14. -/
def sample104 (x0 : Bool) (x1 : Nat) : USize :=
  0

/-- Sample 105 of seed 14. -/
def sample105 (x0 : Bool) (x1 : USize) : Bool :=
  (x1 == 200 : Bool)

/-- Sample 106 of seed 14. -/
def sample106 (x0 : Bool) : Bool :=
  (let y22 : Bool := (sample14 (1)); (if false then y22 else true))

/-- Sample 107 of seed 14. -/
def sample107 (x0 : UInt16) (x1 : Option UInt32) : UInt8 :=
  200

/-- Sample 108 of seed 14. -/
def sample108 (x0 : UInt16) : Bool :=
  (sample50 ((let y23 : UInt32 := (if x0 == 0 then 4294967295 else 0); (if x0 < x0 then some 7 else some 7))) (4294967296))

/-- Sample 109 of seed 14. -/
def sample109 (x0 : Bool) (x1 : UInt64) (x2 : UInt32) : Nat :=
  (let y24 : UInt16 := (7 &&& 0); (sample75 (x1) (true) (some 7)))

/-- Sample 110 of seed 14. -/
def sample110 (x0 : UInt64) (x1 : UInt8) : UInt8 :=
  (sample63 ((let y25 : USize := 7; x1)))

/-- Sample 111 of seed 14. -/
def sample111 (x0 : UInt64) (x1 : Nat) (x2 : Bool) : Bool :=
  (x0 == 200 : Bool)

/-- Sample 112 of seed 14. -/
def sample112 (x0 : UInt32) : Nat :=
  0

/-- Sample 113 of seed 14. -/
def sample113 (x0 : UInt16) (x1 : UInt32) (x2 : UInt32) : UInt8 :=
  (let y26 : UInt8 := 1; 1)

/-- Sample 114 of seed 14. -/
def sample114 (x0 : UInt16) (x1 : Option UInt32) : USize :=
  (200 &&& 4294967295)

/-- Sample 115 of seed 14. -/
def sample115 (x0 : Option UInt32) : Bool :=
  (if true then (if false then false else false) else (sample93 (4294967295) (1)))

/-- Sample 116 of seed 14. -/
def sample116 (x0 : Option UInt32) : Bool :=
  (match x0 with | some y27 => (match x0 with | some y28 => (let y29 : UInt8 := 255; true) | none => (let y30 : UInt8 := 200; false)) | none => (match x0 with | some y31 => (match x0 with | some y32 => false | none => false) | none => (false : Bool)))

/-- Sample 117 of seed 14. -/
def sample117 (x0 : Bool) (x1 : UInt32) : UInt16 :=
  (((let y33 : Nat := 42; 7) &&& 200) - 1)

/-- Sample 118 of seed 14. -/
def sample118 (x0 : UInt64) : UInt32 :=
  1

/-- Sample 119 of seed 14. -/
def sample119 (x0 : UInt32) : UInt8 :=
  (if x0 < (sample06 (7) (true)) then 255 else (sample22 (x0)))

/-- Sample 120 of seed 14. -/
def sample120 (x0 : UInt32) : Nat :=
  1

/-- Sample 121 of seed 14. -/
def sample121 (x0 : USize) (x1 : USize) : UInt64 :=
  (let y34 : UInt8 := 255; (sample59 ((0 ||| 1)) (18446744073709551615) ((if x1 < 7 then 1 else 7))))

/-- Sample 122 of seed 14. -/
def sample122 (x0 : UInt32) (x1 : UInt8) (x2 : Bool) : UInt32 :=
  (let y35 : UInt64 := (let y36 : USize := 1; 18446744073709551615); (let y37 : Nat := 4294967296; x0))

/-- Sample 123 of seed 14. -/
def sample123 (x0 : UInt8) : UInt32 :=
  ((if x0 == 0 then 0 else 200) ||| (let y38 : UInt32 := 4294967295; y38))

/-- Sample 124 of seed 14. -/
def sample124 (x0 : Option UInt32) (x1 : UInt32) : UInt32 :=
  (sample122 (x1) (200) ((sample14 ((let y39 : Nat := 2; 0)))))

end LeanCodegenTest.Corpus.RandomSeed14

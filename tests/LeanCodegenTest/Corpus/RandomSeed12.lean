/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A random sample of typed Lean functions

Generated at random from seed 12 (125 samples); do not edit by hand.
The functions take parameters among the fixed-width scalar types, `Bool`, `Nat` and
`Option UInt32`, and combine literals, `if`, `match` on an option, `let`, fixed-width
arithmetic, `toNat` and calls of earlier samples. They are inputs of `lake exe certify`.
The module imports only `Init`.
-/

set_option linter.unusedVariables false

namespace LeanCodegenTest.Corpus.RandomSeed12

/-- Sample 0 of seed 12. -/
def sample00 (x0 : USize) (x1 : Bool) : UInt16 :=
  7

/-- Sample 1 of seed 12. -/
def sample01 (x0 : USize) (x1 : Option UInt32) : Bool :=
  (if x0 < x0 then (let y1 : UInt8 := (let y2 : UInt8 := 255; 7); (if x0 < 4294967295 then true else true)) else (match x1 with | some y3 => false | none => (x0 == 0 : Bool)))

/-- Sample 2 of seed 12. -/
def sample02 (x0 : UInt32) (x1 : UInt16) (x2 : Nat) : USize :=
  ((0 + 1) &&& 7)

/-- Sample 3 of seed 12. -/
def sample03 (x0 : Nat) (x1 : USize) : UInt8 :=
  7

/-- Sample 4 of seed 12. -/
def sample04 (x0 : UInt32) (x1 : UInt8) (x2 : Nat) : Nat :=
  x2

/-- Sample 5 of seed 12. -/
def sample05 (x0 : Nat) : UInt16 :=
  65535

/-- Sample 6 of seed 12. -/
def sample06 (x0 : UInt32) : UInt8 :=
  (((7 &&& 1) ^^^ (200 &&& 1)) * (let y4 : UInt64 := 1; (sample03 (0) (7))))

/-- Sample 7 of seed 12. -/
def sample07 (x0 : UInt32) (x1 : UInt64) : Nat :=
  1180591620717411303424

/-- Sample 8 of seed 12. -/
def sample08 (x0 : UInt64) : USize :=
  7

/-- Sample 9 of seed 12. -/
def sample09 (x0 : UInt32) (x1 : UInt8) (x2 : Bool) : Nat :=
  (sample04 ((x0 ||| (x0 ^^^ 0))) (((sample03 (42) (4294967295)) ^^^ (sample03 (0) (1)))) (65536))

/-- Sample 10 of seed 12. -/
def sample10 (x0 : UInt64) : UInt16 :=
  (if x0 < (x0 &&& 18446744073709551615) then 200 else (if x0 < 0 then 0 else 200))

/-- Sample 11 of seed 12. -/
def sample11 (x0 : UInt64) (x1 : Nat) (x2 : UInt16) : Bool :=
  false

/-- Sample 12 of seed 12. -/
def sample12 (x0 : UInt16) (x1 : UInt64) (x2 : Nat) : USize :=
  7

/-- Sample 13 of seed 12. -/
def sample13 (x0 : UInt16) (x1 : Bool) : UInt16 :=
  x0

/-- Sample 14 of seed 12. -/
def sample14 (x0 : Bool) (x1 : UInt32) : UInt8 :=
  (1 &&& 0)

/-- Sample 15 of seed 12. -/
def sample15 (x0 : Bool) (x1 : Option UInt32) (x2 : UInt64) : UInt32 :=
  1

/-- Sample 16 of seed 12. -/
def sample16 (x0 : Bool) : UInt32 :=
  (sample15 ((sample01 (4294967295) (some 7))) ((let y5 : UInt64 := 18446744073709551615; none)) ((if x0 then 200 else 18446744073709551615)))

/-- Sample 17 of seed 12. -/
def sample17 (x0 : UInt8) (x1 : UInt16) : USize :=
  0

/-- Sample 18 of seed 12. -/
def sample18 (x0 : Option UInt32) (x1 : Bool) : Bool :=
  (match x0 with | some y6 => (let y7 : UInt32 := y6; false) | none => (sample11 (200) (255) (1)))

/-- Sample 19 of seed 12. -/
def sample19 (x0 : USize) : Bool :=
  false

/-- Sample 20 of seed 12. -/
def sample20 (x0 : Nat) (x1 : USize) : UInt32 :=
  ((let y8 : UInt16 := 1; 7) &&& 7)

/-- Sample 21 of seed 12. -/
def sample21 (x0 : UInt8) (x1 : Bool) (x2 : USize) : Nat :=
  7

/-- Sample 22 of seed 12. -/
def sample22 (x0 : USize) : UInt8 :=
  1

/-- Sample 23 of seed 12. -/
def sample23 (x0 : UInt32) : UInt16 :=
  (let y9 : UInt16 := ((if x0 == 4294967295 then 1 else 200) + 0); (y9 ||| (0 &&& 7)))

/-- Sample 24 of seed 12. -/
def sample24 (x0 : UInt32) : UInt64 :=
  ((0 * 1) ||| (let y10 : UInt8 := 200; 0))

/-- Sample 25 of seed 12. -/
def sample25 (x0 : UInt8) : UInt16 :=
  0

/-- Sample 26 of seed 12. -/
def sample26 (x0 : UInt8) (x1 : UInt64) (x2 : Option UInt32) : Bool :=
  false

/-- Sample 27 of seed 12. -/
def sample27 (x0 : Bool) (x1 : UInt64) (x2 : Nat) : UInt8 :=
  (if x1 < x1 then (sample14 (x0) (200)) else 255)

/-- Sample 28 of seed 12. -/
def sample28 (x0 : Option UInt32) (x1 : Bool) : UInt16 :=
  (7 * (65535 ||| (match x0 with | some y11 => 7 | none => 7)))

/-- Sample 29 of seed 12. -/
def sample29 (x0 : UInt16) (x1 : UInt16) : Bool :=
  (let y12 : UInt32 := ((7 * 7) ||| 4294967295); (if y12 < (let y13 : UInt32 := 4294967295; y12) then false else false))

/-- Sample 30 of seed 12. -/
def sample30 (x0 : UInt16) (x1 : UInt16) (x2 : USize) : UInt16 :=
  (sample10 ((7 - 0)))

/-- Sample 31 of seed 12. -/
def sample31 (x0 : UInt64) : UInt16 :=
  (sample13 ((7 ^^^ 200)) (false))

/-- Sample 32 of seed 12. -/
def sample32 (x0 : Option UInt32) (x1 : Option UInt32) : UInt64 :=
  (sample24 ((200 ^^^ 4294967295)))

/-- Sample 33 of seed 12. -/
def sample33 (x0 : Bool) (x1 : Bool) (x2 : Nat) : UInt32 :=
  7

/-- Sample 34 of seed 12. -/
def sample34 (x0 : USize) (x1 : Option UInt32) : UInt16 :=
  (match x1 with | some y14 => (match x1 with | some y15 => (let y16 : UInt8 := 200; 0) | none => (let y17 : UInt16 := 1; y17)) | none => 65535)

/-- Sample 35 of seed 12. -/
def sample35 (x0 : UInt64) : UInt16 :=
  (65535 * 7)

/-- Sample 36 of seed 12. -/
def sample36 (x0 : UInt32) : UInt16 :=
  1

/-- Sample 37 of seed 12. -/
def sample37 (x0 : UInt8) (x1 : Option UInt32) : UInt8 :=
  (let y18 : Nat := (sample04 (200) (x0) (65536)); (match x1 with | some y19 => x0 | none => x0))

/-- Sample 38 of seed 12. -/
def sample38 (x0 : UInt8) (x1 : Bool) (x2 : Nat) : UInt16 :=
  7

/-- Sample 39 of seed 12. -/
def sample39 (x0 : USize) : UInt32 :=
  4294967295

/-- Sample 40 of seed 12. -/
def sample40 (x0 : UInt16) (x1 : UInt8) : Nat :=
  42

/-- Sample 41 of seed 12. -/
def sample41 (x0 : UInt16) (x1 : UInt16) : Nat :=
  1

/-- Sample 42 of seed 12. -/
def sample42 (x0 : UInt16) : USize :=
  4294967295

/-- Sample 43 of seed 12. -/
def sample43 (x0 : UInt32) (x1 : UInt32) (x2 : Bool) : UInt16 :=
  1

/-- Sample 44 of seed 12. -/
def sample44 (x0 : Option UInt32) (x1 : Option UInt32) : Bool :=
  true

/-- Sample 45 of seed 12. -/
def sample45 (x0 : Nat) (x1 : Nat) : UInt16 :=
  (7 * 7)

/-- Sample 46 of seed 12. -/
def sample46 (x0 : Option UInt32) : UInt32 :=
  (if false then (4294967295 ||| 0) else (sample39 (7)))

/-- Sample 47 of seed 12. -/
def sample47 (x0 : UInt8) : UInt32 :=
  (sample46 (none))

/-- Sample 48 of seed 12. -/
def sample48 (x0 : UInt16) : UInt8 :=
  (0 ^^^ 7)

/-- Sample 49 of seed 12. -/
def sample49 (x0 : UInt8) (x1 : Bool) : Bool :=
  (let y20 : Nat := (if x1 then (let y21 : USize := 1; 4294967296) else (1 : UInt32).toNat); (let y22 : USize := (200 &&& 1); true))

/-- Sample 50 of seed 12. -/
def sample50 (x0 : USize) : USize :=
  x0

/-- Sample 51 of seed 12. -/
def sample51 (x0 : UInt16) (x1 : Nat) (x2 : Nat) : UInt16 :=
  (x0 ^^^ x0)

/-- Sample 52 of seed 12. -/
def sample52 (x0 : UInt32) (x1 : UInt8) : UInt16 :=
  ((let y23 : UInt8 := 200; 65535) ^^^ (1 ||| 1))

/-- Sample 53 of seed 12. -/
def sample53 (x0 : UInt32) (x1 : USize) : USize :=
  ((if x0 == 4294967295 then (200 ||| 200) else (let y24 : UInt16 := 200; 4294967295)) ^^^ (if x0 < 1 then (x1 - x1) else x1))

/-- Sample 54 of seed 12. -/
def sample54 (x0 : Bool) : UInt8 :=
  0

/-- Sample 55 of seed 12. -/
def sample55 (x0 : Bool) (x1 : USize) : UInt32 :=
  (sample39 ((200 ^^^ x1)))

/-- Sample 56 of seed 12. -/
def sample56 (x0 : UInt16) : UInt32 :=
  7

/-- Sample 57 of seed 12. -/
def sample57 (x0 : Option UInt32) (x1 : Bool) : UInt8 :=
  0

/-- Sample 58 of seed 12. -/
def sample58 (x0 : UInt8) (x1 : UInt32) : UInt16 :=
  (sample38 ((sample48 (0))) (true) ((let y25 : Bool := false; 42)))

/-- Sample 59 of seed 12. -/
def sample59 (x0 : USize) (x1 : UInt64) (x2 : UInt8) : UInt8 :=
  (x2 ||| 0)

/-- Sample 60 of seed 12. -/
def sample60 (x0 : UInt32) (x1 : UInt16) : USize :=
  (if x1 == 7 then 7 else (if x1 == 1 then 7 else 1))

/-- Sample 61 of seed 12. -/
def sample61 (x0 : Nat) : UInt16 :=
  (sample00 (1) (false))

/-- Sample 62 of seed 12. -/
def sample62 (x0 : UInt8) : Nat :=
  (sample07 (7) ((if x0 == 1 then (0 + 0) else (200 * 1))))

/-- Sample 63 of seed 12. -/
def sample63 (x0 : UInt32) : Bool :=
  (if x0 < (if x0 < x0 then x0 else 0) then (let y26 : USize := 200; false) else true)

/-- Sample 64 of seed 12. -/
def sample64 (x0 : Option UInt32) : Nat :=
  0

/-- Sample 65 of seed 12. -/
def sample65 (x0 : Nat) (x1 : USize) : Bool :=
  (x1 < ((7 + x1) - x1) : Bool)

/-- Sample 66 of seed 12. -/
def sample66 (x0 : UInt32) : Nat :=
  (if x0 < x0 then 7 else 65536)

/-- Sample 67 of seed 12. -/
def sample67 (x0 : UInt32) (x1 : UInt32) : Bool :=
  (sample49 ((let y27 : UInt64 := 1; 0)) ((sample11 (1) (42) (200))))

/-- Sample 68 of seed 12. -/
def sample68 (x0 : USize) (x1 : Option UInt32) (x2 : Bool) : Bool :=
  (if x0 < 4294967295 then (x0 < x0 : Bool) else (if x2 then x2 else false))

/-- Sample 69 of seed 12. -/
def sample69 (x0 : UInt32) : UInt32 :=
  x0

/-- Sample 70 of seed 12. -/
def sample70 (x0 : USize) : Bool :=
  (x0 < (let y28 : UInt32 := (let y29 : UInt16 := 200; 4294967295); (let y30 : Nat := 2; 4294967295)) : Bool)

/-- Sample 71 of seed 12. -/
def sample71 (x0 : UInt16) : Nat :=
  65536

/-- Sample 72 of seed 12. -/
def sample72 (x0 : UInt16) (x1 : Nat) : USize :=
  (sample53 (1) (200))

/-- Sample 73 of seed 12. -/
def sample73 (x0 : UInt16) (x1 : Bool) : UInt32 :=
  1

/-- Sample 74 of seed 12. -/
def sample74 (x0 : Nat) : USize :=
  (if false then ((let y31 : UInt16 := 0; 0) ^^^ (sample60 (4294967295) (65535))) else (sample50 (0)))

/-- Sample 75 of seed 12. -/
def sample75 (x0 : USize) : USize :=
  (((0 + 7) * (4294967295 - x0)) &&& x0)

/-- Sample 76 of seed 12. -/
def sample76 (x0 : USize) (x1 : UInt32) : UInt8 :=
  (if x0 < (0 &&& (if x1 == 200 then x0 else 7)) then (let y32 : Bool := (let y33 : Nat := 1180591620717411303424; true); 200) else (let y34 : UInt32 := 4294967295; (sample22 (x0))))

/-- Sample 77 of seed 12. -/
def sample77 (x0 : UInt8) : USize :=
  (sample08 ((let y35 : UInt32 := (0 ||| 7); (let y36 : Nat := 1180591620717411303424; 200))))

/-- Sample 78 of seed 12. -/
def sample78 (x0 : Nat) (x1 : Option UInt32) : USize :=
  (match x1 with | some y37 => (7 ||| 4294967295) | none => (if true then 4294967295 else 7))

/-- Sample 79 of seed 12. -/
def sample79 (x0 : UInt8) (x1 : Bool) : USize :=
  (1 ^^^ 4294967295)

/-- Sample 80 of seed 12. -/
def sample80 (x0 : UInt16) (x1 : Nat) : UInt16 :=
  (sample61 (x1))

/-- Sample 81 of seed 12. -/
def sample81 (x0 : UInt16) : UInt16 :=
  (x0 ^^^ (sample38 ((255 * 1)) ((sample65 (255) (4294967295))) (4294967296)))

/-- Sample 82 of seed 12. -/
def sample82 (x0 : Nat) : UInt64 :=
  18446744073709551615

/-- Sample 83 of seed 12. -/
def sample83 (x0 : Option UInt32) : UInt64 :=
  (match x0 with | some y38 => (let y39 : Bool := false; 7) | none => (sample82 (65536)))

/-- Sample 84 of seed 12. -/
def sample84 (x0 : UInt16) (x1 : Nat) : UInt64 :=
  (sample32 (some 7) (none))

/-- Sample 85 of seed 12. -/
def sample85 (x0 : UInt16) (x1 : UInt8) (x2 : Option UInt32) : Nat :=
  ((sample56 (0)) : UInt32).toNat

/-- Sample 86 of seed 12. -/
def sample86 (x0 : Bool) (x1 : UInt64) : USize :=
  7

/-- Sample 87 of seed 12. -/
def sample87 (x0 : Bool) (x1 : UInt8) (x2 : UInt8) : UInt32 :=
  ((200 ||| (if x2 < 7 then 200 else 4294967295)) + (sample20 (1180591620717411303424) ((sample79 (x1) (x0)))))

/-- Sample 88 of seed 12. -/
def sample88 (x0 : UInt64) (x1 : UInt8) : UInt32 :=
  (if x1 < x1 then (200 + 200) else (sample69 (0)))

/-- Sample 89 of seed 12. -/
def sample89 (x0 : UInt64) (x1 : USize) (x2 : Option UInt32) : Bool :=
  (if x1 < (x1 - 0) then (match x2 with | some y40 => (if y40 == 0 then false else false) | none => (sample68 (7) (none) (false))) else (match x2 with | some y41 => (sample26 (7) (x0) (x2)) | none => true))

/-- Sample 90 of seed 12. -/
def sample90 (x0 : Bool) : UInt64 :=
  (if false then (if false then (let y42 : UInt32 := 4294967295; 0) else (let y43 : UInt64 := 1; y43)) else ((18446744073709551615 + 1) ^^^ (sample24 (1))))

/-- Sample 91 of seed 12. -/
def sample91 (x0 : Bool) : UInt64 :=
  7

/-- Sample 92 of seed 12. -/
def sample92 (x0 : Option UInt32) (x1 : UInt64) : Nat :=
  42

/-- Sample 93 of seed 12. -/
def sample93 (x0 : Bool) (x1 : USize) : UInt64 :=
  1

/-- Sample 94 of seed 12. -/
def sample94 (x0 : UInt16) (x1 : UInt64) : USize :=
  ((sample86 (true) (x1)) ^^^ 0)

/-- Sample 95 of seed 12. -/
def sample95 (x0 : UInt16) (x1 : UInt8) : Bool :=
  true

/-- Sample 96 of seed 12. -/
def sample96 (x0 : Option UInt32) (x1 : USize) : USize :=
  ((x1 * 1) * (let y44 : Nat := 1180591620717411303424; x1))

/-- Sample 97 of seed 12. -/
def sample97 (x0 : UInt8) (x1 : Nat) : UInt16 :=
  (((let y45 : UInt16 := 65535; y45) * (1 ^^^ 7)) * (if x0 < (sample27 (false) (18446744073709551615) (x1)) then (let y46 : Bool := false; 7) else 65535))

/-- Sample 98 of seed 12. -/
def sample98 (x0 : UInt64) (x1 : UInt64) (x2 : UInt32) : Nat :=
  (let y47 : Bool := (x0 < 18446744073709551615 : Bool); (let y48 : USize := 200; 4294967296))

/-- Sample 99 of seed 12. -/
def sample99 (x0 : UInt32) (x1 : Option UInt32) : UInt16 :=
  7

/-- Sample 100 of seed 12. -/
def sample100 (x0 : UInt32) : UInt8 :=
  (let y49 : UInt32 := ((let y50 : UInt32 := x0; 7) ^^^ (if x0 == 0 then 4294967295 else x0)); (0 &&& 255))

/-- Sample 101 of seed 12. -/
def sample101 (x0 : Option UInt32) : UInt16 :=
  7

/-- Sample 102 of seed 12. -/
def sample102 (x0 : UInt64) : Bool :=
  (x0 < x0 : Bool)

/-- Sample 103 of seed 12. -/
def sample103 (x0 : USize) (x1 : UInt16) : UInt16 :=
  (let y51 : Nat := 1180591620717411303424; (let y52 : UInt64 := 1; 0))

/-- Sample 104 of seed 12. -/
def sample104 (x0 : UInt64) (x1 : Option UInt32) : USize :=
  (if x0 < 7 then 1 else 0)

/-- Sample 105 of seed 12. -/
def sample105 (x0 : UInt32) : UInt32 :=
  x0

/-- Sample 106 of seed 12. -/
def sample106 (x0 : UInt8) : UInt16 :=
  (let y53 : Bool := false; 0)

/-- Sample 107 of seed 12. -/
def sample107 (x0 : UInt8) (x1 : UInt8) : UInt32 :=
  ((7 - (7 + 1)) + 7)

/-- Sample 108 of seed 12. -/
def sample108 (x0 : USize) (x1 : Option UInt32) (x2 : UInt32) : UInt8 :=
  1

/-- Sample 109 of seed 12. -/
def sample109 (x0 : UInt16) (x1 : Nat) (x2 : Option UInt32) : Nat :=
  ((1 ^^^ 7) : UInt8).toNat

/-- Sample 110 of seed 12. -/
def sample110 (x0 : USize) (x1 : Nat) : Nat :=
  (x1 + 1)

/-- Sample 111 of seed 12. -/
def sample111 (x0 : USize) (x1 : Option UInt32) (x2 : UInt16) : UInt16 :=
  (sample10 (7))

/-- Sample 112 of seed 12. -/
def sample112 (x0 : USize) (x1 : Nat) : UInt64 :=
  7

/-- Sample 113 of seed 12. -/
def sample113 (x0 : Nat) : Bool :=
  (let y54 : UInt32 := (1 &&& 200); true)

/-- Sample 114 of seed 12. -/
def sample114 (x0 : UInt32) : UInt8 :=
  (sample03 ((if x0 == 0 then (let y55 : UInt32 := 1; 1) else (if x0 < x0 then 2 else 0))) ((sample94 ((65535 &&& 7)) (7))))

/-- Sample 115 of seed 12. -/
def sample115 (x0 : USize) : Bool :=
  true

/-- Sample 116 of seed 12. -/
def sample116 (x0 : UInt16) (x1 : UInt8) : UInt16 :=
  x0

/-- Sample 117 of seed 12. -/
def sample117 (x0 : UInt64) : UInt32 :=
  (sample39 (1))

/-- Sample 118 of seed 12. -/
def sample118 (x0 : USize) (x1 : Nat) : UInt32 :=
  (let y56 : Nat := (x1 + 1); (let y57 : Bool := false; 200))

/-- Sample 119 of seed 12. -/
def sample119 (x0 : UInt64) (x1 : USize) (x2 : UInt8) : UInt64 :=
  x0

/-- Sample 120 of seed 12. -/
def sample120 (x0 : UInt64) (x1 : Nat) : Bool :=
  (if x0 < (if x0 < (x0 + x0) then (0 ^^^ x0) else (if x0 == 7 then x0 else x0)) then true else (if x0 < (x0 &&& 1) then (x0 < x0 : Bool) else (sample70 (0))))

/-- Sample 121 of seed 12. -/
def sample121 (x0 : Bool) : UInt16 :=
  (65535 ||| 1)

/-- Sample 122 of seed 12. -/
def sample122 (x0 : Bool) : Bool :=
  (let y58 : Bool := (let y59 : Bool := (x0 : Bool); (sample113 (42))); true)

/-- Sample 123 of seed 12. -/
def sample123 (x0 : UInt64) : UInt32 :=
  0

/-- Sample 124 of seed 12. -/
def sample124 (x0 : Bool) : UInt32 :=
  4294967295

end LeanCodegenTest.Corpus.RandomSeed12

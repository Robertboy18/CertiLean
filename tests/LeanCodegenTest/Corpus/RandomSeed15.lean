/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

/-!
# A random sample of typed Lean functions

Generated at random from seed 15 (125 samples); do not edit by hand.
The functions take parameters among the fixed-width scalar types, `Bool`, `Nat` and
`Option UInt32`, and combine literals, `if`, `match` on an option, `let`, fixed-width
arithmetic, `toNat` and calls of earlier samples. They are inputs of `lake exe certify`.
The module imports only `Init`.
-/

set_option linter.unusedVariables false

namespace LeanCodegenTest.Corpus.RandomSeed15

/-- Sample 0 of seed 15. -/
def sample00 (x0 : UInt8) : USize :=
  1

/-- Sample 1 of seed 15. -/
def sample01 (x0 : UInt8) : Nat :=
  255

/-- Sample 2 of seed 15. -/
def sample02 (x0 : UInt16) : UInt32 :=
  200

/-- Sample 3 of seed 15. -/
def sample03 (x0 : Bool) (x1 : UInt64) : Nat :=
  7

/-- Sample 4 of seed 15. -/
def sample04 (x0 : Nat) (x1 : UInt64) : USize :=
  (200 + (sample00 (200)))

/-- Sample 5 of seed 15. -/
def sample05 (x0 : Option UInt32) : Nat :=
  7

/-- Sample 6 of seed 15. -/
def sample06 (x0 : UInt32) : USize :=
  (if x0 == 1 then (if x0 < x0 then (1 - 4294967295) else 0) else 1)

/-- Sample 7 of seed 15. -/
def sample07 (x0 : Nat) (x1 : Option UInt32) : UInt32 :=
  (sample02 ((if false then 200 else 200)))

/-- Sample 8 of seed 15. -/
def sample08 (x0 : USize) : Bool :=
  false

/-- Sample 9 of seed 15. -/
def sample09 (x0 : UInt8) : UInt64 :=
  7

/-- Sample 10 of seed 15. -/
def sample10 (x0 : Option UInt32) : USize :=
  (match x0 with | some y1 => (match x0 with | some y2 => 4294967295 | none => 200) | none => (sample06 (200)))

/-- Sample 11 of seed 15. -/
def sample11 (x0 : UInt16) (x1 : UInt8) : UInt8 :=
  ((x1 ^^^ x1) &&& (7 + 255))

/-- Sample 12 of seed 15. -/
def sample12 (x0 : UInt32) : UInt32 :=
  (x0 * 7)

/-- Sample 13 of seed 15. -/
def sample13 (x0 : Bool) (x1 : UInt8) : USize :=
  0

/-- Sample 14 of seed 15. -/
def sample14 (x0 : UInt16) : Nat :=
  2

/-- Sample 15 of seed 15. -/
def sample15 (x0 : UInt16) (x1 : Bool) : UInt32 :=
  ((if x0 == 0 then 1 else 200) ||| (sample02 (x0)))

/-- Sample 16 of seed 15. -/
def sample16 (x0 : Nat) (x1 : UInt64) : USize :=
  (if x1 < (sample09 ((200 ||| 0))) then (let y3 : Nat := (let y4 : UInt8 := 200; 7); 7) else (sample00 ((sample11 (65535) (1)))))

/-- Sample 17 of seed 15. -/
def sample17 (x0 : Bool) : UInt16 :=
  (if false then (let y5 : UInt32 := (let y6 : USize := 1; 200); (65535 &&& 1)) else ((let y7 : Bool := true; 200) * (let y8 : UInt8 := 255; 0)))

/-- Sample 18 of seed 15. -/
def sample18 (x0 : Option UInt32) (x1 : Option UInt32) (x2 : UInt8) : UInt32 :=
  ((sample15 (200) (true)) * 200)

/-- Sample 19 of seed 15. -/
def sample19 (x0 : Bool) (x1 : Option UInt32) : USize :=
  1

/-- Sample 20 of seed 15. -/
def sample20 (x0 : UInt32) : Nat :=
  (sample01 ((sample11 ((1 * 7)) ((if x0 == 7 then 1 else 255)))))

/-- Sample 21 of seed 15. -/
def sample21 (x0 : USize) (x1 : UInt32) : UInt64 :=
  (let y9 : UInt64 := (if x0 < (x0 &&& 200) then (sample09 (200)) else 200); y9)

/-- Sample 22 of seed 15. -/
def sample22 (x0 : Bool) (x1 : UInt16) : Nat :=
  (sample03 (x0) (1))

/-- Sample 23 of seed 15. -/
def sample23 (x0 : USize) (x1 : USize) (x2 : UInt64) : UInt16 :=
  ((1 * 65535) - (let y10 : USize := 4294967295; 7))

/-- Sample 24 of seed 15. -/
def sample24 (x0 : UInt16) (x1 : UInt8) (x2 : USize) : Nat :=
  7

/-- Sample 25 of seed 15. -/
def sample25 (x0 : Bool) : Nat :=
  255

/-- Sample 26 of seed 15. -/
def sample26 (x0 : Bool) (x1 : Nat) : Bool :=
  (!x0 : Bool)

/-- Sample 27 of seed 15. -/
def sample27 (x0 : UInt64) (x1 : Nat) (x2 : UInt16) : Bool :=
  (if x0 < x0 then false else false)

/-- Sample 28 of seed 15. -/
def sample28 (x0 : UInt64) : USize :=
  (if x0 < x0 then (if x0 < x0 then 1 else 1) else (200 ||| 1))

/-- Sample 29 of seed 15. -/
def sample29 (x0 : Nat) : Nat :=
  (255 : UInt8).toNat

/-- Sample 30 of seed 15. -/
def sample30 (x0 : Nat) : Nat :=
  x0

/-- Sample 31 of seed 15. -/
def sample31 (x0 : UInt32) (x1 : UInt8) : UInt16 :=
  ((200 ||| 1) * (sample17 (false)))

/-- Sample 32 of seed 15. -/
def sample32 (x0 : Bool) (x1 : UInt32) (x2 : UInt32) : UInt16 :=
  0

/-- Sample 33 of seed 15. -/
def sample33 (x0 : Bool) (x1 : UInt32) : UInt16 :=
  200

/-- Sample 34 of seed 15. -/
def sample34 (x0 : Option UInt32) : UInt16 :=
  65535

/-- Sample 35 of seed 15. -/
def sample35 (x0 : Bool) : UInt64 :=
  200

/-- Sample 36 of seed 15. -/
def sample36 (x0 : UInt32) (x1 : Bool) : Nat :=
  4294967296

/-- Sample 37 of seed 15. -/
def sample37 (x0 : Option UInt32) : Bool :=
  (let y11 : Nat := (255 + 1); (false : Bool))

/-- Sample 38 of seed 15. -/
def sample38 (x0 : UInt16) (x1 : UInt32) : UInt32 :=
  (let y12 : USize := 0; ((x1 * 200) - (x1 + 1)))

/-- Sample 39 of seed 15. -/
def sample39 (x0 : UInt16) : UInt64 :=
  ((sample35 (true)) ^^^ (sample09 (200)))

/-- Sample 40 of seed 15. -/
def sample40 (x0 : UInt8) : UInt16 :=
  ((65535 ||| 1) * (let y13 : UInt32 := 200; 7))

/-- Sample 41 of seed 15. -/
def sample41 (x0 : Option UInt32) (x1 : Nat) (x2 : USize) : USize :=
  x2

/-- Sample 42 of seed 15. -/
def sample42 (x0 : Bool) : UInt64 :=
  (let y14 : UInt64 := 0; 0)

/-- Sample 43 of seed 15. -/
def sample43 (x0 : UInt8) (x1 : USize) : Nat :=
  (sample20 (1))

/-- Sample 44 of seed 15. -/
def sample44 (x0 : UInt32) : UInt8 :=
  1

/-- Sample 45 of seed 15. -/
def sample45 (x0 : UInt16) (x1 : USize) : USize :=
  ((let y15 : USize := (sample00 (1)); x1) + ((x1 - 4294967295) * (x1 + x1)))

/-- Sample 46 of seed 15. -/
def sample46 (x0 : Bool) : USize :=
  1

/-- Sample 47 of seed 15. -/
def sample47 (x0 : UInt16) (x1 : Nat) : UInt16 :=
  x0

/-- Sample 48 of seed 15. -/
def sample48 (x0 : USize) : Nat :=
  ((let y16 : UInt32 := (0 + 200); 2) + 1)

/-- Sample 49 of seed 15. -/
def sample49 (x0 : Option UInt32) (x1 : UInt16) : Bool :=
  (sample37 ((let y17 : UInt64 := 7; x0)))

/-- Sample 50 of seed 15. -/
def sample50 (x0 : UInt64) (x1 : Option UInt32) (x2 : Bool) : UInt64 :=
  (sample42 ((match x1 with | some y18 => false | none => x2)))

/-- Sample 51 of seed 15. -/
def sample51 (x0 : Bool) (x1 : Option UInt32) (x2 : Bool) : UInt32 :=
  (if false then 4294967295 else (4294967295 ^^^ 200))

/-- Sample 52 of seed 15. -/
def sample52 (x0 : UInt16) (x1 : UInt32) (x2 : UInt8) : UInt64 :=
  (sample09 ((255 - 200)))

/-- Sample 53 of seed 15. -/
def sample53 (x0 : Option UInt32) : UInt32 :=
  (sample02 (1))

/-- Sample 54 of seed 15. -/
def sample54 (x0 : Bool) : USize :=
  (let y19 : USize := (if false then 1 else 200); 1)

/-- Sample 55 of seed 15. -/
def sample55 (x0 : USize) : UInt64 :=
  (let y20 : Bool := false; 18446744073709551615)

/-- Sample 56 of seed 15. -/
def sample56 (x0 : UInt32) : Nat :=
  (if x0 < x0 then 0 else 0)

/-- Sample 57 of seed 15. -/
def sample57 (x0 : UInt8) (x1 : UInt8) : UInt64 :=
  (let y21 : UInt64 := (18446744073709551615 * (if x0 < x0 then 1 else 0)); (if x0 == 0 then (let y22 : UInt16 := 200; 7) else (let y23 : UInt32 := 4294967295; y21)))

/-- Sample 58 of seed 15. -/
def sample58 (x0 : UInt32) (x1 : UInt64) (x2 : UInt64) : Bool :=
  (x2 == 18446744073709551615 : Bool)

/-- Sample 59 of seed 15. -/
def sample59 (x0 : Nat) : UInt64 :=
  0

/-- Sample 60 of seed 15. -/
def sample60 (x0 : USize) (x1 : UInt16) : UInt64 :=
  (let y24 : UInt16 := (let y25 : UInt16 := (sample33 (false) (200)); x1); ((if x1 < x1 then 0 else 200) - (if x0 == 0 then 1 else 0)))

/-- Sample 61 of seed 15. -/
def sample61 (x0 : Option UInt32) : UInt64 :=
  (if false then 0 else 200)

/-- Sample 62 of seed 15. -/
def sample62 (x0 : UInt64) : UInt8 :=
  (1 - (let y26 : UInt16 := 200; 255))

/-- Sample 63 of seed 15. -/
def sample63 (x0 : USize) : Bool :=
  (sample26 (true) (0))

/-- Sample 64 of seed 15. -/
def sample64 (x0 : UInt8) (x1 : UInt8) : UInt32 :=
  (let y27 : USize := 200; (4294967295 ||| 7))

/-- Sample 65 of seed 15. -/
def sample65 (x0 : UInt8) (x1 : UInt16) (x2 : Option UInt32) : Bool :=
  (let y28 : UInt64 := (200 ||| 0); (match x2 with | some y29 => true | none => true))

/-- Sample 66 of seed 15. -/
def sample66 (x0 : UInt32) (x1 : UInt32) : UInt32 :=
  (if x1 == 4294967295 then (let y30 : Bool := (sample63 (200)); x1) else x1)

/-- Sample 67 of seed 15. -/
def sample67 (x0 : UInt16) (x1 : UInt8) : UInt8 :=
  x1

/-- Sample 68 of seed 15. -/
def sample68 (x0 : UInt32) (x1 : UInt64) (x2 : USize) : Nat :=
  7

/-- Sample 69 of seed 15. -/
def sample69 (x0 : Bool) (x1 : UInt16) : Nat :=
  (if x0 then (if x1 == 1 then (sample14 (x1)) else (if x1 < 1 then 1 else 42)) else (if x1 == 65535 then (x1 : UInt16).toNat else (sample36 (4294967295) (true))))

/-- Sample 70 of seed 15. -/
def sample70 (x0 : USize) (x1 : UInt64) : USize :=
  (x0 * (if x1 == 0 then 0 else x0))

/-- Sample 71 of seed 15. -/
def sample71 (x0 : Bool) : Bool :=
  x0

/-- Sample 72 of seed 15. -/
def sample72 (x0 : UInt16) : UInt32 :=
  (7 ||| 0)

/-- Sample 73 of seed 15. -/
def sample73 (x0 : Nat) (x1 : Option UInt32) : Bool :=
  (if false then true else (sample65 ((255 &&& 7)) (200) ((if false then none else x1))))

/-- Sample 74 of seed 15. -/
def sample74 (x0 : UInt16) : UInt64 :=
  7

/-- Sample 75 of seed 15. -/
def sample75 (x0 : UInt64) (x1 : USize) (x2 : UInt32) : UInt8 :=
  (let y31 : UInt16 := 1; 200)

/-- Sample 76 of seed 15. -/
def sample76 (x0 : UInt8) (x1 : Bool) : UInt16 :=
  7

/-- Sample 77 of seed 15. -/
def sample77 (x0 : UInt64) (x1 : Bool) : UInt8 :=
  200

/-- Sample 78 of seed 15. -/
def sample78 (x0 : UInt32) (x1 : Nat) : UInt32 :=
  x0

/-- Sample 79 of seed 15. -/
def sample79 (x0 : UInt16) (x1 : UInt32) : UInt16 :=
  (if x1 == 0 then x0 else (let y32 : UInt8 := 7; (65535 &&& x0)))

/-- Sample 80 of seed 15. -/
def sample80 (x0 : USize) : UInt8 :=
  (sample77 ((let y33 : Bool := (x0 == 4294967295 : Bool); (sample52 (0) (200) (255)))) ((sample26 ((let y34 : UInt64 := 18446744073709551615; true)) ((sample24 (7) (200) (x0))))))

/-- Sample 81 of seed 15. -/
def sample81 (x0 : UInt64) (x1 : Nat) (x2 : USize) : Bool :=
  (sample71 ((sample71 (true))))

/-- Sample 82 of seed 15. -/
def sample82 (x0 : USize) (x1 : UInt8) : Bool :=
  (let y35 : USize := (let y36 : Bool := true; (7 - 4294967295)); (sample37 (none)))

/-- Sample 83 of seed 15. -/
def sample83 (x0 : UInt32) (x1 : Bool) (x2 : Bool) : Bool :=
  (sample26 ((sample73 ((42 + 1)) (some 7))) (7))

/-- Sample 84 of seed 15. -/
def sample84 (x0 : UInt64) (x1 : Bool) : UInt64 :=
  (sample21 (0) (0))

/-- Sample 85 of seed 15. -/
def sample85 (x0 : Bool) (x1 : Bool) (x2 : UInt64) : UInt64 :=
  (let y37 : UInt32 := ((4294967295 + 1) + 1); x2)

/-- Sample 86 of seed 15. -/
def sample86 (x0 : Bool) (x1 : Nat) : UInt16 :=
  1

/-- Sample 87 of seed 15. -/
def sample87 (x0 : UInt64) : UInt8 :=
  200

/-- Sample 88 of seed 15. -/
def sample88 (x0 : Option UInt32) (x1 : Bool) : UInt8 :=
  (match x0 with | some y38 => (if y38 == 4294967295 then 1 else 255) | none => (let y39 : UInt8 := (sample75 (18446744073709551615) (1) (7)); (1 ||| 0)))

/-- Sample 89 of seed 15. -/
def sample89 (x0 : UInt8) (x1 : Nat) : UInt8 :=
  (if x0 < (if x0 < (let y40 : UInt64 := 18446744073709551615; x0) then x0 else 255) then (if x0 == 255 then (if x0 == 200 then x0 else x0) else (if x0 < x0 then x0 else 1)) else (x0 * (if x0 == 1 then x0 else x0)))

/-- Sample 90 of seed 15. -/
def sample90 (x0 : Nat) (x1 : USize) (x2 : UInt8) : Nat :=
  ((sample36 ((sample02 (200))) (true)) + 1)

/-- Sample 91 of seed 15. -/
def sample91 (x0 : UInt8) (x1 : UInt16) : UInt8 :=
  ((if x1 == 1 then 0 else x0) * 7)

/-- Sample 92 of seed 15. -/
def sample92 (x0 : UInt16) : Nat :=
  65536

/-- Sample 93 of seed 15. -/
def sample93 (x0 : USize) : UInt64 :=
  200

/-- Sample 94 of seed 15. -/
def sample94 (x0 : UInt16) : UInt16 :=
  (if x0 < (sample23 (1) (7) (200)) then x0 else (sample47 (x0) (4294967296)))

/-- Sample 95 of seed 15. -/
def sample95 (x0 : UInt32) (x1 : Option UInt32) : USize :=
  (match x1 with | some y41 => (let y42 : UInt16 := 7; 7) | none => (match x1 with | some y43 => 0 | none => 1))

/-- Sample 96 of seed 15. -/
def sample96 (x0 : UInt64) : Nat :=
  (200 : UInt8).toNat

/-- Sample 97 of seed 15. -/
def sample97 (x0 : UInt64) (x1 : Option UInt32) (x2 : UInt8) : USize :=
  (match x1 with | some y44 => 0 | none => 7)

/-- Sample 98 of seed 15. -/
def sample98 (x0 : UInt32) : USize :=
  (let y45 : USize := 7; y45)

/-- Sample 99 of seed 15. -/
def sample99 (x0 : UInt32) : UInt64 :=
  (if x0 == 0 then (let y46 : UInt64 := 18446744073709551615; y46) else 200)

/-- Sample 100 of seed 15. -/
def sample100 (x0 : Option UInt32) (x1 : UInt32) (x2 : USize) : UInt64 :=
  ((200 - (18446744073709551615 * 0)) ^^^ (1 - 18446744073709551615))

/-- Sample 101 of seed 15. -/
def sample101 (x0 : Nat) : UInt16 :=
  7

/-- Sample 102 of seed 15. -/
def sample102 (x0 : Option UInt32) : UInt16 :=
  1

/-- Sample 103 of seed 15. -/
def sample103 (x0 : UInt16) : Bool :=
  false

/-- Sample 104 of seed 15. -/
def sample104 (x0 : UInt32) : UInt64 :=
  ((let y47 : UInt8 := (200 * 200); 18446744073709551615) + (sample42 ((let y48 : Bool := true; true))))

/-- Sample 105 of seed 15. -/
def sample105 (x0 : UInt16) (x1 : Nat) : UInt8 :=
  (sample80 (((let y49 : USize := 200; 4294967295) ^^^ 1)))

/-- Sample 106 of seed 15. -/
def sample106 (x0 : Bool) : UInt64 :=
  (1 &&& (sample09 (200)))

/-- Sample 107 of seed 15. -/
def sample107 (x0 : USize) (x1 : Nat) (x2 : Option UInt32) : Bool :=
  (sample58 (((sample02 (7)) ||| (if x0 == 7 then 4294967295 else 1))) ((if x0 < (sample98 (7)) then (match x2 with | some y50 => 1 | none => 200) else (if x0 < x0 then 7 else 7))) (((200 - 7) ^^^ 0)))

/-- Sample 108 of seed 15. -/
def sample108 (x0 : Bool) (x1 : UInt32) : USize :=
  (7 + (sample97 ((if x1 < x1 then 1 else 0)) ((if x1 < x1 then some 7 else some 7)) (200)))

/-- Sample 109 of seed 15. -/
def sample109 (x0 : UInt64) : UInt8 :=
  (1 &&& 1)

/-- Sample 110 of seed 15. -/
def sample110 (x0 : UInt32) : USize :=
  (((if x0 == 0 then 1 else 200) ||| 4294967295) ^^^ 1)

/-- Sample 111 of seed 15. -/
def sample111 (x0 : Nat) (x1 : UInt16) : USize :=
  ((let y51 : UInt16 := (let y52 : USize := 7; x1); (let y53 : Bool := true; 4294967295)) &&& (if x1 < (x1 ||| x1) then (if x1 < 1 then 200 else 4294967295) else (1 ||| 7)))

/-- Sample 112 of seed 15. -/
def sample112 (x0 : Option UInt32) (x1 : Option UInt32) : UInt8 :=
  0

/-- Sample 113 of seed 15. -/
def sample113 (x0 : UInt8) (x1 : Option UInt32) (x2 : UInt64) : UInt16 :=
  200

/-- Sample 114 of seed 15. -/
def sample114 (x0 : Nat) : UInt16 :=
  (((if true then 0 else 1) - (let y54 : Nat := 7; 0)) - 1)

/-- Sample 115 of seed 15. -/
def sample115 (x0 : USize) : UInt64 :=
  7

/-- Sample 116 of seed 15. -/
def sample116 (x0 : UInt64) : UInt32 :=
  7

/-- Sample 117 of seed 15. -/
def sample117 (x0 : Option UInt32) (x1 : USize) (x2 : Nat) : UInt32 :=
  (sample64 (255) (0))

/-- Sample 118 of seed 15. -/
def sample118 (x0 : USize) : Nat :=
  4294967296

/-- Sample 119 of seed 15. -/
def sample119 (x0 : Bool) (x1 : Option UInt32) : USize :=
  0

/-- Sample 120 of seed 15. -/
def sample120 (x0 : Nat) : UInt32 :=
  200

/-- Sample 121 of seed 15. -/
def sample121 (x0 : Option UInt32) : UInt32 :=
  0

/-- Sample 122 of seed 15. -/
def sample122 (x0 : UInt8) : UInt32 :=
  (0 ||| 7)

/-- Sample 123 of seed 15. -/
def sample123 (x0 : Option UInt32) : Nat :=
  (match x0 with | some y55 => (match x0 with | some y56 => 4294967296 | none => 65536) | none => 1)

/-- Sample 124 of seed 15. -/
def sample124 (x0 : UInt32) : Bool :=
  (if x0 < (sample18 ((if x0 < x0 then some 7 else some 7)) ((let y57 : Nat := 7; none)) (7)) then (let y58 : UInt16 := (1 &&& 200); (if y58 < y58 then false else true)) else (let y59 : UInt16 := (let y60 : UInt8 := 200; 65535); (sample65 (1) (1) (some 7))))

end LeanCodegenTest.Corpus.RandomSeed15

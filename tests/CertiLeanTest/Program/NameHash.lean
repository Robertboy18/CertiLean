/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Program.Ground.NameHash

/-!
# The model of the hash of a `Name`

`mixHash64`, `mixHash32`, `stringHash` and `nameHash` agree with `mixHash`, the extern `mixHash32`,
`String.hash` and `Name.hash` on these inputs in the interpreter, which runs the compiled externs
(`String.hash` is the runtime's `lean_string_hash`): strings of every length from 0 to 17 bytes, so
every tail length of the 8-byte blocks of MurmurHash64A, the same lengths with bytes above `0x7f`
(two-byte characters after zero or one ASCII byte, so the tail bytes are UTF-8 continuation and lead
bytes), strings with characters of 2, 3 and 4 bytes, and names with string and number components, one
of them at least `UInt64.size`. The kernel evaluates the definitions: some of the values are checked
by `decide +kernel`, against the numbers that the externs print.
-/

open CertiLean.EmitC.ToClight

#guard [(0 : UInt64), 1, 1723, 123456789, 0xffffffffffffffff].all fun a =>
  [(0 : UInt64), 7, 11, 0x8000000000000000].all fun b => mixHash64 a b == mixHash a b

#guard [(0 : UInt32), 1, 1723, 123456789, 0xffffffff].all fun a =>
  [(0 : UInt32), 7, 11, 0x80000000].all fun b =>
    CertiLean.EmitC.ToClight.mixHash32 a b == _root_.mixHash32 a b

#guard ((List.range 18).map fun n => String.ofList (List.replicate n 'q')).all fun s =>
  stringHash s == s.hash

#guard ["a", "ab", "abcdefgh", "abcdefghi", "Lean", "CertiLean.EndToEnd", "héllo ∀"].all
  fun s => stringHash s == s.hash

#guard ((List.range 9).map fun n => String.ofList (List.replicate n 'é')).all fun s =>
  stringHash s == s.hash

#guard ((List.range 9).map fun n => "x" ++ String.ofList (List.replicate n 'é')).all fun s =>
  stringHash s == s.hash

#guard ["𝔸", "a𝔸", "ab𝔸cd", "∀x∀y∀z", "日本語のテキスト",
    String.ofList ([0x7f, 0x80, 0x7ff, 0x800, 0xffff, 0x10000, 0x10ffff].map Char.ofNat)].all
  fun s => stringHash s == s.hash

#guard [`a, `Lean.Meta.Defs, `x.certified.ground, .num `_uniq 231, .num .anonymous (2 ^ 64),
  .num (.str .anonymous "") 0].all fun n => nameHash n == n.hash

example : stringHash "a" = 15917291556903334389 := by decide +kernel

example : stringHash "CertiLean.EndToEnd" = 11682476358672220007 := by decide +kernel

example : stringHash "héllo ∀" = 13126460605370913763 := by decide +kernel

example : nameHash `Lean.Meta.Defs = 5528274460448637250 := by decide +kernel

example : nameHash `x.certified.ground = 9494223477688921542 := by decide +kernel

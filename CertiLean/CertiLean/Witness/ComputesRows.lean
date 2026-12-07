/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.Tactic.Codegen.Certify

/-!
# The assembly of a call of a function with a result of at most 32 bits computes the Lean definition

`computes_witness` (`CertiLean.Entry`) takes the result row from the type of the call and checks
that `f.codegen.returnsValue` states the result scalar of that row. At a function certified by
`certify_codegen` below whose result row is `uint8` or `uint16` it adds every
premise of `computes`, with the word the zero-extension to 32 bits, and at a `Char` result, the row
`uint32` of its value, every premise of `computes_uint32`, each checked by the kernel, and
`computes`: at every external-call model, the only behaviour of the x86-64 assembly `tp` that
CompCert4Lean compiles from the entry `lean_codegen_entry` calling the function on the arguments is
to terminate with the empty trace and `Translate.int32` of the cast of the row of the Lean
definition at the arguments. The value comes from `f.codegen.returnsValue`; no run of the LCNF
gives it.
- `Computes.pickByte.computes`: `(pickByte true 7 9).toUInt32`, a `UInt8` result (one example);
- `Computes.lastShort.computes`: `(lastShort 1 300).toUInt32`, a `UInt16` result (one example);
- `Computes.isWarm.computes`: `(isWarm .red).toUInt8.toUInt32`, a `Bool` result (one example);
- `Computes.nextShade.computes`: `(nextShade .blue).ctorIdx.toUInt8.toUInt32`, the result of an
  enumeration of three constructors, which Lean represents by a byte (one example);
- `Computes.pickChar.computes`: `(pickChar false 'a' 'b').val`, a `Char` result (one example).

In each namespace `computes_witness` also adds `every`: at every argument, every assembly that
CompCert compiles from the translation of the entry program has the behaviour of `computes` at
that argument (`computesEvery`, from the kernel checks at the one argument; the compile equation
stays a premise).
-/

namespace CertiLean.Rows

/-- The first byte when `b` holds, else the second. -/
def pickByte (b : Bool) (x y : UInt8) : UInt8 := if b then x else y

/-- The second of a byte and a 16-bit word. -/
def lastShort (_ : UInt8) (y : UInt16) : UInt16 := y

/-- Three shades, an enumeration. -/
inductive Shade where
  | red
  | green
  | blue

/-- Whether a shade is warm: only `red` is. -/
def isWarm : Shade → Bool
  | .red => true
  | .green => false
  | .blue => false

/-- The next shade: `red`, `green`, `blue` in a cycle. -/
def nextShade : Shade → Shade
  | .red => .green
  | .green => .blue
  | .blue => .red

/-- The first character when `b` holds, else the second. -/
def pickChar (b : Bool) (c d : Char) : Char := if b then c else d

certify_codegen pickByte
certify_codegen lastShort
certify_codegen isWarm
certify_codegen nextShade
certify_codegen pickChar

end CertiLean.Rows

open LeanCodegen.EmitC

computes_witness CertiLean.Computes.pickByte
  (call := CertiLean.Rows.pickByte true 7 9)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness CertiLean.Computes.lastShort
  (call := CertiLean.Rows.lastShort 1 300)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0) (row := uint16)

computes_witness CertiLean.Computes.isWarm
  (call := CertiLean.Rows.isWarm .red)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness CertiLean.Computes.nextShade
  (call := CertiLean.Rows.nextShade .blue)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

computes_witness CertiLean.Computes.pickChar
  (call := CertiLean.Rows.pickChar false 'a' 'b')
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

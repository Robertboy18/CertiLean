/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Entry
import LeanCodegen.Tactic.Codegen.Certify

/-!
# The assembly of calls that return `lean_box(0)` at a result type with one value

`computes_witness` (`CertiLean.Entry`) takes the row `single` from a result type with one value
(LeanCodegen's `singleValued?`: an inductive type with one constructor and no indices whose
values are all equal, such as `Unit` or a structure without fields). It states `computes` only
when certify states `f.codegen.returnsValue` with the result scalar `.uint64 (taggedWord 0)`,
which LeanCodegen does at every runtime interface when the Clight body returns `lean_box(0)`, the
tagged word `taggedWord 0 = 1`. The type alone does not fix the representation: `Unit × Token`
has one value, but Lean represents it by a constructor object with two fields. The row is the
`nat` row at the tagged index `0`: at a function certified by `certify_codegen` below it adds every
premise of `computes_nat`, each checked by the kernel, and `computes`: at every external-call
model, the only behaviour of the x86-64 assembly `tp` that CompCert4Lean compiles from the entry
`lean_codegen_entry` calling the function on the arguments is to terminate with the empty trace
and `Translate.int32 (taggedWord 0).toUInt32`, the exit word `1`. A type with one value carries no
information, so this word is all there is to compute.
- `Computes.unitOf.computes`: `unitOf 7`, a `UInt32` argument and a `Unit` result (one example);
- `Computes.unitConst.computes`: `unitConst`, a constant of type `Unit` (one example);
- `Computes.tokenOf.computes`: `tokenOf true`, a `Bool` argument and a structure without fields
  (one example; the row is taken from the type, without `(row := single)`).

In each namespace `computes_witness` also adds `every`: at every argument, every assembly that
CompCert compiles from the translation of the entry program has the behaviour of `computes` at
that argument (`computesEvery`, from the kernel checks at the one argument; the compile equation
stays a premise). The last two commands are refusals: `Lean.instInhabitedName` is also
`lean_box(0)`, but its type has more than one value, so it has no row; `pairOf 3` has the row
`single`, but certify states no return theorem for `pairOf`, so the command stops before any
kernel check.
-/

namespace CertiLean.SingleRows

/-- The unit, ignoring a word. -/
def unitOf (_ : UInt32) : Unit := ()

/-- The unit, a constant. -/
def unitConst : Unit := ()

/-- A structure without fields. -/
structure Token where

/-- The token, ignoring a Boolean. -/
def tokenOf (_ : Bool) : Token := ⟨⟩

/-- The pair of the unit and the token, ignoring a byte. -/
def pairOf (_ : UInt8) : Unit × Token := ((), ⟨⟩)

certify_codegen unitOf
certify_codegen unitConst
certify_codegen tokenOf
certify_codegen pairOf

end CertiLean.SingleRows

open LeanCodegen.EmitC

computes_witness CertiLean.Computes.unitOf
  (call := CertiLean.SingleRows.unitOf 7)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0) (row := single)

computes_witness CertiLean.Computes.unitConst
  (call := CertiLean.SingleRows.unitConst)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0) (row := single)

computes_witness CertiLean.Computes.tokenOf
  (call := CertiLean.SingleRows.tokenOf true)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

/--
error: computes_witness: the type
  Inhabited Lean.Name
of the call
  Lean.instInhabitedName
is not a scalar result: `Bool`, `Char`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`, `Nat`, an enumeration with 2 to 255 constructors, a structure with one field of such a type other than `Nat`, or a type with one value
-/
#guard_msgs in
computes_witness CertiLean.Computes.nameDefault
  (call := Lean.instInhabitedName)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

/--
error: computes_witness: neither theorem states `Returns program function arguments s` at the arguments with the result scalar of the call
  CertiLean.SingleRows.pairOf 3
which is
  LeanCodegen.Runtime.Scalar.uint64 (LeanCodegen.CompCert.V318.Concrete.Runtime.taggedWord 0)
CertiLean.SingleRows.pairOf.codegen.returnsValue: no such declaration
CertiLean.SingleRows.pairOf.codegen.returns: no such declaration
-/
#guard_msgs in
computes_witness CertiLean.Computes.pairOf
  (call := CertiLean.SingleRows.pairOf 3)
  (entry := LP64ClightContext.sourceIdentifier "lean_codegen_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

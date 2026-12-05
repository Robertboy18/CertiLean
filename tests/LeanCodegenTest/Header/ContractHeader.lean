/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# Tests for the contract route at the inline-closure header

A function that projects a field of an object (`proj[i]`) and compares it with a comparison of the
contract registry, as `Rat.isInt` (`a.den == 1`), `Std.HashMap.Raw.isEmpty` (`m.size == 0`) and
the `DecidableEq` instances of the structures of `Std.Time` (`Int.decEq` on each field) do, needs
the facts of the generated-main projection helpers that the profile `BodyProfile.contract` of the
contract route lacks. `certify_codegen` evaluates it with the inline-closure header
(`Closing.Input.inlineClosure` is `true`, the examples below) and certifies it on the contract
route at that header (the fragment `contract`): for `Frac.isInt` (`a.den == 1` on a structure with
an `Int` and a `Nat` field, the calls of `Nat.decEq`) and the `DecidableEq` of a structure of two
`Int` fields (`instDecidableEqSpan.decEq`, the calls of `Int.decEq`), the generated theorem
`f.codegen.refines` is `EndToEnd.HeaderContractCallRefines` over the generated program, function,
declaration and body: claim level 1 under the contract scope, for the runtime
`EndToEnd.headerContractRuntime` at every entry world and entry heap, from every call world that
extends the entry world where the ghost `MpzGhost.withWord` reads each MPZ object of the source
heap (`MpzTied`).
-/
namespace LeanCodegenTest.Header.ContractHeader

/-- A fraction with an `Int` numerator and a `Nat` denominator, as `Rat`. -/
structure Frac where
  /-- The numerator. -/
  num : Int
  /-- The denominator. -/
  den : Nat

/-- Whether the denominator of `a` is `1`, as `Rat.isInt`. -/
def Frac.isInt (a : Frac) : Bool := a.den == 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen Frac.isInt

/-- The claim of `Frac.isInt`: its Clight function refines its body under the contracts at the
inline-closure header. -/
theorem Frac.isInt_headerContractCallRefines :
    LeanCodegen.EndToEnd.HeaderContractCallRefines Frac.isInt.codegen.program
      Frac.isInt.codegen.function Frac.isInt.codegen.declaration Frac.isInt.codegen.code :=
  Frac.isInt.codegen.refines

/-- The program of `Frac.isInt` is assembled with the inline-closure header. -/
example : Frac.isInt.codegen.input.inlineClosure = true := rfl

/-- A span of seconds and nanoseconds, as the `Duration` of `Std.Time`. -/
structure Span where
  /-- The seconds. -/
  second : Int
  /-- The nanoseconds. -/
  nano : Int
  deriving DecidableEq

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen instDecidableEqSpan.decEq

/-- The claim of the `DecidableEq` of `Span`: its Clight function refines its body under the
contracts at the inline-closure header. -/
theorem instDecidableEqSpan_decEq_headerContractCallRefines :
    LeanCodegen.EndToEnd.HeaderContractCallRefines instDecidableEqSpan.decEq.codegen.program
      instDecidableEqSpan.decEq.codegen.function instDecidableEqSpan.decEq.codegen.declaration
      instDecidableEqSpan.decEq.codegen.code :=
  instDecidableEqSpan.decEq.codegen.refines

/-- The program of the `DecidableEq` of `Span` is assembled with the inline-closure header. -/
example : instDecidableEqSpan.decEq.codegen.input.inlineClosure = true := rfl

#print axioms Frac.isInt_headerContractCallRefines
#print axioms instDecidableEqSpan_decEq_headerContractCallRefines

end LeanCodegenTest.Header.ContractHeader

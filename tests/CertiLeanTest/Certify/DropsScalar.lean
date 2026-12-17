/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Claims of the contract route with drops from the initial memory, at scalar parameters

The contract module route with count steps and drops proves its claim from every caller whose
memory has the counts and is tied to the ghost of the entry, on arguments that are big numbers at
the parameters that the body drops or passes to a call of the module (`countedBigArguments`). At an
entry whose parameters all have scalar types no argument is a heap address, so certify states
`f.certified.refines` from the initial memory of the program and the empty source heap, with no
premise about the caller: `EndToEnd.ScalarEntry` of the form of the claim from the initial memory
(`CountedDropsModuleInitialRunsAtPrims` at the arguments of the claim), by
`CountedDropsModuleCallRefinesAtPrims.initialRuns`. The claim from every such caller is
`f.certified.counted`.

* `ordinalOf`, the ordinal of a character among the Unicode scalar values (the body of
  `Char.ordinal`), releases the natural of its code point after a call of `Nat.sub`: its claim from
  every caller is `Closing.Input.CountedDropsNatArithModuleCallRefines`, and its claim from the
  initial memory `CountedDropsNatArithModuleInitialRuns`.
* `instBEqSide.beq`, the derived `BEq` of an enumeration, compares the indices of the constructors
  of its arguments at the inline-closure header. The module retains `Side.ctorIdx` as an
  explicit member, not a call of the comparator. The comparator's claim
  from every caller is `HeaderCountedDropsModuleCallRefines`, and its claim from the initial memory
  `HeaderCountedDropsModuleInitialRuns`.

Both are examples. `CountedDropsModuleCallRefinesAtPrims.initialRuns` holds for every program,
module, function, declaration and body, and certify states the claim from the initial memory for
every function of the five claims of these routes whose parameters all have scalar types.
-/

namespace CertiLean.Tactic.DropsScalarTests

open CertiLean.EndToEnd

/-- The ordinal of a character among the Unicode scalar values (the body of `Char.ordinal`): its
code point as a natural, less `2048` above the surrogates. -/
def ordinalOf (c : Char) : Nat := if c.val < 0xd800 then c.val.toNat else c.val.toNat - 2048

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ordinalOf

/-- The claim of `ordinalOf` at its module, from every caller whose memory has the counts. -/
example : Closing.Input.CountedDropsNatArithModuleCallRefines ordinalOf.certified.program
    (List.map Closing.Input.declaration [ordinalOf.certified.input]) ordinalOf.certified.function
    ordinalOf.certified.declaration ordinalOf.certified.code :=
  ordinalOf.certified.counted

/-- The claim of `ordinalOf` from the initial memory and the empty source heap, with the fact
that its parameter has a scalar type. -/
example : ScalarEntry ordinalOf.certified.declaration
    (CountedDropsNatArithModuleInitialRuns ordinalOf.certified.program
      (List.map Closing.Input.declaration [ordinalOf.certified.input]) ordinalOf.certified.function
      ordinalOf.certified.declaration ordinalOf.certified.code) :=
  ordinalOf.certified.refines

/-- The parameter of `ordinalOf` has a scalar type. -/
example : scalarParameters ordinalOf.certified.declaration.params.toList = true :=
  ordinalOf.certified.refines.1

/-- An enumeration with a derived `BEq`. -/
inductive Side
  | left
  | right
  deriving BEq

/-- error: certilean: R (record): with_members needs a member distinct from the primary root -/
#guard_msgs in
certilean instBEqSide.beq with_members []

/-- error: certilean: R (record): with_members needs a member distinct from the primary root -/
#guard_msgs in
certilean instBEqSide.beq with_members [instBEqSide.beq, instBEqSide.beq]

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean instBEqSide.beq with_members [Side.ctorIdx]

/-- The claim of `instBEqSide.beq` at its module, from every caller whose memory has the counts. -/
example : HeaderCountedDropsModuleCallRefines instBEqSide.beq.certified.program
    (List.map Closing.Input.declaration
      [instBEqSide.beq.certified.input,
        instBEqSide.beq.certified.callee.CertiLean.Tactic.DropsScalarTests.Side.ctorIdx.input])
    instBEqSide.beq.certified.function instBEqSide.beq.certified.declaration
    instBEqSide.beq.certified.code :=
  instBEqSide.beq.certified.counted

/-- The claim of `instBEqSide.beq` from the initial memory and the empty source heap, with the
fact that its parameters have scalar types. -/
example : ScalarEntry instBEqSide.beq.certified.declaration
    (HeaderCountedDropsModuleInitialRuns instBEqSide.beq.certified.program
      (List.map Closing.Input.declaration
        [instBEqSide.beq.certified.input,
          instBEqSide.beq.certified.callee.CertiLean.Tactic.DropsScalarTests.Side.ctorIdx.input])
      instBEqSide.beq.certified.function instBEqSide.beq.certified.declaration
      instBEqSide.beq.certified.code) :=
  instBEqSide.beq.certified.refines

open CompCert.V318 in
example : ∀ value : Side, Runtime.Header.Inline.Computes instBEqSide.beq.certified.program
    (dispatcher instBEqSide.beq.certified.program)
    instBEqSide.beq.certified.callee.CertiLean.Tactic.DropsScalarTests.Side.ctorIdx.input.function
    (List.map scalarValue [Runtime.Scalar.uint8 value.ctorIdx.toUInt8])
    (scalarValue (.uint64 (Concrete.Runtime.taggedWord value.ctorIdx))) :=
  instBEqSide.beq.certified.callee.CertiLean.Tactic.DropsScalarTests.Side.ctorIdx.computes

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms instBEqSide.beq.certified.callee.CertiLean.Tactic.DropsScalarTests.Side.ctorIdx.computes

end CertiLean.Tactic.DropsScalarTests

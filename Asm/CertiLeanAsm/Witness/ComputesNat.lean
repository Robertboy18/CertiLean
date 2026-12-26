/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanAsm.Entry
import CertiLean.Tactic.Certify.Certify

/-!
# The assembly of a call of a function with a `Nat` result computes its tagged word

`computes_witness` (`CertiLeanAsm.Entry`) takes the row `nat` from the `Nat` type of the call and
checks that `f.certified.returnsValue` states the result scalar `.uint64 (taggedWord (f x₁ … xₖ))`,
the tagged word `2 * n + 1` that Lean returns as a `lean_object *`. At a function certified by
`certilean` below it adds every premise of `computes_nat`, each checked by the kernel, and
`computes`: at every external-call model, the only behaviour of the x86-64 assembly `tp` that
CompCert4Lean compiles from the entry `certilean_entry` calling the function on the arguments
is to terminate with the empty trace and `Translate.int32` of the low 32 bits of the tagged word
of the Lean definition at the arguments. The value comes from `f.certified.returnsValue`; no run of
the LCNF gives it. The word determines the result modulo `2 ^ 31`, not the result itself.
- `Computes.fortyTwo.computes`: `(taggedWord fortyTwo).toUInt32`, a constant (one example);
- `Computes.fiveOf.computes`: `(taggedWord (fiveOf 7)).toUInt32`, a `UInt32` argument (one
  example);
- `Computes.rankOf.computes`: `(taggedWord (rankOf false)).toUInt32`, a `Bool` argument (one
  example);
- `Computes.large.computes`: `(taggedWord large).toUInt32`, a constant above `2 ^ 31`, so the word
  is not `2 * large + 1` (one example; `large_word` evaluates it).

In each namespace `computes_witness` also adds `every`: at every argument, every assembly that
CompCert compiles from the translation of the entry program has the behaviour of `computes` at
that argument (`computesEvery`, from the kernel checks at the one argument; the compile equation
stays a premise).

For `large`, `wide_witness` also proves `full` and `fullEvery`
by compiling a second entry that returns the upper half of the same word.
-/

namespace CertiLean.NatRows

/-- The natural number `42`. -/
def fortyTwo : Nat := 42

/-- The natural number `5`, ignoring a word. -/
def fiveOf (_ : UInt32) : Nat := 5

/-- `10` when `b` holds, else `300`. -/
def rankOf (b : Bool) : Nat := if b then 10 else 300

/-- The natural number `3000000000`, above `2 ^ 31`. -/
def large : Nat := 3000000000

certilean fortyTwo
certilean fiveOf
certilean rankOf
certilean large

end CertiLean.NatRows

open CertiLean.EmitC

computes_witness CertiLean.Computes.fortyTwo
  (call := CertiLean.NatRows.fortyTwo)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0) (row := nat)

computes_witness CertiLean.Computes.fiveOf
  (call := CertiLean.NatRows.fiveOf 7)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0) (row := nat)

computes_witness CertiLean.Computes.rankOf
  (call := CertiLean.NatRows.rankOf false)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0) (row := nat)

wide_witness CertiLean.Computes.large
  (call := CertiLean.NatRows.large)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0) (row := nat)

/-- The exit word of `Computes.large.computes`: the low 32 bits of the tagged word `6000000001`,
`6000000001 - 2 ^ 32`, which is `2 * (large % 2 ^ 31) + 1`. -/
theorem CertiLean.Computes.large_word :
    (CertiLean.CompCert.V318.Concrete.Runtime.taggedWord CertiLean.NatRows.large).toUInt32 =
      1705032705 := by
  decide

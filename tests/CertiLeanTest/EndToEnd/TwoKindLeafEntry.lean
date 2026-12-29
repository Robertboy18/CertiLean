/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Covered.LeafRoute
import CertiLeanTest.Certify.NatArith
import CertiLean.Tactic.Axioms

/-!
# The claim of the leaf route at a selection of two Nat kinds, at one recorded input

Scope: `leaf_refines%` (`Closing.Input.leafEntryRefines_selected` at `checkLeafBodyAt true`) at
the recorded input of `spread` below, whose selection is `[.sub, .add]`, one example.

* `spread`: `s.stop - s.start + s.stop` on a `Span` (`Certify.NatArith`): its compiled body projects
  both fields, then calls `Nat.sub` and `Nat.add`.
* `spread.certified.leaf_sliced`: the program has the slices of `.sub` and of `.add`
  (`Slice.ofInput`, lookups by the kernel).
* `spread.certified.leaf_refines`: at `Closing.Input.headerLeafRuntime` at every table of digits and
  every entry heap, the
  module of that one input has a counted signature of `spread` with its declaration, its Clight
  function and cost 1 at which `CoveredEntryRefines` holds; its body passes `checkLeafBodyAt true`
  at 4 `let`s in front (one kernel evaluation).

The examples pin the statements.
-/

namespace CertiLeanTest.EndToEnd.TwoKindLeafEntry

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd CertiLean.EmitC
open CertiLeanTest.Certify.NatArith

/-- The difference of the fields of a span plus its end: two projections, `Nat.sub`, `Nat.add`. -/
def spread (s : Span) : Nat := s.stop - s.start + s.stop

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean spread

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms spread.certified.refines spread.certified.total

leaf_refines% spread

/-- `spread` has the claim of the covered route at the runtime of the leaf route, at cost 1. -/
example (digits : DigitTable) (entryHeap : CertiLean.Runtime.Heap) :
    ∃ signature : CountedSignature spread.certified.input.programCertificate
        (spread.certified.input.headerProgram spread.certified.inline_closure)
        (spread.certified.input.headerLeafRuntime spread.certified.inline_closure digits
          entryHeap),
      signature.callee.declaration = spread.certified.input.declaration ∧
        signature.callee.lowered.function = spread.certified.input.function ∧
        signature.cost = 1 ∧
        CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls [spread.certified.input.declaration]))
          [spread.certified.input.declaration] spread.certified.input.declaration.name
          signature :=
  spread.certified.leaf_refines digits entryHeap

/-- The selection of `spread` is `[.sub, .add]`, in the order of the calls. -/
example : ∀ kind ∈ [NatArithClight.Kind.sub, NatArithClight.Kind.add],
    Tactic.Header.NatArithRun.Slice spread.certified.input.program kind :=
  spread.certified.leaf_sliced

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms spread.certified.leaf_sliced spread.certified.leaf_refines

end CertiLeanTest.EndToEnd.TwoKindLeafEntry

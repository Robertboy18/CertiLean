/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Covered.LeafRoute
import CertiLeanTest.Certify.NatArith
import CertiLean.Tactic.Axioms

/-!
# The claim of the leaf route with projection `let`s and a Nat extern, at two recorded inputs

Scope: `leaf_refines%`, which gives every recorded input of the leaf route the claim of
`Closing.Input.leafEntryRefines_selected` at `checkLeafBodyAt true`, at the recorded inputs of
`total` and `width` (`Certify.NatArith`), one example each.

* `total.certified.leaf_refines`: at the runtime `Closing.Input.headerLeafRuntime` at every table of
  digits and every entry heap, the module of that one input has a counted signature of `total` with its declaration, its
  Clight function and cost 1 at which `CoveredEntryRefines` holds. Its body
  `let a := oproj[0] s; let b := oproj[1] s; let r := Nat.add a b; return r` passes
  `checkLeafBodyAt true` (the two projection `let`s, then the extern `let` of `Nat.add`) at 3 `let`s
  in front, at the selection `[.add]` with the slice `total.certified.leaf_sliced`.
* `width.certified.leaf_refines`: the same at `width` (`let r := Nat.sub a b` after the two
  projection `let`s) and the selection `[.sub]`.

The examples pin the statements.
-/

namespace CertiLeanTest.EndToEnd.ProjectionLeafEntry

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd CertiLean.EmitC
open CertiLeanTest.Certify.NatArith

leaf_refines% total

/-- `total` has the claim of the covered route at the runtime of the leaf route, at cost 1. -/
example (digits : DigitTable) (entryHeap : CertiLean.Runtime.Heap) :
    ∃ signature : CountedSignature total.certified.input.programCertificate
        (total.certified.input.headerProgram total.certified.inline_closure)
        (total.certified.input.headerLeafRuntime total.certified.inline_closure digits entryHeap),
      signature.callee.declaration = total.certified.input.declaration ∧
        signature.callee.lowered.function = total.certified.input.function ∧
        signature.cost = 1 ∧
        CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls [total.certified.input.declaration]))
          [total.certified.input.declaration] total.certified.input.declaration.name
          signature :=
  total.certified.leaf_refines digits entryHeap

/-- The selection of `total` is `[.add]`. -/
example : ∀ kind ∈ [NatArithClight.Kind.add],
    Tactic.Header.NatArithRun.Slice total.certified.input.program kind :=
  total.certified.leaf_sliced

leaf_refines% width

/-- `width` has the claim of the covered route at the runtime of the leaf route, at cost 1. -/
example (digits : DigitTable) (entryHeap : CertiLean.Runtime.Heap) :
    ∃ signature : CountedSignature width.certified.input.programCertificate
        (width.certified.input.headerProgram width.certified.inline_closure)
        (width.certified.input.headerLeafRuntime width.certified.inline_closure digits entryHeap),
      signature.callee.declaration = width.certified.input.declaration ∧
        signature.callee.lowered.function = width.certified.input.function ∧
        signature.cost = 1 ∧
        CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection
          (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls [width.certified.input.declaration]))
          [width.certified.input.declaration] width.certified.input.declaration.name
          signature :=
  width.certified.leaf_refines digits entryHeap

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms total.certified.leaf_sliced total.certified.leaf_refines width.certified.leaf_sliced
  width.certified.leaf_refines

end CertiLeanTest.EndToEnd.ProjectionLeafEntry

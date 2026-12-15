/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# `certilean` on a call followed by the release of its owned argument

`fieldOfOwned p := field p` is the function of `Heap.OwnedCall.Source`: it is exported, so its
parameter stays owned, and Lean 4.35 compiles its body to
`let _x := field p; dec[ref] p; return _x`, a call of the module member `field` followed by a
nonpersistent decrement. The body validator and the counted route take no such decrement, so
certify used to reject it (`G (residual)`, a hole at the call). The covered route
(`Tactic.Certify.CoveredRoute`) certifies it: `refines` is `CoveredEntryRefines`, from
`Closing.Input.coveredEntryRefines` at the inline-closure header, the call table of the members
`fieldOfOwned` and `field`, and one kernel evaluation of `checkCoveredBody` per member, with the
premise `ImageUnshared` of the owned arguments. The route states no total.

`pickOfOwned` is the same shape at an object result: its callee `pick` increments the list it
returns, so the module has cost 1. `select` branches on a `Bool` and calls `field` or `other`;
`outer` calls `middle`, which calls `inner`, both releasing their owned arguments.

The route is general: it takes every module whose bodies pass `CoveredRoute.candidate`; these
functions are examples. A body whose nodes the route does not take stays rejected, such as
`firstOwn` of `Certify.CountedProjection`, which builds a constructor in its callee.
-/

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EndToEnd

namespace CertiLeanTest.Heap.OwnedCall.Certify

/-- The first field of a pair, not inlined. -/
@[noinline]
def field (p : UInt32 × UInt32) : UInt32 := p.1

/-- Calls `field` on its owned argument and then releases it. -/
@[export certilean_test_certify_field_of_owned]
def fieldOfOwned (p : UInt32 × UInt32) : UInt32 := field p

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fieldOfOwned

/-- The impure body of `fieldOfOwned`: a call, then the nonpersistent release
`dec p 1 false false none` of the owned parameter. -/
example : ∃ (call : LetDecl .impure) (x : FVarId) (rest : Code .impure),
    fieldOfOwned.certified.code = .let call (.dec x 1 false false none rest) :=
  ⟨_, _, _, rfl⟩

/-- `refines` of `fieldOfOwned` is the covered claim `CoveredEntryRefines` at cost 0. -/
example : ∃ (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure))
      (signature : CountedSignature fieldOfOwned.certified.input.programCertificate
        (fieldOfOwned.certified.input.headerProgram fieldOfOwned.certified.inline_closure)
        (fieldOfOwned.certified.input.headerRuntime fieldOfOwned.certified.inline_closure)),
    signature.cost = 0 ∧
      CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection primitives P
        fieldOfOwned.certified.input.declaration.name signature :=
  let ⟨signature, _, _, cost, refines⟩ := fieldOfOwned.certified.refines
  ⟨_, _, signature, cost, refines⟩

/-- The first list of a pair, not inlined. -/
@[noinline]
def pick (p : List Nat × Nat) : List Nat := p.1

/-- Calls `pick` on its owned argument and then releases it. -/
@[export certilean_test_certify_pick_of_owned]
def pickOfOwned (p : List Nat × Nat) : List Nat := pick p

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean pickOfOwned

/-- `refines` of `pickOfOwned` is `CoveredEntryRefines` at cost 1, the increment in `pick`. -/
example : ∃ (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure))
      (signature : CountedSignature pickOfOwned.certified.input.programCertificate
        (pickOfOwned.certified.input.headerProgram pickOfOwned.certified.inline_closure)
        (pickOfOwned.certified.input.headerRuntime pickOfOwned.certified.inline_closure)),
    signature.cost = 1 ∧
      CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection primitives P
        pickOfOwned.certified.input.declaration.name signature :=
  let ⟨signature, _, _, cost, refines⟩ := pickOfOwned.certified.refines
  ⟨_, _, signature, cost, refines⟩

/-- The second field of a pair, not inlined. -/
@[noinline]
def other (p : UInt32 × UInt32) : UInt32 := p.2

/-- A `cases` on a `Bool`, a call of a different member in each branch, each followed by the
release of the owned pair. -/
@[export certilean_test_certify_select]
def select (b : Bool) (p : UInt32 × UInt32) : UInt32 := if b then field p else other p

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean select

/-- `refines` of `select` is `CoveredEntryRefines` at cost 0, over the module of `select`,
`field` and `other`. -/
example : ∃ (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure))
      (signature : CountedSignature select.certified.input.programCertificate
        (select.certified.input.headerProgram select.certified.inline_closure)
        (select.certified.input.headerRuntime select.certified.inline_closure)),
    signature.cost = 0 ∧
      CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection primitives P
        select.certified.input.declaration.name signature :=
  let ⟨signature, _, _, cost, refines⟩ := select.certified.refines
  ⟨_, _, signature, cost, refines⟩

/-- The first list of a pair, not inlined: the callee of `middle`. -/
@[noinline]
def inner (p : List Nat × Nat) : List Nat := p.1

/-- Calls `inner` on its owned argument and releases it; exported, so its parameter is owned. -/
@[noinline, export certilean_test_certify_middle]
def middle (p : List Nat × Nat) : List Nat := inner p

/-- Calls `middle` on its owned argument and releases it: a module of three members, two of them
with a nonpersistent decrement. -/
@[export certilean_test_certify_outer]
def outer (p : List Nat × Nat) : List Nat := middle p

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean outer

/-- `refines` of `outer` is `CoveredEntryRefines` at cost 1, the cost of `middle`, which is that
of `inner`. -/
example : ∃ (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure))
      (signature : CountedSignature outer.certified.input.programCertificate
        (outer.certified.input.headerProgram outer.certified.inline_closure)
        (outer.certified.input.headerRuntime outer.certified.inline_closure)),
    signature.cost = 1 ∧
      CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection primitives P
        outer.certified.input.declaration.name signature :=
  let ⟨signature, _, _, cost, refines⟩ := outer.certified.refines
  ⟨_, _, signature, cost, refines⟩

/-- The first flag of a pair, not inlined: the field is a boxed `Bool`, so the body is
`let x := oproj[0] p; let y : UInt8 := unbox x; return y`. -/
@[noinline]
def flag (p : Bool × Bool) : Bool := p.1

/-- Calls `flag` on its owned argument and then releases it. The covered check of the member
`flag` takes its `UInt8` unbox (`CoveredRunReady.unboxNarrow`). -/
@[export certilean_test_certify_flag_of_owned]
def flagOfOwned (p : Bool × Bool) : Bool := flag p

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean flagOfOwned

/-- `refines` of `flagOfOwned` is the covered claim `CoveredEntryRefines` at cost 0. -/
example : ∃ (primitives : CertiLean.Runtime.Primitives) (P : List (Decl .impure))
      (signature : CountedSignature flagOfOwned.certified.input.programCertificate
        (flagOfOwned.certified.input.headerProgram flagOfOwned.certified.inline_closure)
        (flagOfOwned.certified.input.headerRuntime flagOfOwned.certified.inline_closure)),
    signature.cost = 0 ∧
      CoveredEntryRefines Program.GeneratedMainInlineHeader.identifiers.projection primitives P
        flagOfOwned.certified.input.declaration.name signature :=
  let ⟨signature, _, _, cost, refines⟩ := flagOfOwned.certified.refines
  ⟨_, _, signature, cost, refines⟩

end CertiLeanTest.Heap.OwnedCall.Certify

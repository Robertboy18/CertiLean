/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLeanCertify.Claim

/-!
# Comparisons of names and hashes of strings on the counted route

A module of the counted route may call `Lean.Name.beq` and `String.hash` (`Source.Model.NameOp`) beside
its reference-count steps:

* `valueOf` looks a name up in a list and compares it with the name of each entry;
* `hashAll` mixes the hashes of the strings of a list, a call of this table and one of the number
  table in one body.

The comparison reads the hash words of the names, which are scalar fields, so its claims have the
switch `scalars`; the hash of a string needs `arrays` alone. Both functions borrow their arguments and
their bodies decrement nothing, so the claims do not have the switch `drops`. Both programs define a
function that reads strings (`RouteStrings`), so their claims ask for the strings of the heap in
memory, although neither defines a string operation of the `Array` table (`StringsDefined`).
-/

namespace CertiLeanTest.Certify.CountedNames

open Lean
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.CompCert.V318.Concrete.Runtime (RouteStrings functionAt mem_of_functionAt)
open CertiLean.Tactic.Certify.ArrayCall (StringsDefined definesOps definesOps_iff)

/-- The number stored under the name `n`. -/
def valueOf (n : Name) : List (Name × Nat) → Option Nat
  | [] => none
  | entry :: rest => if entry.1 == n then some entry.2 else valueOf n rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean valueOf

example := (valueOf.certified.refines : ∀ gives, HeaderRouteModuleCallRefines
  { drops := false, closures := false, tags := true, scalars := true, arrays := true }
    _ _ _ _ _ (.tables gives))

/-- The hashes of the strings of a list mixed into `h`. -/
def hashAll (h : UInt64) : List String → UInt64
  | [] => h
  | s :: rest => hashAll (mixHash h s.hash) rest

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean hashAll

example := (hashAll.certified.refines : ∀ gives, HeaderRouteModuleCallRefines
  { drops := false, closures := false, tags := true, scalars := false, arrays := true }
    _ _ _ _ _ (.tables gives))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Name.instDecidableEq

/-- The claims of `hashAll` ask for the strings: its program defines `lean_string_hash`. -/
example : RouteStrings hashAll.certified.program :=
  have found : (functionAt hashAll.certified.program.input.definitions
      (LP64ClightContext.sourceIdentifier "lean_string_hash")).isSome = true := by decide +kernel
  .inr ⟨.fixed .names, CertiLean.Source.Model.NameOp.hash, rfl, _, _, rfl, mem_of_functionAt (Option.some_get found).symm⟩

/-- No string operation of the `Array` table gives them. -/
example : ¬ StringsDefined hashAll.certified.program := by
  rw [StringsDefined, definesOps_iff]
  decide +kernel

/-! ## Reports -/

/-- The report states the condition of the comparison: the hash words of the two names come from one
function `hashOf`. -/
def domains (claim name : Name) : MetaM (Array String) :=
  CertiLeanCertify.claimDomains claim #[name]

/--
info: #["Lean.Name.beq: arguments = [v, v'] ∧ CertiLean.Source.Model.NameAt hashOf state name v ∧ CertiLean.Source.Model.NameAt hashOf state name' v' (NameOp.Step)"]
-/
#guard_msgs in
#eval domains ``valueOf.certified.refines ``Lean.Name.beq

end CertiLeanTest.Certify.CountedNames

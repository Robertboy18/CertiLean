/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Tests for the calls of header-table functions on the line route of `certilean`

On the line route the call table of the body validator holds the functions of `lean.h` with a
header row of the source model (`Source.rowOf?`) that the body calls and whose
bodies the lowered C file takes from `UIntHeaderClight.definitions` (`lineHeaders`).
`certilean` adds `links`, these functions with their Clight functions, and states
`body_ready` over the declaration's function linked with them
(`Closing.Input.linkedFunctions`); `refines` is
`Closing.Input.LineCalleeReady.callRefines_linked`, whose header calls refine by
`Header.callsRefine_rows`.

`eqSome` and `eq64Some` box the result of a call of `lean_uint32_dec_eq`, resp.
`lean_uint64_dec_eq`, into an `Option Bool`; both are certified. `addSome` calls `Nat.add`, a
modeled extern without a row of the header table: the line route has no call target for it, and the
contract route certifies it with the lowered `lean_nat_add` as its call target
(`EndToEnd.NatArithCallRefines`).

On the module route (`Module.certify`) the header functions are call targets after the members:
`zeroWide`, whose body calls `zeroWide._redArg`, whose body calls `lean_uint64_dec_eq`, is
certified with `zeroWide._redArg` as one module, over `Closing.moduleLinkedFunctions`;
`refines` is `Closing.moduleCallRefines_linked`.
-/

namespace CertiLean.Tactic.LineHeaderTests

/-- Whether two `UInt32` are equal, as an `Option`: a call of `lean_uint32_dec_eq` and a box. -/
def eqSome (x y : UInt32) : Option Bool := some (x == y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean eqSome

/-- The line route links the function of `lean_uint32_dec_eq` to `UInt32.decEq`. -/
example : eqSome.certified.links.map Prod.fst = [``UInt32.decEq] := rfl

/-- `eqSome.certified.refines` is `LineCalleeReady.callRefines_linked` over the links. -/
example :
    CertiLean.EndToEnd.CallRefines eqSome.certified.program eqSome.certified.function
      eqSome.certified.declaration eqSome.certified.code :=
  CertiLean.EndToEnd.Closing.Input.LineCalleeReady.callRefines_linked eqSome.certified.ready
    eqSome.certified.links
    (fun link member => by
      simp only [eqSome.certified.links, List.mem_singleton] at member
      subst member
      apply Or.inl
      exact CertiLean.CompCert.V318.Concrete.Runtime.Header.HeaderLink.of_headerFunctions
        CertiLean.EmitC.LP64ClightContext.sourceIdentifier_injective rfl)
    eqSome.certified.body_ready

/-- Whether two `UInt64` are equal, as an `Option`: a call of `lean_uint64_dec_eq` and a box. -/
def eq64Some (x y : UInt64) : Option Bool := some (x == y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean eq64Some

/-- The line route links the function of `lean_uint64_dec_eq` to `UInt64.decEq`. -/
example : eq64Some.certified.links.map Prod.fst = [``UInt64.decEq] := rfl

/-- The sum of two natural numbers, as an `Option`: a call of `Nat.add`, which has no row of the
header table, and the allocation of `some`. -/
def addSome (x y : Nat) : Option Nat := some (x + y)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addSome

/-- The claim of `addSome` is the contract claim with the Nat arithmetic contracts. -/
example : CertiLean.EndToEnd.NatArithCallRefines addSome.certified.program
    addSome.certified.function addSome.certified.declaration addSome.certified.code :=
  addSome.certified.refines

/-- `65536` when a `UInt64` is zero and `1` otherwise, with an unused `Option` parameter: the
compiler moves the body into `zeroWide._redArg`, a call of `lean_uint64_dec_eq`, and the body of
`zeroWide` calls it. -/
def zeroWide (x : UInt64) (_y : Option UInt32) : Nat := if x == 0 then 65536 else 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean zeroWide

/-- The module route links the function of `lean_uint64_dec_eq` to `UInt64.decEq`. -/
example : zeroWide.certified.links.map Prod.fst = [``UInt64.decEq] := rfl

/-- The module route states `ModuleCallRefines` over the declarations of `zeroWide` and
`zeroWide._redArg`. -/
example :
    CertiLean.EndToEnd.ModuleCallRefines zeroWide.certified.program
      ([zeroWide.certified.input,
          zeroWide.certified.callee.CertiLean.Tactic.LineHeaderTests.zeroWide._redArg.input].map
        CertiLean.EndToEnd.Closing.Input.declaration)
      zeroWide.certified.function zeroWide.certified.declaration zeroWide.certified.code :=
  zeroWide.certified.refines

end CertiLean.Tactic.LineHeaderTests

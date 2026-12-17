/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# Once reads of a module at the inline-closure header

`zlo` compares its argument with a closed monomial through the derived `BEq` instance: the body
reads the closed term of `⟨-1, 0⟩` through its once cell and calls `instBEqMono.beq`, which
projects the fields of both monomials and compares them with the contract calls `Int.decEq` and
`Nat.decEq`. A body of the module projects, so the contract module route takes it at the
inline-closure header; it has no arithmetic of `lean.h` and no count steps, and the route searches
the bodies with the once targets of the reads over `Closing.Input.contractModuleCellFunctions`.
The claim is `EndToEnd.HeaderContractOnceModuleCallRefines`, an instance of
`EndToEnd.ContractOnceModuleCallRefinesOver` at the data runtime of the header, from
`Closing.Input.CalleeEntryReady.contractOnceModuleCallRefinesTied_linked`: for every value of the
cell, from the caller worlds where it is warm (`OnceStatics.Warm`). The theorem holds for every
module of this shape; `zlo` and `zloFst` are examples.
-/

namespace CertiLeanTest.Certify.HeaderOnceModule

/-- A monomial: a coefficient times a variable. -/
structure Mono where
  k : Int
  v : Nat
  deriving BEq

/-- Whether `m` is `-1 * x_0`: a read of a closed monomial and a call of the derived `BEq`. -/
def zlo (m : Mono) : Bool :=
  m == ⟨-1, 0⟩

/-- Whether the first monomial of `p` is `-1 * x_0`: a projection before the read. -/
def zloFst (p : Mono × Nat) : Bool :=
  p.1 == ⟨-1, 0⟩

end CertiLeanTest.Certify.HeaderOnceModule

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CertiLeanTest.Certify.HeaderOnceModule.zlo

-- The claim of `zlo` over the module of `zlo` and `instBEqMono.beq`, at the inline-closure header.
example := (CertiLeanTest.Certify.HeaderOnceModule.zlo.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderContractOnceModuleCallRefines
    CertiLeanTest.Certify.HeaderOnceModule.zlo.certified.program ⟨_, value⟩ _
    CertiLeanTest.Certify.HeaderOnceModule.zlo.certified.function _ _)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean CertiLeanTest.Certify.HeaderOnceModule.zloFst

example := (CertiLeanTest.Certify.HeaderOnceModule.zloFst.certified.refines : ∀ value _typed,
  CertiLean.EndToEnd.HeaderContractOnceModuleCallRefines
    CertiLeanTest.Certify.HeaderOnceModule.zloFst.certified.program ⟨_, value⟩ _
    CertiLeanTest.Certify.HeaderOnceModule.zloFst.certified.function _ _)

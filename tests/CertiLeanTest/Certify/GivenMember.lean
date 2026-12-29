/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# A certified member given back to the knot

`Closing.moduleCallRefinesAt_of_members` and `Closing.moduleCountedRefinesWith_of_members` take
every member of a module either certified by its body check or given with its refinement (the
second cases of `Closing.MemberRefines` and `Closing.MemberCountedRefines`). The tests close each
knot on a module that `certilean` certifies: `callByte` with its callee `someByte` (the module
route) and `callPair` with its callee `pairSelf`, whose body increments its parameter twice (the
counted route). The first closing takes every member certified by the body check of `certilean`
and gives the refinement of the callee; the second takes the callee given by that refinement and
the caller certified by its body check, and gives the refinement of the caller, which proves the
statement of its `refines` (on the counted route, dropping the counts at the return).
-/

namespace CertiLeanTest.Certify.GivenMember

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- `some` on a byte, not inlined. -/
@[noinline]
def someByte (x : UInt8) : Option UInt8 := some x

/-- A call of `someByte`: the module route certifies it with `someByte` as one module. -/
def callByte (x : UInt8) : Option UInt8 := someByte x

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean callByte

/-- The input of the callee `someByte` in the module of `callByte`. -/
noncomputable abbrev someByteInput : Closing.Input :=
  callByte.certified.callee.CertiLeanTest.Certify.GivenMember.someByte.input

/-- The members of the module of `callByte`. -/
noncomputable abbrev byteMembers : List Closing.Input := [callByte.certified.input, someByteInput]

/-- A member of the module of `callByte` is a `ReadyCallee` at the function map `functions`. -/
abbrev ByteReady (functions : Name → Option Clight.Function) (member : Closing.Input) : Prop :=
  Nonempty (ReadyCallee callByte.certified.input.programCertificate
    callByte.certified.input.program (dispatcher callByte.certified.input.program) dispatcherIds
    (byteMembers.map Closing.Input.declaration)
    (Source.Model.prims.withPartialApply
      (GlobalInfo.ofDecls (byteMembers.map Closing.Input.declaration)))
    functions member.declaration)

/-- `callByte` certified by its body check. -/
theorem callByteReady : ByteReady (Closing.moduleFunctions byteMembers) callByte.certified.input :=
  ⟨Closing.Input.LineCalleeReady.readyCallee callByte.certified.ready rfl
    callByte.certified.body_ready⟩

/-- `someByte` certified by its body check. -/
theorem someByteReady : ByteReady (Closing.moduleFunctions byteMembers) someByteInput :=
  ⟨Closing.Input.LineCalleeReady.readyCallee
    callByte.certified.callee.CertiLeanTest.Certify.GivenMember.someByte.ready rfl
    callByte.certified.callee.CertiLeanTest.Certify.GivenMember.someByte.body_ready⟩

/-- The first closing: both members certified by their body checks (the first case of
`Closing.MemberRefines`) give the refinement of `someByte` under the closed calls of the
module. -/
theorem someByteRefines :
    ModuleCallRefines callByte.certified.input.program
      (byteMembers.map Closing.Input.declaration) someByteInput.function
      someByteInput.declaration someByteInput.code :=
  Closing.moduleCallRefinesAt_of_members []
    (Header.externLinks_of_headerLinks Header.headerLinks_nil) _ _
    (by
      rw [Closing.moduleLinkedFunctions_nil]
      intro member mem
      simp only [byteMembers, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact Or.inl callByteReady
      · exact Or.inl someByteReady)
    (by decide +kernel) (List.mem_cons_of_mem _ (List.mem_singleton_self _)) rfl rfl

/-- The second closing: `someByte` given by its refinement `someByteRefines` (the second case of
`Closing.MemberRefines`) and `callByte` certified by its body check give the refinement of
`callByte`. -/
theorem callByteRefines :
    ModuleCallRefines callByte.certified.input.program
      (byteMembers.map Closing.Input.declaration) callByte.certified.input.function
      callByte.certified.input.declaration callByte.certified.input.code :=
  Closing.moduleCallRefinesAt_of_members []
    (Header.externLinks_of_headerLinks Header.headerLinks_nil) _ _
    (by
      intro member mem
      simp only [byteMembers, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · rw [Closing.moduleLinkedFunctions_nil]
        exact Or.inl callByteReady
      · exact Or.inr ⟨someByteRefines, rfl, rfl, by decide +kernel⟩)
    (by decide +kernel) List.mem_cons_self rfl rfl

/-- The second closing proves the statement of `callByte.certified.refines`. -/
example :
    ModuleCallRefines callByte.certified.program
      ([callByte.certified.input,
          callByte.certified.callee.CertiLeanTest.Certify.GivenMember.someByte.input].map
        Closing.Input.declaration)
      callByte.certified.function callByte.certified.declaration callByte.certified.code :=
  callByteRefines

/-- The pair `(n, n)` of a borrowed natural number, not inlined: the body increments `n`
twice. -/
@[noinline]
def pairSelf (n : @& Nat) : Nat × Nat := (n, n)

/-- `pairSelf n`: the counted route certifies it with `pairSelf` as one module. -/
def callPair (n : @& Nat) : Nat × Nat := pairSelf n

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean callPair
#assert_axioms callPair.certified.refines callPair.certified.total

/-- The input of the callee `pairSelf` in the module of `callPair`. -/
noncomputable abbrev pairSelfInput : Closing.Input :=
  callPair.certified.callee.CertiLeanTest.Certify.GivenMember.pairSelf.input

/-- The members of the module of `callPair`. -/
noncomputable abbrev pairMembers : List Closing.Input := [callPair.certified.input, pairSelfInput]

/-- A member of the module of `callPair` with the counts, at the function map `functions`. -/
abbrev PairCounted (functions : Name → Option Clight.Function) (member : Closing.Input) : Prop :=
  Closing.MemberCountedRefines callPair.certified.input pairMembers
    callPair.certified.input.program (dispatcher callPair.certified.input.program)
    dispatcherIds (GlobalInfo.ofDecls (pairMembers.map Closing.Input.declaration)) functions true
    member

/-- The setters of the bodies of the module of `callPair` are guarded. -/
theorem pairGuarded :
    CertiLean.Runtime.declsGuarded true (pairMembers.map Closing.Input.declaration) = true := by
  decide +kernel

/-- `callPair` certified by its body check with the counts. -/
theorem callPairCounted :
    PairCounted (Closing.moduleFunctions pairMembers) callPair.certified.input := by
  obtain ⟨callee, declaration_eq, baseContext_eq, lookup, bodyReady⟩ :=
    Closing.Input.CalleeEntryReady.exists_countedCallee
      callPair.certified.ready.toCalleeEntryReady callPair.certified.ready.calleeBody rfl
      callPair.certified.body_ready
  exact Or.inl ⟨callee, declaration_eq, baseContext_eq, lookup, bodyReady, fun _ =>
    CertiLean.Runtime.setsGuarded_of_declsGuarded pairGuarded _
      (declaration_eq ▸ List.mem_map_of_mem List.mem_cons_self) _ callee.value⟩

/-- `pairSelf` certified by its body check with the counts. -/
theorem pairSelfCounted : PairCounted (Closing.moduleFunctions pairMembers) pairSelfInput := by
  obtain ⟨callee, declaration_eq, baseContext_eq, lookup, bodyReady⟩ :=
    Closing.Input.CalleeEntryReady.exists_countedCallee
      callPair.certified.callee.CertiLeanTest.Certify.GivenMember.pairSelf.ready.toCalleeEntryReady
      callPair.certified.callee.CertiLeanTest.Certify.GivenMember.pairSelf.ready.calleeBody rfl
      callPair.certified.callee.CertiLeanTest.Certify.GivenMember.pairSelf.body_ready
  exact Or.inl ⟨callee, declaration_eq, baseContext_eq, lookup, bodyReady, fun _ =>
    CertiLean.Runtime.setsGuarded_of_declsGuarded pairGuarded _
      (declaration_eq ▸ List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)) _
      callee.value⟩

/-- The first counted closing: both members certified by their body checks (the first case of
`Closing.MemberCountedRefines`) give the refinement of `pairSelf` from headroom 0 to headroom 0
under the closed calls of the module. -/
theorem pairSelfRefines :
    CountedBodyRefines callPair.certified.input.program
      (dispatcher callPair.certified.input.program) dispatcherIds
      (Source.Model.prims.closeCalls (pairMembers.map Closing.Input.declaration))
      pairSelfInput.function pairSelfInput.declaration pairSelfInput.code 0 :=
  Closing.moduleCountedRefinesWith_of_members rfl []
    (Header.externLinks_of_headerLinks Header.headerLinks_nil)
    (by
      rw [Closing.moduleLinkedFunctions_nil]
      intro member mem
      simp only [pairMembers, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact callPairCounted
      · exact pairSelfCounted)
    (by decide +kernel) (by decide +kernel) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    rfl rfl

/-- The second counted closing: `pairSelf` given by its refinement `pairSelfRefines` (the second
case of `Closing.MemberCountedRefines`) and `callPair` certified by its body check give the
refinement of `callPair`, from headroom 0 to headroom 0. -/
theorem callPairRefines :
    CountedBodyRefines callPair.certified.input.program
      (dispatcher callPair.certified.input.program) dispatcherIds
      (Source.Model.prims.closeCalls (pairMembers.map Closing.Input.declaration))
      callPair.certified.input.function callPair.certified.input.declaration
      callPair.certified.input.code 0 :=
  Closing.moduleCountedRefinesWith_of_members rfl []
    (Header.externLinks_of_headerLinks Header.headerLinks_nil)
    (by
      intro member mem
      simp only [pairMembers, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · rw [Closing.moduleLinkedFunctions_nil]
        exact callPairCounted
      · exact Or.inr ⟨pairSelfRefines, rfl, rfl, by decide +kernel⟩)
    (by decide +kernel) (by decide +kernel) List.mem_cons_self rfl rfl

/-- The second counted closing proves the statement of `callPair.certified.refines`, dropping
the counts at the return. -/
example :
    ModuleEntryCountedRefines callPair.certified.program
      ([callPair.certified.input,
          callPair.certified.callee.CertiLeanTest.Certify.GivenMember.pairSelf.input].map
        Closing.Input.declaration)
      callPair.certified.function callPair.certified.declaration callPair.certified.code 0 :=
  fun _ _ _ _ _ typed bound execution =>
    (callPairRefines _ _ _ _ _ typed bound execution).readyCallRun

/--
info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#assert_axioms callByteReady someByteReady someByteRefines callByteRefines pairGuarded
  callPairCounted pairSelfCounted pairSelfRefines callPairRefines

end CertiLeanTest.Certify.GivenMember

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Route.NatReached

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-! # Nat arithmetic with conversions and self jumps -/

@[expose] public section

namespace CertiLean.EndToEnd
open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

namespace Closing.Input
/-- A conversion can retain its input or allocate a new big integer.
Use the same arithmetic invariant in either case. -/
theorem CalleeEntryReady.convertedNumbers {input : Input}
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {base : Concrete.Runtime.Interface} (projectionIds : ProjectionHeaderClight.Identifiers)
    (isScalar : IsScalarRuntimeLayer.Includes base)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames) :
    NumberCalls input members projectionIds (fun _ => base)
      (input.contractModuleFunctionsNat members links selection intSelected intIds natSelected) := by
  intro entry heap
  have old := ready.natNumbers links linked sliced projectionIds isScalar
    (intIds := intIds) natSliced notExtern entry heap
  have laws := ReleasedNumbers.tables (entry := entry) (MpzGhost.withMalloc_framed entry heap).headed
  exact callsRefineAt_contractModuleFunctions_or
    (extra := NatArithRun.selectedFunctions natSelected) old fun on =>
      laws.intOfNatCallsRefineAt (intSliced on) ((isScalar.lift _).lift _)
        (ContractLayer.includesOf_extend _ _)
        (canonical_ne_of_members notExtern (f := ``Int.ofNat) (by decide +kernel))

/-- A self jump needs no additional member. Recheck its body in the map
of the singleton module and use the same release proof. -/
theorem CalleeEntryReady.soloNumbers {input : Input}
    (ready : input.CalleeEntryReady) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {function : Clight.Function}
    (callees : ∀ entry heap,
      let ghost := (MpzGhost.withMalloc entry heap).headed
      let runtime := ContractLayer.extend (NatArithRun.extend (dispatcher input.program) ghost) ghost
      ∃ callee : GeneratedCallee input.program runtime,
        callee.declaration = input.declaration ∧
        callee.baseContext = input.resolved.context input.runtime ∧
        callee.lowered.function = function ∧
        CalleeBodyReadyWith input.programCertificate input.program runtime dispatcherIds
          [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          (input.contractModuleFunctionsNat [input] links selection intSelected intIds natSelected)
          callee true [] [] true true callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith true excluded checked input.code = true)
    (same : function = input.function) :
    CountedReachedRuns input.program (fun entry heap =>
      let ghost := (MpzGhost.withMalloc entry heap).headed
      ContractLayer.extend (NatArithRun.extend (dispatcher input.program) ghost) ghost)
      dispatcherIds (Source.Model.prims.closeCalls [input.declaration])
      (nonvoidEntries input.declaration.params.toList) function input.declaration input.code := by
  subst function
  have outside : ∀ m ∈ [input], m.declaration.name ∉ Source.primNames := by
    simpa using ready.notExtern
  have calls := ready.convertedNumbers links linked sliced dispatcherIds (numericScalar input)
    intSliced natSliced outside
  have mapped : input.contractModuleFunctionsNat [input] links selection intSelected intIds
      natSelected input.declaration.name = some input.function := by
    simp [contractModuleFunctionsNat, contractModuleFunctions, moduleFunctions]
  refine numberReached calls false true ?_ outside (by simp) ?_
    (checked := checked) (excluded := excluded) ?_ nofun (by simp) ready.value mapped
  · intro entry heap
    dsimp only
    intro d mem
    obtain rfl : input.declaration = d := by simpa [eq_comm] using mem
    obtain ⟨callee, decl, base, fn, valid⟩ := callees entry heap
    exact ⟨callee, decl, base, fn.symm ▸ mapped, valid⟩
  · simpa using ready.parametersNodup
  · intro d mem c h
    obtain rfl : input.declaration = d := by simpa [eq_comm] using mem
    rw [ready.value] at h
    cases h
    exact line

end Closing.Input
end CertiLean.EndToEnd

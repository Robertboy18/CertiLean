/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.DropsOnceModule

/-! # Warm module entries for closed calls

`countedWarmEntries` shows that if each member of the module `P` with code and a function has a
`CountedDropsWarmModuleCallRefinesOn` claim, and the primitive calls satisfy the warm counted
entry claim (`EntriesRun` of `ClightCallRunAtWarm` under `pre`), then the closed calls
`p.closeCalls P` satisfy the same entry claim.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- An outer caller can reuse the closed certificates of a smaller module.
Primitive calls use their entry theorem directly. For an internal call, the
closed source execution supplies the member body and its parameter binding,
so we need no simulation of the outer caller in the member table. -/
theorem countedWarmEntries
    {P : List (Decl .impure)} {p : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (members : ∀ d ∈ P, ∀ body, d.value = .code body →
      ∀ function, functions d.name = some function →
        CountedDropsWarmModuleCallRefinesOn pre p base ghostOf program projectionIds warm
          P function d body)
    {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    (prims : CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        pre name arguments state →
        EntriesRun
          (ClightCallRunAtWarm (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
            warm program (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed) projectionIds)
          P name function resultTyped arguments state finalState result)
      P functions p.call) :
    CallsRefineWith
      (fun name function resultTyped arguments state finalState result =>
        pre name arguments state →
        EntriesRun
          (ClightCallRunAtWarm (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
            warm program (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed) projectionIds)
          P name function resultTyped arguments state finalState result)
      P functions (p.closeCalls P).call := by
  rintro name args s t v ⟨typed, call⟩ function mapped
  let q := p.withPartialApply (GlobalInfo.ofDecls P)
  change Source.closedCall (rt := CertiLean.Runtime.model q) P q.call Source.Model.enter
    Source.Model.leave name args s t v at call
  rcases Source.closedCall_cases call with
    primitive | ⟨d, mem, rfl, body, eq, before, after, binding, run, rfl⟩
  · exact prims _ _ _ _ _ ⟨typed, primitive⟩ _ mapped
  refine ⟨fun _ => rfl, fun held => Or.inl ⟨d, mem, rfl, ?_⟩⟩
  exact (members d mem body eq function mapped entry entryHeap args s before v after
    (typed d mem rfl) held ((Source.bindParams_withCall (rt := CertiLean.Runtime.model q)
      (p.closeCalls P).call _ _ _).trans binding) run).mono fun resultTyped _ => ⟨d, mem, rfl, resultTyped⟩

end CertiLean.EndToEnd

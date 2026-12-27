/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Claim.AllTables

/-! # Lifting closed calls between checked modules with the same partial applications -/

@[expose] public section

namespace CertiLean.EndToEnd.Submodule

open Lean Lean.Compiler.LCNF

variable {P Q : List (Decl .impure)}
attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesBEq

/-- Recover declarations by name, so a definitional equality checks their entire bodies. -/
def lookup (P Q : List (Decl .impure)) : List (Decl .impure) :=
  P.filterMap fun d => Q.find? (·.name == d.name)

/-- Every recovered declaration belongs to the second module. -/
theorem subset (found : lookup P Q = P) : P ⊆ Q := by
  intro d mem
  rw [← found] at mem
  obtain ⟨_, _, eq⟩ := List.mem_filterMap.mp mem
  exact List.mem_of_find?_eq_some eq

/-- The larger module answers partial applications at the same arities. -/
def arities (P Q : List (Decl .impure)) : Bool :=
  P.all fun d => (GlobalInfo.ofDecls Q).functionArity d.name == some d.params.size

/-- A partial application of the smaller module still allocates exactly the same closure. -/
theorem pap (ok : arities P Q = true) (f vs s t v)
    (h : Runtime.closurePartialApply (GlobalInfo.ofDecls P) f vs s t v) :
    Runtime.closurePartialApply (GlobalInfo.ofDecls Q) f vs s t v := by
  obtain ⟨n, found, rest⟩ := h
  refine ⟨n, ?_, rest⟩
  unfold GlobalInfo.ofDecls at found
  obtain ⟨d, mem, rfl⟩ := Option.map_eq_some_iff.mp found
  have name : d.name = f := by
    have eq := List.find?_some mem
    rw [EmitC.Utf8.Name.bytesBEq_eq] at eq
    exact eq_of_beq eq
  subst f
  exact eq_of_beq (List.all_eq_true.mp ok d (List.mem_of_find?_eq_some mem))

/-- The two source models differ only at calls of the exported Nat table. -/
def source (nat : Bool) : Runtime.Primitives :=
  { Source.Model.prims with call :=
    if nat then Source.Model.prims.withNatCalls.call else Source.Model.prims.call }

/-- Include the Nat table only when the counted model has the standard externs. -/
theorem sourceCall {nat : Bool} {tables : Source.Model.Externs}
    (allows : (nat && !tables.on) = false) (f vs s t v)
    (h : (source nat).call f vs s t v) :
    (Source.Model.routePrims tables false).call f vs s t v := by
  cases nat with
  | false => exact Runtime.Primitives.withTablesIf_of_call (p := Source.Model.prims) tables h
  | true =>
    cases tables with
    | none => exact absurd allows (by decide)
    | tables =>
      change Source.Model.prims.withNatCalls.call f vs s t v at h
      rcases h with base | step
      · exact Runtime.Primitives.withTables_of_call (p := Source.Model.prims) base
      · exact .inl (.inl (.inr step))

/-- Lift calls including recursive calls. The induction is the elimination rule of
the least closed call relation, so this transports existing runs only. -/
theorem callFrom (sub : P ⊆ Q) (ok : arities P Q = true)
    {nat : Bool} {tables : Source.Model.Externs} (allows : (nat && !tables.on) = false) (f vs s t v)
    (h : ((source nat).closeCalls P).call f vs s t v) :
    ((Source.Model.routePrims tables false).closeCalls Q).call f vs s t v := by
  intro R prim body
  apply h R
  · exact fun _ _ _ _ _ step => prim _ _ _ _ _
      (sourceCall allows _ _ _ _ _ step)
  · intro d mem code value args state entry result last bind run
    refine body d (sub mem) code value args state entry result last ?_ ?_
    · refine (Source.bindParams_withCall (rt := Runtime.model
        ((source nat).withPartialApply (GlobalInfo.ofDecls Q)))
        (Source.Model.routePrims tables false).call _ _ _).trans ?_
      exact (bindParams_withPartialApply (rt := Runtime.model
        ((source nat).withPartialApply (GlobalInfo.ofDecls P)))
        (partialApply := Runtime.closurePartialApply (GlobalInfo.ofDecls Q)) _ _ _).trans bind
    · exact exec_withPartialApply (rt := Source.withCall (Runtime.model
        ((source nat).withPartialApply (GlobalInfo.ofDecls P))) R)
        (partialApply := Runtime.closurePartialApply (GlobalInfo.ofDecls Q)) (pap ok) run

/-- The original primitives need no additional table. -/
theorem call (sub : P ⊆ Q) (ok : arities P Q = true) (tables : Source.Model.Externs) (f vs s t v)
    (h : (Source.Model.prims.closeCalls P).call f vs s t v) :
    ((Source.Model.routePrims tables false).closeCalls Q).call f vs s t v :=
  callFrom sub ok (nat := false) (tables := tables) rfl f vs s t v h

end CertiLean.EndToEnd.Submodule

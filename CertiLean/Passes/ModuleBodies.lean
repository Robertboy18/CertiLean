/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.Closed
public import CertiLean.Runtime.PartialApply

/-!
# Lifting body rewrites to mutually recursive modules

Each body proof may assume an arbitrary interpretation of calls. The same
interpretation is used on both sides, so it suffices to transport the body
rule that defines the least closed call relation.
-/

@[expose] public section

namespace CertiLean.Source
open Lean Lean.Compiler.LCNF

/-- Rewrite code alone, preserving signatures, attributes and external declarations. -/
def mapBody (rewrite : Code .impure → Code .impure) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code body => .code (rewrite body)
    | .extern data => .extern data }

/-- Partial applications still use the first matching declaration's original arity. -/
theorem mapBody_globals (rewrite : Code .impure → Code .impure) (P : List (Decl .impure)) :
    GlobalInfo.ofDecls (P.map (mapBody rewrite)) = GlobalInfo.ofDecls P := by
  unfold GlobalInfo.ofDecls
  congr 1
  funext f
  rw [List.find?_map, Option.map_map]
  rfl

/-- Replacing all bodies at once preserves calls, including mutual recursion.
Each direction uses the other module's closure rule with the very same frame. -/
theorem mapBody_closedCall {rt : RuntimeModel} (rewrite : Code .impure → Code .impure)
    (preserves : ∀ (R : CallRel rt) s body v t,
      Exec (withCall rt R) .empty s (rewrite body) (.returned v t) ↔
      Exec (withCall rt R) .empty s body (.returned v t))
    (P : List (Decl .impure)) (prim : CallRel rt) (enter : rt.State → rt.State)
    (leave : rt.State → rt.State → rt.State) :
    closedCall (rt := rt) (P.map (mapBody rewrite)) prim enter leave =
      closedCall (rt := rt) P prim enter leave := by
  funext f vs s t v
  apply propext
  constructor
  · intro call R base step
    apply call R base
    intro e mem b value args caller start result final bind run
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mem
    simp only [mapBody] at value
    cases h : d.value with
    | extern => simp [h] at value
    | code a =>
      simp [h] at value
      subst b
      exact step d hd a h args caller start result final bind ((preserves R _ _ _ _).mp run)
  · intro call R base step
    apply call R base
    intro d mem b value args caller start result final bind run
    exact step (mapBody rewrite d) (List.mem_map_of_mem mem) (rewrite b)
      (by simp [mapBody, value]) args caller start result final bind ((preserves R _ _ _ _).mpr run)

end CertiLean.Source

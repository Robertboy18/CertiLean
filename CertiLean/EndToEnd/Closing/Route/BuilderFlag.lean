/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.BuilderRuns
public import CertiLean.EndToEnd.Closing.Route.RunStatic

import all CertiLean.EndToEnd.Closing.Route.CellArray
import all CertiLean.EndToEnd.Closing.Route.CellReplay
import all CertiLean.Source.Claim.NumberCall
import all CertiLean.Source.Readback

/-!
# Platform flags during initialization of stored closures

A cached constant takes precedence over a primitive. Local declarations are handled
by the usual evaluator before this handler is called.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open CertiLean.EmitC CertiLean.CompCert.V318
open Lean CertiLean.Runtime CertiLean.Source CertiLean.Source.Model
open CertiLean.CompCert.V318.Concrete.Runtime (CellUnit)

/-- Use a fixed answer only for an enabled, unshadowed query on the boxed unit. -/
private def query {σ : Type} [Stored σ] (q : PlatformFlag) (b enabled : Bool)
    (stored : Name → Option Value) : Handler σ := fun f vs s =>
  if f = q.name ∧ enabled ∧ (stored f).isNone then
    match vs with
    | [.tagged 0] => some (Stored.adopt s [] (Stored.view s), .scalar (.uint8 b.toUInt8))
    | _ => primitiveAt enabled stored f vs s
  else primitiveAt enabled stored f vs s

/-- Substituting the actual platform answer recovers the ordinary primitive handler. -/
private theorem query_eq {σ : Type} [Stored σ] (q : PlatformFlag) :
    query (σ := σ) q q.value = primitiveAt := by
  funext enabled stored f vs s
  unfold query
  split
  · rename_i h
    obtain ⟨rfl, active, missing⟩ := h
    split
    · have unbound := Option.isNone_iff_eq_none.mp missing
      simp only [primitiveAt, primitive, unbound, active]
      cases q <;> rfl
    · rfl
  · rfl

/-- Check the entire initialization sequence at one platform answer. -/
@[no_expose] noncomputable def buildersAtFlag (q : PlatformFlag) (b : Bool) (plan : StaticPlan)
    (items : List Surface.ExternalItem) (names : List (Name × String)) (fuel : Nat)
    (units : List CellUnit) (arities : CellUnit → GlobalInfo) : Bool :=
  (runWith (CellBuilder.cachedUsing (smallSteps (query q b)) plan.positions.length fuel arities)
    fuel (names.map Prod.fst) (plan.replayValue items names)
    (Cached.ofState plan.replayState) units).isSome

/-- Successful runs at both answers prove the usual builder check on every platform. -/
theorem builders_of_both (q : PlatformFlag) (plan : StaticPlan)
    (items : List Surface.ExternalItem) (names : List (Name × String)) (fuel : Nat)
    (units : List CellUnit) (arities : CellUnit → GlobalInfo)
    (no : buildersAtFlag q false plan items names fuel units arities = true)
    (yes : buildersAtFlag q true plan items names fuel units arities = true) :
    CellBuilder.check plan items names fuel units arities = true := by
  have actual : buildersAtFlag q q.value plan items names fuel units arities = true := by
    cases q.value
    · exact no
    · exact yes
  rw [buildersAtFlag, query_eq] at actual
  exact actual

end CertiLean.EndToEnd.CellReplay

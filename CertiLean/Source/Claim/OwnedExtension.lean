/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.AllTables

/-! # Conservativity of the counted checked array store registration

Compare the entire table layer, for arbitrary primitives, foreign answers,
arguments, heaps and results. Neither comparison uses a caller invariant.
-/

@[expose] public section

namespace CertiLean.Source.Model.OwnedOp

open Lean CertiLean.Runtime

/-- The previous table layer consists of the unchanged primitives, array,
natural and exact tables, the original ownership test table and every other runtime and foreign table. -/
def Prior (p : Primitives) (gives : ForeignAnswers) (f : Name) (vs : List Value)
    (s t : State) (r : Value) : Prop :=
  ((p.withTable ArrayOp.countedTable).withNatCalls.withTable ExactOp.table).call f vs s t r ∨
    OwnerOp.table.Call f vs s t r ∨
    ∃ k : CallFamily, k ≠ .fixed .owners ∧ (k.table gives).Call f vs s t r

variable {p : Primitives} {gives : ForeignAnswers} {f : Name} {vs : List Value}
    {s t : State} {r : Value}

/-- Every old call is still present. The exact disjunction describes all
possible additions, even when the primitive relation itself overlaps. -/
theorem extension_iff :
    (p.withTables gives).call f vs s t r ↔ Prior p gives f vs s t r ∨
      f = ``Array.set! ∧ SetBang vs s t r := by
  constructor
  · rintro (early | ⟨kind, call⟩)
    · exact .inl (.inl early)
    by_cases eq : kind = .fixed .owners
    · subst kind
      rcases call_iff.mp call with old | added
      · exact .inl (.inr (.inl old))
      · exact .inr added
    · exact .inl (.inr (.inr ⟨kind, eq, call⟩))
  · rintro ((early | old | ⟨kind, -, call⟩) | ⟨rfl, step⟩)
    · exact .inl early
    · exact .inr ⟨.fixed .owners, call_iff.mpr (.inl old)⟩
    · exact .inr ⟨kind, call⟩
    · exact .inr ⟨.fixed .owners, OwnedOp.setBang, rfl, step⟩

/-- At every other name the relations agree in both directions. -/
theorem unchanged (other : f ≠ ``Array.set!) :
    (p.withTables gives).call f vs s t r ↔ Prior p gives f vs s t r :=
  extension_iff.trans ⟨fun call => call.resolve_right (fun added => other added.1), Or.inl⟩

/-- At the registered name itself the actual counted source model has
exactly the counted store rule, for every choice of foreign answers. -/
theorem setBang_iff (smallTags : Bool) :
    (routePrims (.tables gives) smallTags).call ``Array.set! vs s t r ↔ SetBang vs s t r := by
  constructor
  · exact RuntimeOp.step_of_withTables ⟨.owners, OwnedOp.setBang⟩ rfl rfl
      (fun _ _ _ _ => Prim.not_of_not_mem (RuntimeTable.owners.name_outside OwnedOp.setBang).1)
  · exact fun call => .inr ⟨.fixed .owners, OwnedOp.setBang, rfl, call⟩

/-- For any name except the new operation the old finder has exactly
the same answer, including every failed lookup. -/
theorem lookup_unchanged {f : Name} (other : f ≠ ``Array.set!) :
    RuntimeTable.owners.ofName? f =
      (RuntimeTable.lookup? OwnerOp.table OwnerOp.all f).map (fun _ => exclusive) := by
  change RuntimeTable.lookup? table all f = _
  have ne : ``Array.set! ≠ f := Ne.symm other
  simp only [RuntimeTable.lookup?, all, OwnerOp.all, List.find?_cons, List.find?_nil,
    table, name, OwnerOp.table]
  have different : CertiLean.EmitC.Utf8.Name.bytesBEq.beq ``Array.set! f = false := by
    rw [CertiLean.EmitC.Utf8.Name.bytesBEq_eq]
    exact beq_eq_false_iff_ne.mpr ne
  rw [different]
  split <;> rfl

/-- The ownership table finds the checked store at its Lean name. -/
theorem lookup_setBang : RuntimeTable.owners.ofName? ``Array.set! = some setBang := by
  rfl

end CertiLean.Source.Model.OwnedOp

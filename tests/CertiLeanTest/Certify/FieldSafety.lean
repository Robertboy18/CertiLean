/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLeanTest.Certify.Spine
import CertiLeanTest.Certify.Fields

/-! # Concrete domains and rejected operations for retained fields -/

open Lean Lean.Compiler.LCNF CertiLean.Source.Claim CertiLean.Runtime
open CertiLeanTest.Certify.Fields CertiLeanTest.Certify.Spine

namespace CertiLeanTest.Certify.FieldSafety

private def x : FVarId := ⟨`x⟩
private def y : FVarId := ⟨`y⟩
private def p : Param .impure := ⟨x, `x, .const `lcObj [], true⟩
private def retain (checked : Bool) : Code .impure := .inc x 1 checked false (.return x)
private def project (j : Nat) : Code .impure :=
  .let ⟨y, `y, .const `lcObj [], .oproj j x⟩ (.return y)

theorem rejects_unchecked_immediate (n : Nat) :
    Traversal.stepWith? true 2 [p] [.tagged n] (retain false) = none := by rfl

theorem permits_checked_immediate (n : Nat) :
    Traversal.stepWith? true 2 [p] [.tagged n] (retain true) = some (.done (.tagged n)) := by rfl

theorem permits_unchecked_heap (n : Nat) (is : List Image) :
    Traversal.stepWith? true 2 [p] [.ctor n is] (retain false) = some (.done (.ctor n is)) := by rfl

theorem rejects_missing_projection (n : Nat) (i : Image) :
    Traversal.stepWith? true 2 [p] [.ctor n [i]] (project 1) = none := by rfl

theorem permits_projection (n : Nat) (i j : Image) :
    Traversal.stepWith? true 2 [p] [.ctor n [i, j]] (project 1) = some (.done j) := by rfl

theorem erased_value_guard (ps : List (Param .impure)) (values : List Bool) :
    operandValues ps values [.erased] = none ∧
    operandValuesWith (some false) ps values [.erased] = some [false] := by
  exact ⟨rfl, rfl⟩

#assert_axioms rejects_unchecked_immediate permits_checked_immediate permits_unchecked_heap
#assert_axioms rejects_missing_projection permits_projection erased_value_guard

private theorem reaches {X Y Q : Type} {s : StepSystem X Q Y}
    {i : Inputs Unit X} (h : Terminates s i) :
    ∃ x y, i.Rep () x ∧ s.Run x y := by
  obtain ⟨x, hx⟩ := i.covers ()
  obtain ⟨y, hy⟩ := (h () x hx).ends
  exact ⟨x, y, hx, hy⟩

private theorem hasRun {X Y Q : Type} {s : StepSystem X Q Y}
    {i : Inputs Unit X} (h : Terminates s i) : ∃ x y, s.Run x y := by
  obtain ⟨x, y, _, ran⟩ := reaches h
  exact ⟨x, y, ran⟩

private def here (n : Nat) (h : n < smallNatBound CertiLean.RuntimeLimits.lean64) :=
  ObjectArgument.immediate n h

open CertiLean.CompCert.V318.Concrete.Program.GeneratedMainInlineHeader

/-- The quantified spine includes actual calls. The result reads back
the second key in the fresh option. -/
theorem returnedField :
    let input := first?.certified.input
    let machine := clightMemorySystem input.program input.treeRuntime input.function
    ∃ x y, machine.Run x y ∧ ∃ n, Image.Holds identifiers.projection n y.2
      (.ctor 1 [.tagged 7]) y.1 := by
  let tree : Branch Nat := .node (.node .tip 7 .tip) 11 .tip
  have branches := first?.certified.total tree (by
    refine Spine.Visit.spine ?_
    refine .more (⟨11, ⟨Branch.tip, ()⟩⟩ : Σ _ : Nat, Σ _ : Branch Nat, Unit)
      (Spine.Entry.optional (.single (here 11 (by decide)))) (Spine.Root.leaf _ 0 (by decide), ()) ?_
    exact .last (⟨7, ⟨Branch.tip, ()⟩⟩ : Σ _ : Nat, Σ _ : Branch Nat, Unit)
      (Spine.Entry.optional (.single (here 7 (by decide)))) (Spine.Root.leaf _ 0 (by decide), ()))
  obtain ⟨x, y, represented, ran⟩ := reaches branches.1
  refine ⟨x, y, ran, ?_⟩
  obtain ⟨n, i, held, read⟩ := (branches.2 x represented y ran (some 7)).mpr (by simp [first?, tree])
  change (∃ a j, i = .ctor 1 [j] ∧ Image.tagged a = j ∧ some a = some 7) at read
  obtain ⟨a, j, rfl, rfl, eq⟩ := read
  cases eq
  exact ⟨n, held⟩

/-- Repeated projections can refer to the same allocated option even
after the allocation of a nested pair. -/
theorem repeated :
    let input := endpoints.certified.input
    let machine := clightMemorySystem input.program input.treeRuntime input.function
    ∃ x y, machine.Run x y := by
  have h := endpoints.certified.total (α := Option Nat) ⟨some 3, some 7, 55⟩
    (Spine.Entry.optional (.single (here 3 (by decide)))).object
    (Spine.Entry.optional (.single (here 7 (by decide)))).object (here 55 (by decide)).root
  exact hasRun h.1

#assert_axioms returnedField repeated
end CertiLeanTest.Certify.FieldSafety

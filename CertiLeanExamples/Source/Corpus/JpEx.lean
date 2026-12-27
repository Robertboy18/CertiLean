/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction
import all CertiLeanExamples.Source.Corpus.Recorded
import all Lean.Compiler.LCNF.Types
import all CertiLeanExamples.Source.Joins
public import CertiLeanExamples.Source.Corpus.Recorded
public import CertiLeanExamples.Source.Corpus.Rank
public import CertiLeanExamples.Source.Joins
public import CertiLean.Source.Sx

/-!
# Top-half check for `jpEx 7 = 3`: one join point

The program is the recorded compiled code of `CertiLean.Source.Corpus`: real Lean 4.37
compiler output, under the RC-off pass configuration of `CertiLean.Source.DropRC`, recorded by
`#record_impure` (`jpEx`, the root's `_redArg` and the root), with the externs `Nat.add`,
`Nat.sub`, `Nat.mul`, `Nat.decLt` and `Nat.decEq`. The compiled `jpEx` declares the join point
`_jp.1` (`fun y => y * y - y * 2`) and jumps to it from both alternatives of `n < 5`, with
`n + 1` and with `n - 4`. The join point is proved once, as a `JoinSummary` whose precondition
carries the jumped value as a ghost `Nat`; both jumps use it (`wp_jmp`). Nothing is recursive, so
the rank is the level in the compiled call graph.

`certificateJpEx7.topHalf` (`Model.Certificate.topHalf`) says that the recorded root has a closed
run in the source semantics that returns `boolVal (decide (jpEx 7 = 3))`; the equational content is
the `Step` proofs, the guard contributes structural well-formedness and fragment membership only,
and nothing here is about the emitted C. `certificateJpEx7` is a `Model.Certificate`, with the
pinned frame, primitives and ABI of `CertiLean.Source.Model`; the statement of
`certificateJpEx7.topHalf` is an example in `CertiLeanTest.Source.HeapChanges`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

namespace CertiLean.Source.Corpus.JpExCheck

open CertiLean.Source CertiLean.Source.Model
open CertiLean renaming uniqFVarId → u

/-- The compiled name of `rootJpEx7._redArg`. -/
abbrev redArgJpEx7 : Name := `CertiLean.Source.Corpus.rootJpEx7._redArg

/-- The specifications of the program. -/
def spec (n : Name) : Spec rt :=
  if n = ``jpEx then natSpec jpEx
  else if n = redArgJpEx7 then redArgSpec (jpEx 7 = 3)
  else rootSpec abi (jpEx 7 = 3)

/-- The specifications; the `Nat` result of `jpEx` is stable under heap growth (`NatRep.grow`). -/
def specs : Specs frame where
  spec := spec
  res_grow n s s' b r hg h := by
    revert b
    by_cases h1 : n = ``jpEx
    · subst h1; exact fun _ h => NatRep.grow hg h
    by_cases h2 : n = redArgJpEx7
    · subst h2; exact fun _ h => h
    rw [show spec n = rootSpec abi (jpEx 7 = 3) by simp [spec, h1, h2]]
    exact fun _ h => h

/-- Level of each declaration in the compiled call graph (callees lower). -/
def level (n : Name) : Nat :=
  if n = ``jpEx then 0 else if n = redArgJpEx7 then 1 else 2

/-- The rank: the level of the callee (`jpEx` does not recurse, so the measure is constant). -/
abbrev rankRel : WellFoundedRelation (Key specs) := levelRank level fun _ => 0

/-! ## The bodies -/

/-- The join point `_jp.1` of the recorded `jpEx`, read off the recorded body (`noncomputable`:
the compiler cannot compile a reference to a recorded declaration). -/
noncomputable def jpDecl : FunDecl .impure :=
  match jpEx.impure.value with
  | .code (.jp d _) => d
  | _ => .mk ⟨.anonymous⟩ .anonymous #[] (.const ``Nat []) (.return ⟨.anonymous⟩)

/-- The compiled body of `jpEx`: the join point `_jp.1` computing `y * y - y * 2`, then
`Nat.decLt n 5` and, in each alternative, `n + 1` or `n - 4` passed to `_jp.1`. -/
theorem step_jpEx {P : List (Decl .impure)} : Step specs P prim rankRel.rel jpEx.impure := by
  sx_nat_entry [jpEx.impure], NatRep s₁ (jpEx n) r
  have h1 : (1 : Nat) < bound := by decide
  have h2 : (2 : Nat) < bound := by decide
  have h4 : (4 : Nat) < bound := by decide
  have h5 : (5 : Nat) < bound := by decide
  -- The jumped value `m` is a ghost of the join point's precondition.
  let Pre : List Value → State → Prop := fun vs t =>
    ∃ m w, vs = [w] ∧ NatRep t m w ∧ m * m - m * 2 = jpEx n ∧ Grow s₀ t ∧ Inv t
  have hsum : JoinSummary (withCall rt R) .empty (fun _ => False) jpDecl Pre
      (fun r s₁ => NatRep s₁ (jpEx n) r ∧ Grow s₀ s₁ ∧ Inv s₁) := by
    rintro J' - vs t ⟨m, w, rfl, hw, hm, hg, hi⟩
    refine ⟨t.write (u 2) w, rfl, ?_⟩
    let t₂ := t.write (u 2) w
    have hw₂ : NatRep t₂ m w := NatRep.grow (Grow.write _ _ _) hw
    obtain ⟨r₃, s₃, hc₃, hrep₃, hg₃, hi₃, hf₃⟩ := natMul_contract (s := t₂) hi hw₂ hw₂
    refine wp_let_fap (s' := s₃) (v := r₃)
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₃) ?_
    refine wp_let_lit (.natImmediate h2) ?_
    let s₄ := (s₃.write (u 3) r₃).write (u 4) (.tagged 2)
    obtain ⟨r₅, s₅, hc₅, hrep₅, hg₅, hi₅, hf₅⟩ :=
      natMul_contract (s := s₄) hi₃ (NatRep.grow (by sx_grow) hw₂) (NatRep.small h2)
    refine wp_let_fap (s' := s₅) (v := r₅)
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₅) ?_
    obtain ⟨r₆, s₆, hc₆, hrep₆, hg₆, hi₆, -⟩ :=
      natSub_contract (s := s₅.write (u 5) r₅) hi₅ (NatRep.grow (by sx_grow) hrep₃)
        (NatRep.grow (Grow.write _ _ _) hrep₅)
    refine wp_let_fap (s' := s₆) (v := r₆)
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₆) ?_
    refine wp_return (by sx_read) ⟨?_, by sx_grow, hi₆⟩
    rw [← hm]
    exact NatRep.grow (Grow.write _ _ _) hrep₆
  refine wp_jp ?_
  change WP _ (JoinEnv.empty.insert jpDecl) _ _ _
  refine wp_let_lit (.natImmediate h5) ?_
  refine wp_let_fap (v := boolVal (decide (n < 5)))
    (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
    (hprim _ _ _ _ _ (natDecLt_contract (NatRep.grow (by sx_grow) hv) (NatRep.small h5))) ?_
  let s₉ := (s₀.write (u 8) (.tagged 5)).write (u 9) (boolVal (decide (n < 5)))
  have hd₉ : s₉.read (u 9) = some (boolVal (decide (n < 5))) := by sx_read
  by_cases hn : n < 5
  · have ht : (boolVal (decide (n < 5))).caseTag? s₉ = some 1 := by simp [boolVal_tag, hn]
    refine wp_cases hd₉ ht rfl ?_
    refine wp_let_lit (.natImmediate h1) ?_
    obtain ⟨r₁₃, s₁₃, hc₁₃, hrep₁₃, hg₁₃, hi₁₃, -⟩ :=
      natAdd_contract (s := s₉.write (u 12) (.tagged 1)) hinv (NatRep.grow (by sx_grow) hv)
        (NatRep.small h1)
    refine wp_let_fap (s' := s₁₃) (v := r₁₃)
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₁₃) ?_
    exact wp_jmp rfl hsum (fun _ h => h.elim) (.cons (.fvar (by sx_read)) .nil)
      ⟨n + 1, r₁₃, rfl, NatRep.grow (Grow.write _ _ _) hrep₁₃, by simp [jpEx, hn], by sx_grow,
        hi₁₃⟩
  · have ht : (boolVal (decide (n < 5))).caseTag? s₉ = some 0 := by simp [boolVal_tag, hn]
    refine wp_cases hd₉ ht rfl ?_
    refine wp_let_lit (.natImmediate h4) ?_
    obtain ⟨r₁₁, s₁₁, hc₁₁, hrep₁₁, hg₁₁, hi₁₁, -⟩ :=
      natSub_contract (s := s₉.write (u 10) (.tagged 4)) hinv (NatRep.grow (by sx_grow) hv)
        (NatRep.small h4)
    refine wp_let_fap (s' := s₁₁) (v := r₁₁)
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₁₁) ?_
    exact wp_jmp rfl hsum (fun _ h => h.elim) (.cons (.fvar (by sx_read)) .nil)
      ⟨n - 4, r₁₁, rfl, NatRep.grow (Grow.write _ _ _) hrep₁₁, by simp [jpEx, hn], by sx_grow,
        hi₁₁⟩

/-- The compiled `rootJpEx7._redArg`: call `jpEx` on the literal `7` and compare with the
literal `3`. -/
theorem step_redArgJpEx7 {P : List (Decl .impure)} (hP : declNames P ``jpEx) :
    Step specs P prim rankRel.rel rootJpEx7.redArg.impure := by
  sx_redArg_entry rootJpEx7.redArg.impure, jpEx 7 = 3
  have h7 : (7 : Nat) < bound := by decide
  have h3 : (3 : Nat) < bound := by decide
  refine wp_let_lit (.natImmediate h7) ?_
  obtain ⟨r, s₃, hc, hres, hg, hi, hr⟩ :=
    hreal ⟨``jpEx, (7 : Nat)⟩ hP
      (levelRank_level (by show level ``jpEx < level redArgJpEx7; decide))
      [.tagged 7] (s₀.write (u 2) (.tagged 7)) ⟨.tagged 7, rfl, NatRep.small h7⟩ hinv
  have hres' : NatRep s₃ (jpEx 7) r := hres
  refine wp_let_fap (s' := s₃) (v := r) (.cons (.fvar (by sx_read)) .nil) hc ?_
  refine wp_let_lit (.natImmediate h3) ?_
  refine wp_let_fap (v := boolVal (decide (jpEx 7 = 3)))
    (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
    (hprim _ _ _ _ _ (natDecEq_contract (NatRep.grow (by sx_grow) hres') (NatRep.small h3))) ?_
  exact wp_return (by sx_read) ⟨rfl, by sx_grow, hi⟩

/-- The compiled root `rootJpEx7`: call its `_redArg` with an erased argument. -/
theorem step_rootJpEx7 {P : List (Decl .impure)} (hP : declNames P redArgJpEx7) :
    Step specs P prim rankRel.rel rootJpEx7.impure := by
  sx_root_step rootJpEx7.impure, redArgJpEx7, hP,
    levelRank_level (by show level redArgJpEx7 < level ``rootJpEx7; decide), jpEx 7 = 3

/-! ## The check -/

/-- The recorded program of the check `jpEx 7 = 3`. -/
noncomputable def programJpEx7 : Program :=
  ⟨[jpEx.impure, rootJpEx7.redArg.impure, rootJpEx7.impure],
    [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.decLt, ``Nat.decEq]⟩

/-- The guard accepts `programJpEx7`. -/
theorem programJpEx7_guard : Guard.check programJpEx7 = true := by decide

/-- The top-half certificate for `jpEx 7 = 3`. -/
noncomputable def certificateJpEx7 : Certificate programJpEx7 rootJpEx7.impure (jpEx 7 = 3) where
  check :=
    { guard := programJpEx7_guard
      root_mem := by simp [programJpEx7]
      root_sig := by exact ⟨rfl, rfl⟩
      S := specs
      root_spec := by rfl
      rank := rankRel.rel
      rank_wf := rankRel.wf
      steps := by
        have hP : declNames programJpEx7.decls ``jpEx := List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
        have hR : declNames programJpEx7.decls redArgJpEx7 :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        intro d hd
        simp only [programJpEx7, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact step_jpEx
        · exact step_redArgJpEx7 hP
        · exact step_rootJpEx7 hR }

end CertiLean.Source.Corpus.JpExCheck

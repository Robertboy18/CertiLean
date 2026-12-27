/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all CertiLean.Tactic.Certify.Reduction
public import CertiLean.EmitC.NameBytes
import all CertiLeanExamples.Source.Corpus.Recorded
import all Lean.Compiler.LCNF.Types
public import CertiLeanExamples.Source.Corpus.Recorded
public import CertiLeanExamples.Source.Corpus.Rank
public import CertiLean.Source.Sx

/-!
# Top-half checks for `count 10`, `count 0`, `sumTo 100`, the bounds on `count 3` and `2 ^ 64`

The programs are the recorded compiled code of `CertiLean.Source.Corpus`: real Lean 4.37
compiler output, under the RC-off pass configuration of `CertiLean.Source.DropRC`, recorded by
`#record_impure` (the callees, the root's `_redArg` and the root). The externs are `Nat.decEq`,
`Nat.sub`, `Nat.add`, `Nat.decLe` and `Nat.decLt`. One family of specifications covers the five
checks: `count`, `sumTo`, `addOne` and `subOne` take and return represented `Nat`s (`NatRep`), so
their results are carried across the heap growth of later calls. The check
`subOne (addOne (2 ^ 64)) = 2 ^ 64` runs the MPZ literal `18446744073709551616` (emitted as
`lean_cstr_to_nat`) through the literal rule `natLiteral_contract`. The rank is (level of the
callee in the compiled call graph, `Nat` argument).

For each certificate `C` below, `C.topHalf` (`Model.Certificate.topHalf`) says that the recorded
root has a closed run in the source semantics that returns `boolVal (decide p)`; the equational
content is the `Step` proofs below, the guard (`*_guard`) contributes structural well-formedness and
fragment membership only, and nothing here is about the emitted C. The results are
`Model.Certificate`s, with the pinned frame, primitives and ABI of `CertiLean.Source.Model`; the
statements of `C.topHalf` at them are examples in `CertiLeanTest.Source.HeapChanges`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

namespace CertiLean.Source.Corpus.ArithCheck

open CertiLean.Source CertiLean.Source.Model
open CertiLean renaming uniqFVarId → u

/-- The compiled name of `rootCount10._redArg`. -/
abbrev redArgCount10 : Name := `CertiLean.Source.Corpus.rootCount10._redArg
/-- The compiled name of `rootCount0._redArg`. -/
abbrev redArgCount0 : Name := `CertiLean.Source.Corpus.rootCount0._redArg
/-- The compiled name of `rootSumTo100._redArg`. -/
abbrev redArgSumTo100 : Name := `CertiLean.Source.Corpus.rootSumTo100._redArg
/-- The compiled name of `rootCountBounds._redArg`. -/
abbrev redArgCountBounds : Name := `CertiLean.Source.Corpus.rootCountBounds._redArg
/-- The compiled name of `rootSubOneAddOne._redArg`. -/
abbrev redArgSubOneAddOne : Name := `CertiLean.Source.Corpus.rootSubOneAddOne._redArg

-- Compare name components by their bytes so public key types reduce in an importing module.
attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq in
/-- The specifications of the five programs. -/
def spec (n : Name) : Spec rt :=
  if n = ``count then natSpec count
  else if n = ``sumTo then natSpec sumTo
  else if n = ``addOne then natSpec addOne
  else if n = ``subOne then natSpec subOne
  else if n = redArgCount10 then redArgSpec (count 10 = 10)
  else if n = redArgCount0 then redArgSpec (count 0 = 0)
  else if n = redArgSumTo100 then redArgSpec (sumTo 100 = 5050)
  else if n = redArgCountBounds then redArgSpec (2 ≤ count 3 ∧ count 3 < 5)
  else if n = redArgSubOneAddOne then redArgSpec (subOne (addOne (2 ^ 64)) = 2 ^ 64)
  else if n = ``rootCount10 then rootSpec abi (count 10 = 10)
  else if n = ``rootCount0 then rootSpec abi (count 0 = 0)
  else if n = ``rootSumTo100 then rootSpec abi (sumTo 100 = 5050)
  else if n = ``rootCountBounds then rootSpec abi (2 ≤ count 3 ∧ count 3 < 5)
  else rootSpec abi (subOne (addOne (2 ^ 64)) = 2 ^ 64)

/-- The specifications; `Nat` results are stable under heap growth (`NatRep.grow`). -/
def specs : Specs frame where
  spec := spec
  res_grow n s s' b r hg h := by
    revert b
    by_cases h1 : n = ``count
    · subst h1; exact fun _ h => NatRep.grow hg h
    by_cases h2 : n = ``sumTo
    · subst h2; exact fun _ h => NatRep.grow hg h
    by_cases h3 : n = ``addOne
    · subst h3; exact fun _ h => NatRep.grow hg h
    by_cases h4 : n = ``subOne
    · subst h4; exact fun _ h => NatRep.grow hg h
    by_cases h5 : n = redArgCount10
    · subst h5; exact fun _ h => h
    by_cases h6 : n = redArgCount0
    · subst h6; exact fun _ h => h
    by_cases h7 : n = redArgSumTo100
    · subst h7; exact fun _ h => h
    by_cases h8 : n = redArgCountBounds
    · subst h8; exact fun _ h => h
    by_cases h9 : n = redArgSubOneAddOne
    · subst h9; exact fun _ h => h
    by_cases h10 : n = ``rootCount10
    · subst h10; exact fun _ h => h
    by_cases h11 : n = ``rootCount0
    · subst h11; exact fun _ h => h
    by_cases h12 : n = ``rootSumTo100
    · subst h12; exact fun _ h => h
    by_cases h13 : n = ``rootCountBounds
    · subst h13; exact fun _ h => h
    rw [show spec n = rootSpec abi (subOne (addOne (2 ^ 64)) = 2 ^ 64) by
      simp [spec, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]]
    exact fun _ h => h

/-- Level of each declaration in the compiled call graph (callees lower). -/
def level (n : Name) : Nat :=
  if n = ``count ∨ n = ``sumTo ∨ n = ``addOne ∨ n = ``subOne then 0
  else if n = redArgCount10 ∨ n = redArgCount0 ∨ n = redArgSumTo100 ∨ n = redArgCountBounds ∨
    n = redArgSubOneAddOne then 1
  else 2

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq in
/-- The source measure: the structural argument of `count` and `sumTo`. -/
def measure : Key specs → Nat
  | ⟨n, a⟩ =>
    if h : n = ``count then (cast (congrArg (fun m => (specs.spec m).A) h) a : Nat)
    else if h' : n = ``sumTo then (cast (congrArg (fun m => (specs.spec m).A) h') a : Nat)
    else 0

/-- The rank: lexicographic on (level, measure). -/
abbrev rankRel : WellFoundedRelation (Key specs) := levelRank level measure

/-- `count` keys decrease with their argument. -/
theorem rank_count {m n : Nat} (h : m < n) : rankRel.rel ⟨``count, m⟩ ⟨``count, n⟩ :=
  levelRank_measure rfl h

/-- `sumTo` keys decrease with their argument. -/
theorem rank_sumTo {m n : Nat} (h : m < n) : rankRel.rel ⟨``sumTo, m⟩ ⟨``sumTo, n⟩ :=
  levelRank_measure rfl h

/-! ## The bodies -/

/-- The compiled body of `count`, in every program that contains it. -/
theorem step_count {P : List (Decl .impure)} (hP : declNames P ``count) :
    Step specs P prim rankRel.rel count.impure := by
  sx_nat_entry [count.impure], NatRep s₁ (count n) r
  have hn0 : (0 : Nat) < bound := by decide
  have hn1 : (1 : Nat) < bound := by decide
  let s₂ := s₀.write (u 2) (.tagged 0)
  let s₃ := s₂.write (u 3) (boolVal (decide (n = 0)))
  have g₀₂ : Grow s₀ s₂ := Grow.write _ _ _
  have g₀₃ : Grow s₀ s₃ := Grow.trans g₀₂ (Grow.write _ _ _)
  have hv₂ : NatRep s₂ n v := NatRep.grow (Grow.trans (Grow.write _ _ _) g₀₂) hv
  have hc₃ : R ``Nat.decEq [v, .tagged 0] s₂ s₂ (boolVal (decide (n = 0))) :=
    hprim _ _ _ _ _ (natDecEq_contract hv₂ (NatRep.small hn0))
  refine wp_let_lit (.natImmediate hn0) ?_
  refine wp_let_fap (s' := s₂) (v := boolVal (decide (n = 0)))
    (.cons (.fvar (by sx_read))
      (.cons (.fvar (by sx_read)) .nil)) hc₃ ?_
  have hd₃ : s₃.read (u 3) = some (boolVal (decide (n = 0))) := by sx_read
  have hd₂ : s₃.read (u 2) = some (.tagged 0) := by sx_read
  by_cases hn : n = 0
  · subst hn
    refine wp_cases hd₃ (boolVal_tag _ s₃) rfl ?_
    exact wp_return hd₂ ⟨NatRep.small hn0, g₀₃, hinv⟩
  · have ht : (boolVal (decide (n = 0))).caseTag? s₃ = some 0 := by simp [boolVal_tag, hn]
    refine wp_cases hd₃ ht rfl ?_
    let s₄ := s₃.write (u 4) (.tagged 1)
    have g₀₄ : Grow s₀ s₄ := Grow.trans g₀₃ (Grow.write _ _ _)
    have hv₄ : NatRep s₄ n v := NatRep.grow (Grow.trans (Grow.write _ _ _) g₀₄) hv
    have hd₄ : s₄.read (u 4) = some (.tagged 1) := by sx_read
    refine wp_let_lit (.natImmediate hn1) ?_
    obtain ⟨r₅, s₅, hc₅, hrep₅, hg₅, hi₅, hr₅⟩ :=
      natSub_contract (s := s₄) hinv hv₄ (NatRep.small hn1)
    refine wp_let_fap (s' := s₅) (v := r₅)
      (.cons (.fvar (by sx_read))
        (.cons (.fvar (by sx_read)) .nil))
      (hprim _ _ _ _ _ hc₅) ?_
    let s₅' := s₅.write (u 5) r₅
    have hi₅' : Inv s₅' := hi₅
    obtain ⟨r₆, s₆, hc₆, hres₆, hg₆, hi₆, hr₆⟩ :=
      hreal ⟨``count, n - 1⟩ hP (rank_count (by omega))
        [r₅] s₅' ⟨r₅, rfl, NatRep.grow (Grow.write _ _ _) hrep₅⟩ hi₅'
    have hres₆' : NatRep s₆ (count (n - 1)) r₆ := hres₆
    refine wp_let_fap (s' := s₆) (v := r₆)
      (.cons (.fvar (by sx_read)) .nil) hc₆ ?_
    let s₆' := s₆.write (u 6) r₆
    have hi₆' : Inv s₆' := hi₆
    have hd₄' : s₆'.read (u 4) = some (.tagged 1) := by sx_read
    obtain ⟨r₇, s₇, hc₇, hrep₇, hg₇, hi₇, -⟩ :=
      natAdd_contract (s := s₆') hi₆' (NatRep.grow (Grow.write _ _ _) hres₆') (NatRep.small hn1)
    refine wp_let_fap (s' := s₇) (v := r₇)
      (.cons (.fvar (by sx_read)) (.cons (.fvar hd₄') .nil))
      (hprim _ _ _ _ _ hc₇) ?_
    have heq : count n = count (n - 1) + 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [count]
    have g₀₇ : Grow s₀ (s₇.write (u 7) r₇) :=
      Grow.trans (Grow.trans (Grow.trans (Grow.trans (Grow.trans (Grow.trans g₀₄ hg₅)
        (Grow.write _ _ _)) hg₆) (Grow.write _ _ _)) hg₇) (Grow.write _ _ _)
    exact wp_return (by sx_read)
      ⟨by rw [heq]; exact NatRep.grow (Grow.write _ _ _) hrep₇, g₀₇, hi₇⟩

/-- The compiled body of `sumTo`, in every program that contains it. -/
theorem step_sumTo {P : List (Decl .impure)} (hP : declNames P ``sumTo) :
    Step specs P prim rankRel.rel sumTo.impure := by
  sx_nat_entry [sumTo.impure], NatRep s₁ (sumTo n) r
  have hn0 : (0 : Nat) < bound := by decide
  have hn1 : (1 : Nat) < bound := by decide
  let s₂ := s₀.write (u 2) (.tagged 0)
  let s₃ := s₂.write (u 3) (boolVal (decide (n = 0)))
  have g₀₂ : Grow s₀ s₂ := Grow.write _ _ _
  have g₀₃ : Grow s₀ s₃ := Grow.trans g₀₂ (Grow.write _ _ _)
  have hv₂ : NatRep s₂ n v := NatRep.grow (Grow.trans (Grow.write _ _ _) g₀₂) hv
  have hc₃ : R ``Nat.decEq [v, .tagged 0] s₂ s₂ (boolVal (decide (n = 0))) :=
    hprim _ _ _ _ _ (natDecEq_contract hv₂ (NatRep.small hn0))
  refine wp_let_lit (.natImmediate hn0) ?_
  refine wp_let_fap (s' := s₂) (v := boolVal (decide (n = 0)))
    (.cons (.fvar (by sx_read))
      (.cons (.fvar (by sx_read)) .nil)) hc₃ ?_
  have hd₃ : s₃.read (u 3) = some (boolVal (decide (n = 0))) := by sx_read
  have hd₂ : s₃.read (u 2) = some (.tagged 0) := by sx_read
  by_cases hn : n = 0
  · subst hn
    refine wp_cases hd₃ (boolVal_tag _ s₃) rfl ?_
    exact wp_return hd₂ ⟨NatRep.small hn0, g₀₃, hinv⟩
  · have ht : (boolVal (decide (n = 0))).caseTag? s₃ = some 0 := by simp [boolVal_tag, hn]
    refine wp_cases hd₃ ht rfl ?_
    let s₄ := s₃.write (u 4) (.tagged 1)
    have g₀₄ : Grow s₀ s₄ := Grow.trans g₀₃ (Grow.write _ _ _)
    have hv₄ : NatRep s₄ n v := NatRep.grow (Grow.trans (Grow.write _ _ _) g₀₄) hv
    have hd₄ : s₄.read (u 4) = some (.tagged 1) := by sx_read
    refine wp_let_lit (.natImmediate hn1) ?_
    obtain ⟨r₅, s₅, hc₅, hrep₅, hg₅, hi₅, hr₅⟩ :=
      natSub_contract (s := s₄) hinv hv₄ (NatRep.small hn1)
    refine wp_let_fap (s' := s₅) (v := r₅)
      (.cons (.fvar (by sx_read))
        (.cons (.fvar (by sx_read)) .nil))
      (hprim _ _ _ _ _ hc₅) ?_
    let s₅' := s₅.write (u 5) r₅
    have hi₅' : Inv s₅' := hi₅
    have hd₄' : s₅'.read (u 4) = some (.tagged 1) := by sx_read
    obtain ⟨r₆, s₆, hc₆, hrep₆, hg₆, hi₆, hr₆⟩ :=
      natAdd_contract (s := s₅') hi₅' (NatRep.grow (Grow.write _ _ _) hrep₅) (NatRep.small hn1)
    refine wp_let_fap (s' := s₆) (v := r₆)
      (.cons (.fvar (by sx_read)) (.cons (.fvar hd₄') .nil))
      (hprim _ _ _ _ _ hc₆) ?_
    let s₆' := s₆.write (u 6) r₆
    have hi₆' : Inv s₆' := hi₆
    have hd₅ : s₆'.read (u 5) = some r₅ := by sx_read
    have g₅₆ : Grow s₅ s₆' := Grow.trans (Grow.trans (Grow.write _ _ _) hg₆) (Grow.write _ _ _)
    obtain ⟨r₇, s₇, hc₇, hres₇, hg₇, hi₇, hr₇⟩ :=
      hreal ⟨``sumTo, n - 1⟩ hP (rank_sumTo (by omega))
        [r₅] s₆' ⟨r₅, rfl, NatRep.grow g₅₆ hrep₅⟩ hi₆'
    have hres₇' : NatRep s₇ (sumTo (n - 1)) r₇ := hres₇
    refine wp_let_fap (s' := s₇) (v := r₇) (.cons (.fvar hd₅) .nil) hc₇ ?_
    let s₇' := s₇.write (u 7) r₇
    have hi₇' : Inv s₇' := hi₇
    have hd₆ : s₇'.read (u 6) = some r₆ := by sx_read
    have g₆₇ : Grow s₆ s₇' := Grow.trans (Grow.trans (Grow.write _ _ _) hg₇) (Grow.write _ _ _)
    obtain ⟨r₈, s₈, hc₈, hrep₈, hg₈, hi₈, -⟩ :=
      natAdd_contract (s := s₇') hi₇' (NatRep.grow g₆₇ hrep₆)
        (NatRep.grow (Grow.write _ _ _) hres₇')
    refine wp_let_fap (s' := s₈) (v := r₈)
      (.cons (.fvar hd₆) (.cons (.fvar (by sx_read)) .nil))
      (hprim _ _ _ _ _ hc₈) ?_
    have heq : sumTo n = (n - 1 + 1) + sumTo (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [sumTo]
    have g₀₈ : Grow s₀ (s₈.write (u 8) r₈) :=
      Grow.trans (Grow.trans (Grow.trans (Grow.trans (Grow.trans g₀₄ hg₅)
        (Grow.trans (Grow.write _ _ _) hg₆)) g₆₇) hg₈) (Grow.write _ _ _)
    exact wp_return (by sx_read)
      ⟨by rw [heq]; exact NatRep.grow (Grow.write _ _ _) hrep₈, g₀₈, hi₈⟩

/-- The compiled `rootCount10._redArg`: call `count` on the literal `10` and compare with `10`. -/
theorem step_redArgCount10 {P : List (Decl .impure)} (hP : declNames P ``count) :
    Step specs P prim rankRel.rel rootCount10.redArg.impure := by
  sx_redArg_entry rootCount10.redArg.impure, count 10 = 10
  let s₂ := s₀.write (u 2) (.tagged 10)
  have hm : (10 : Nat) < bound := by decide
  refine wp_let_lit (.natImmediate hm) ?_
  obtain ⟨r, s₃, hc, hres, hg, hi, hr⟩ :=
    hreal ⟨``count, (10 : Nat)⟩ hP
      (levelRank_level (by show level ``count < level redArgCount10; decide)) [.tagged 10] s₂
      ⟨.tagged 10, rfl, NatRep.small hm⟩ hinv
  have hres' : NatRep s₃ (count 10) r := hres
  refine wp_let_fap (s' := s₃) (v := r)
    (.cons (.fvar (by sx_read)) .nil) hc ?_
  let s₃' := s₃.write (u 3) r
  have hd₂ : s₃'.read (u 2) = some (.tagged 10) := by sx_read
  refine wp_let_fap (s' := s₃') (v := boolVal (decide (count 10 = 10)))
    (.cons (.fvar (by sx_read)) (.cons (.fvar hd₂) .nil))
    (hprim _ _ _ _ _ (natDecEq_contract (NatRep.grow (Grow.write _ _ _) hres') (NatRep.small hm))) ?_
  exact wp_return (by sx_read)
    ⟨rfl, Grow.trans (Grow.trans (Grow.trans (Grow.write _ _ _) hg) (Grow.write _ _ _))
      (Grow.write _ _ _), hi⟩

/-- The compiled `rootCount0._redArg`: call `count` on the literal `0` and compare with `0`. -/
theorem step_redArgCount0 {P : List (Decl .impure)} (hP : declNames P ``count) :
    Step specs P prim rankRel.rel rootCount0.redArg.impure := by
  sx_redArg_entry rootCount0.redArg.impure, count 0 = 0
  let s₂ := s₀.write (u 2) (.tagged 0)
  have hm : (0 : Nat) < bound := by decide
  refine wp_let_lit (.natImmediate hm) ?_
  obtain ⟨r, s₃, hc, hres, hg, hi, hr⟩ :=
    hreal ⟨``count, (0 : Nat)⟩ hP
      (levelRank_level (by show level ``count < level redArgCount0; decide)) [.tagged 0] s₂
      ⟨.tagged 0, rfl, NatRep.small hm⟩ hinv
  have hres' : NatRep s₃ (count 0) r := hres
  refine wp_let_fap (s' := s₃) (v := r)
    (.cons (.fvar (by sx_read)) .nil) hc ?_
  let s₃' := s₃.write (u 3) r
  have hd₂ : s₃'.read (u 2) = some (.tagged 0) := by sx_read
  refine wp_let_fap (s' := s₃') (v := boolVal (decide (count 0 = 0)))
    (.cons (.fvar (by sx_read)) (.cons (.fvar hd₂) .nil))
    (hprim _ _ _ _ _ (natDecEq_contract (NatRep.grow (Grow.write _ _ _) hres') (NatRep.small hm))) ?_
  exact wp_return (by sx_read)
    ⟨rfl, Grow.trans (Grow.trans (Grow.trans (Grow.write _ _ _) hg) (Grow.write _ _ _))
      (Grow.write _ _ _), hi⟩

/-- The compiled `rootSumTo100._redArg`: call `sumTo` on `100` and compare with `5050`. -/
theorem step_redArgSumTo100 {P : List (Decl .impure)} (hP : declNames P ``sumTo) :
    Step specs P prim rankRel.rel rootSumTo100.redArg.impure := by
  sx_redArg_entry rootSumTo100.redArg.impure, sumTo 100 = 5050
  let s₂ := s₀.write (u 2) (.tagged 100)
  have hm : (100 : Nat) < bound := by decide
  have hk : (5050 : Nat) < bound := by decide
  refine wp_let_lit (.natImmediate hm) ?_
  obtain ⟨r, s₃, hc, hres, hg, hi, -⟩ :=
    hreal ⟨``sumTo, (100 : Nat)⟩ hP
      (levelRank_level (by show level ``sumTo < level redArgSumTo100; decide)) [.tagged 100] s₂
      ⟨.tagged 100, rfl, NatRep.small hm⟩ hinv
  have hres' : NatRep s₃ (sumTo 100) r := hres
  refine wp_let_fap (s' := s₃) (v := r)
    (.cons (.fvar (by sx_read)) .nil) hc ?_
  let s₃' := s₃.write (u 3) r
  let s₄ := s₃'.write (u 4) (.tagged 5050)
  refine wp_let_lit (.natImmediate hk) ?_
  have hd₃ : s₄.read (u 3) = some r := by sx_read
  refine wp_let_fap (s' := s₄) (v := boolVal (decide (sumTo 100 = 5050)))
    (.cons (.fvar hd₃) (.cons (.fvar (by sx_read)) .nil))
    (hprim _ _ _ _ _ (natDecEq_contract
      (NatRep.grow (Grow.trans (Grow.write _ _ _) (Grow.write _ _ _)) hres') (NatRep.small hk))) ?_
  exact wp_return (by sx_read)
    ⟨rfl, Grow.trans (Grow.trans (Grow.trans (Grow.trans (Grow.write _ _ _) hg)
      (Grow.write _ _ _)) (Grow.write _ _ _)) (Grow.write _ _ _), hi⟩

/-- The compiled root `rootCount10`: call its `_redArg` with an erased argument. -/
theorem step_rootCount10 {P : List (Decl .impure)} (hP : declNames P redArgCount10) :
    Step specs P prim rankRel.rel rootCount10.impure := by
  sx_root_step rootCount10.impure, redArgCount10, hP,
    levelRank_level (by show level redArgCount10 < level ``rootCount10; decide), count 10 = 10

/-- The compiled root `rootCount0`: call its `_redArg` with an erased argument. -/
theorem step_rootCount0 {P : List (Decl .impure)} (hP : declNames P redArgCount0) :
    Step specs P prim rankRel.rel rootCount0.impure := by
  sx_root_step rootCount0.impure, redArgCount0, hP,
    levelRank_level (by show level redArgCount0 < level ``rootCount0; decide), count 0 = 0

/-- The compiled root `rootSumTo100`: call its `_redArg` with an erased argument. -/
theorem step_rootSumTo100 {P : List (Decl .impure)} (hP : declNames P redArgSumTo100) :
    Step specs P prim rankRel.rel rootSumTo100.impure := by
  sx_root_step rootSumTo100.impure, redArgSumTo100, hP,
    levelRank_level (by show level redArgSumTo100 < level ``rootSumTo100; decide), sumTo 100 = 5050

/-- The compiled body of `addOne`: one `Nat.add` with the literal `1`. -/
theorem step_addOne {P : List (Decl .impure)} : Step specs P prim rankRel.rel addOne.impure := by
  sx_nat_entry [addOne.impure], NatRep s₁ (addOne n) r
  have hn1 : (1 : Nat) < bound := by decide
  refine wp_let_lit (.natImmediate hn1) ?_
  obtain ⟨r₃, s₃, hc₃, hrep₃, hg₃, hi₃, -⟩ :=
    natAdd_contract (s := s₀.write (u 2) (.tagged 1)) hinv (NatRep.grow (by sx_grow) hv)
      (NatRep.small hn1)
  refine wp_let_fap (s' := s₃) (v := r₃)
    (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₃) ?_
  exact wp_return (by sx_read) ⟨NatRep.grow (Grow.write _ _ _) hrep₃, by sx_grow, hi₃⟩

/-- The compiled body of `subOne`: one `Nat.sub` with the literal `1`. -/
theorem step_subOne {P : List (Decl .impure)} : Step specs P prim rankRel.rel subOne.impure := by
  sx_nat_entry [subOne.impure], NatRep s₁ (subOne n) r
  have hn1 : (1 : Nat) < bound := by decide
  refine wp_let_lit (.natImmediate hn1) ?_
  obtain ⟨r₃, s₃, hc₃, hrep₃, hg₃, hi₃, -⟩ :=
    natSub_contract (s := s₀.write (u 2) (.tagged 1)) hinv (NatRep.grow (by sx_grow) hv)
      (NatRep.small hn1)
  refine wp_let_fap (s' := s₃) (v := r₃)
    (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₃) ?_
  exact wp_return (by sx_read) ⟨NatRep.grow (Grow.write _ _ _) hrep₃, by sx_grow, hi₃⟩

/-- The compiled `rootCountBounds._redArg`: `Nat.decLe 2 (count 3)`, then, in its `true`
alternative, `Nat.decLt (count 3) 5`. -/
theorem step_redArgCountBounds {P : List (Decl .impure)} (hP : declNames P ``count) :
    Step specs P prim rankRel.rel rootCountBounds.redArg.impure := by
  sx_redArg_entry rootCountBounds.redArg.impure, 2 ≤ count 3 ∧ count 3 < 5
  have h2 : (2 : Nat) < bound := by decide
  have h3 : (3 : Nat) < bound := by decide
  have h5 : (5 : Nat) < bound := by decide
  have hc3 : count 3 = 3 := by decide
  refine wp_let_lit (.natImmediate h2) ?_
  refine wp_let_lit (.natImmediate h3) ?_
  let s₃ := (s₀.write (u 2) (.tagged 2)).write (u 3) (.tagged 3)
  obtain ⟨r, s₄, hc, hres, hg, hi, hr⟩ :=
    hreal ⟨``count, (3 : Nat)⟩ hP
      (levelRank_level (by show level ``count < level redArgCountBounds; decide)) [.tagged 3] s₃
      ⟨.tagged 3, rfl, NatRep.small h3⟩ hinv
  have hres' : NatRep s₄ (count 3) r := hres
  refine wp_let_fap (s' := s₄) (v := r) (.cons (.fvar (by sx_read)) .nil) hc ?_
  let s₄' := s₄.write (u 4) r
  have hrep : NatRep s₄' (count 3) r := NatRep.grow (by sx_grow) hres'
  refine wp_let_fap (s' := s₄') (v := boolVal (decide (2 ≤ count 3)))
    (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
    (hprim _ _ _ _ _ (natDecLe_contract (NatRep.small h2) hrep)) ?_
  let s₅ := s₄'.write (u 5) (boolVal (decide (2 ≤ count 3)))
  have hd₅ : s₅.read (u 5) = some (boolVal (decide (2 ≤ count 3))) := by sx_read
  have ht : (boolVal (decide (2 ≤ count 3))).caseTag? s₅ = some 1 := by
    rw [boolVal_tag, hc3] <;> rfl
  refine wp_cases hd₅ ht rfl ?_
  refine wp_let_lit (.natImmediate h5) ?_
  refine wp_let_fap (v := boolVal (decide (count 3 < 5)))
    (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
    (hprim _ _ _ _ _ (natDecLt_contract (NatRep.grow (by sx_grow) hrep) (NatRep.small h5))) ?_
  exact wp_return (by sx_read) ⟨by rw [hc3] <;> rfl, by sx_grow, hi⟩

/-- The compiled `rootSubOneAddOne._redArg`: the MPZ literal `2 ^ 64`, `addOne`, `subOne`, and
`Nat.decEq` against the literal. -/
theorem step_redArgSubOneAddOne {P : List (Decl .impure)} (hA : declNames P ``addOne)
    (hS : declNames P ``subOne) :
    Step specs P prim rankRel.rel rootSubOneAddOne.redArg.impure := by
  sx_redArg_entry rootSubOneAddOne.redArg.impure, subOne (addOne (2 ^ 64)) = 2 ^ 64
  obtain ⟨s₂, v, hl, hrep, hg₂, hi₂, -⟩ := natLiteral_contract (s := s₀) hinv 18446744073709551616
  refine wp_let_lit hl ?_
  obtain ⟨r₃, s₃, hc₃, hres₃, hg₃, hi₃, hr₃⟩ :=
    hreal ⟨``addOne, (18446744073709551616 : Nat)⟩ hA
      (levelRank_level (by show level ``addOne < level redArgSubOneAddOne; decide)) [v]
      (s₂.write (u 2) v) ⟨v, rfl, NatRep.grow (by sx_grow) hrep⟩ hi₂
  have hres₃' : NatRep s₃ (addOne 18446744073709551616) r₃ := hres₃
  refine wp_let_fap (s' := s₃) (v := r₃) (.cons (.fvar (by sx_read)) .nil) hc₃ ?_
  obtain ⟨r₄, s₄, hc₄, hres₄, hg₄, hi₄, hr₄⟩ :=
    hreal ⟨``subOne, addOne 18446744073709551616⟩ hS
      (levelRank_level (by show level ``subOne < level redArgSubOneAddOne; decide)) [r₃]
      (s₃.write (u 3) r₃) ⟨r₃, rfl, NatRep.grow (by sx_grow) hres₃'⟩ hi₃
  have hres₄' : NatRep s₄ (subOne (addOne 18446744073709551616)) r₄ := hres₄
  refine wp_let_fap (s' := s₄) (v := r₄) (.cons (.fvar (by sx_read)) .nil) hc₄ ?_
  refine wp_let_fap
    (v := boolVal (decide (subOne (addOne 18446744073709551616) = 18446744073709551616)))
    (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
    (hprim _ _ _ _ _ (natDecEq_contract (NatRep.grow (by sx_grow) hres₄')
      (NatRep.grow (by sx_grow) hrep))) ?_
  exact wp_return (by sx_read) ⟨rfl, by sx_grow, hi₄⟩

/-- The compiled root `rootCountBounds`: call its `_redArg` with an erased argument. -/
theorem step_rootCountBounds {P : List (Decl .impure)} (hP : declNames P redArgCountBounds) :
    Step specs P prim rankRel.rel rootCountBounds.impure := by
  sx_root_step rootCountBounds.impure, redArgCountBounds, hP,
    levelRank_level (by show level redArgCountBounds < level ``rootCountBounds; decide),
    2 ≤ count 3 ∧ count 3 < 5

/-- The compiled root `rootSubOneAddOne`: call its `_redArg` with an erased argument. -/
theorem step_rootSubOneAddOne {P : List (Decl .impure)} (hP : declNames P redArgSubOneAddOne) :
    Step specs P prim rankRel.rel rootSubOneAddOne.impure := by
  sx_root_step rootSubOneAddOne.impure, redArgSubOneAddOne, hP,
    levelRank_level (by show level redArgSubOneAddOne < level ``rootSubOneAddOne; decide),
    subOne (addOne (2 ^ 64)) = 2 ^ 64

/-! ## The checks -/

/-- The recorded program of the check `count 10 = 10`. -/
noncomputable def programCount10 : Program :=
  ⟨[count.impure, rootCount10.redArg.impure, rootCount10.impure], [``Nat.decEq, ``Nat.sub, ``Nat.add]⟩

/-- The guard accepts `programCount10`. -/
theorem programCount10_guard : Guard.check programCount10 = true := by decide

/-- The top-half certificate for `count 10 = 10`. -/
noncomputable def certificateCount10 : Certificate programCount10 rootCount10.impure (count 10 = 10) where
  check :=
    { guard := programCount10_guard
      root_mem := by simp [programCount10]
      root_sig := by exact ⟨rfl, rfl⟩
      S := specs
      root_spec := by rfl
      rank := rankRel.rel
      rank_wf := rankRel.wf
      steps := by
        have hP : declNames programCount10.decls ``count := List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
        have hR : declNames programCount10.decls redArgCount10 :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        intro d hd
        simp only [programCount10, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact step_count hP
        · exact step_redArgCount10 hP
        · exact step_rootCount10 hR }

/-- The recorded program of the check `count 0 = 0`. -/
noncomputable def programCount0 : Program :=
  ⟨[count.impure, rootCount0.redArg.impure, rootCount0.impure], [``Nat.decEq, ``Nat.sub, ``Nat.add]⟩

/-- The guard accepts `programCount0`. -/
theorem programCount0_guard : Guard.check programCount0 = true := by decide

/-- The top-half certificate for `count 0 = 0`. -/
noncomputable def certificateCount0 : Certificate programCount0 rootCount0.impure (count 0 = 0) where
  check :=
    { guard := programCount0_guard
      root_mem := by simp [programCount0]
      root_sig := by exact ⟨rfl, rfl⟩
      S := specs
      root_spec := by rfl
      rank := rankRel.rel
      rank_wf := rankRel.wf
      steps := by
        have hP : declNames programCount0.decls ``count := List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
        have hR : declNames programCount0.decls redArgCount0 :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        intro d hd
        simp only [programCount0, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact step_count hP
        · exact step_redArgCount0 hP
        · exact step_rootCount0 hR }

/-- The recorded program of the check `sumTo 100 = 5050`. -/
noncomputable def programSumTo100 : Program :=
  ⟨[sumTo.impure, rootSumTo100.redArg.impure, rootSumTo100.impure], [``Nat.decEq, ``Nat.sub, ``Nat.add]⟩

/-- The guard accepts `programSumTo100`. -/
theorem programSumTo100_guard : Guard.check programSumTo100 = true := by decide

/-- The top-half certificate for `sumTo 100 = 5050`. -/
noncomputable def certificateSumTo100 : Certificate programSumTo100 rootSumTo100.impure (sumTo 100 = 5050) where
  check :=
    { guard := programSumTo100_guard
      root_mem := by simp [programSumTo100]
      root_sig := by exact ⟨rfl, rfl⟩
      S := specs
      root_spec := by rfl
      rank := rankRel.rel
      rank_wf := rankRel.wf
      steps := by
        have hP : declNames programSumTo100.decls ``sumTo := List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
        have hR : declNames programSumTo100.decls redArgSumTo100 :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        intro d hd
        simp only [programSumTo100, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact step_sumTo hP
        · exact step_redArgSumTo100 hP
        · exact step_rootSumTo100 hR }

/-- The recorded program of the check `2 ≤ count 3 ∧ count 3 < 5`. -/
noncomputable def programCountBounds : Program :=
  ⟨[count.impure, rootCountBounds.redArg.impure, rootCountBounds.impure],
    [``Nat.decEq, ``Nat.sub, ``Nat.add, ``Nat.decLe, ``Nat.decLt]⟩

/-- The guard accepts `programCountBounds`. -/
theorem programCountBounds_guard : Guard.check programCountBounds = true := by decide

/-- The top-half certificate for `2 ≤ count 3 ∧ count 3 < 5`. -/
noncomputable def certificateCountBounds :
    Certificate programCountBounds rootCountBounds.impure (2 ≤ count 3 ∧ count 3 < 5) where
  check :=
    { guard := programCountBounds_guard
      root_mem := by simp [programCountBounds]
      root_sig := by exact ⟨rfl, rfl⟩
      S := specs
      root_spec := by rfl
      rank := rankRel.rel
      rank_wf := rankRel.wf
      steps := by
        have hP : declNames programCountBounds.decls ``count :=
          List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
        have hR : declNames programCountBounds.decls redArgCountBounds :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        intro d hd
        simp only [programCountBounds, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact step_count hP
        · exact step_redArgCountBounds hP
        · exact step_rootCountBounds hR }

/-- The recorded program of the check `subOne (addOne (2 ^ 64)) = 2 ^ 64`. -/
noncomputable def programSubOneAddOne : Program :=
  ⟨[addOne.impure, subOne.impure, rootSubOneAddOne.redArg.impure, rootSubOneAddOne.impure],
    [``Nat.add, ``Nat.sub, ``Nat.decEq]⟩

/-- The guard accepts `programSubOneAddOne`. -/
theorem programSubOneAddOne_guard : Guard.check programSubOneAddOne = true := by decide

/-- The top-half certificate for `subOne (addOne (2 ^ 64)) = 2 ^ 64`. -/
noncomputable def certificateSubOneAddOne :
    Certificate programSubOneAddOne rootSubOneAddOne.impure
      (subOne (addOne (2 ^ 64)) = 2 ^ 64) where
  check :=
    { guard := programSubOneAddOne_guard
      root_mem := by simp [programSubOneAddOne]
      root_sig := by exact ⟨rfl, rfl⟩
      S := specs
      root_spec := by rfl
      rank := rankRel.rel
      rank_wf := rankRel.wf
      steps := by
        have hA : declNames programSubOneAddOne.decls ``addOne :=
          List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
        have hS : declNames programSubOneAddOne.decls ``subOne :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        have hR : declNames programSubOneAddOne.decls redArgSubOneAddOne :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            rfl⟩
        intro d hd
        simp only [programSubOneAddOne, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact step_addOne
        · exact step_subOne
        · exact step_redArgSubOneAddOne hA hS
        · exact step_rootSubOneAddOne hR }

end CertiLean.Source.Corpus.ArithCheck

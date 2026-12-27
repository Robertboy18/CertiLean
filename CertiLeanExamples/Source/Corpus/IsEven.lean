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
# Top-half checks for `isEven 10` and `isEven 7`

The programs are the recorded compiled code of `CertiLean.Source.Corpus`: real Lean 4.37 compiler
output, under the RC-off pass configuration of `CertiLean.Source.DropRC`, recorded by
`#record_impure` (`isEven`, the root's `_redArg` and the root), with the externs `Nat.decEq` and
`Nat.sub`. For each certificate `C`, `C.topHalf` (`Model.Certificate.topHalf`) says that the
recorded root has a closed run in the source semantics that returns `boolVal (decide p)`; the
equational content is the `Step` proofs, the guard contributes structural well-formedness and
fragment membership only, and nothing here is about the emitted C; the statements of
`certificate10.topHalf` and `certificate7.topHalf` are examples in `CertiLeanTest.Source.HeapChanges`.
One family of specifications covers both checks, so the body of `isEven` is proved once
(`step_isEven`). Termination is checked at each compiled call: the rank is (level of the callee in
the compiled call graph, `Nat` argument). The results are `Model.Certificate`s, so the frame,
primitives and ABI are the pinned ones of `CertiLean.Source.Model`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

namespace CertiLean.Source.Corpus.IsEvenCheck

open CertiLean.Source CertiLean.Source.Model
open CertiLean renaming uniqFVarId → u

/-- The compiled name of `rootIsEven10._redArg`. -/
abbrev redArg10 : Name := `CertiLean.Source.Corpus.rootIsEven10._redArg
/-- The compiled name of `rootIsEven7._redArg`. -/
abbrev redArg7 : Name := `CertiLean.Source.Corpus.rootIsEven7._redArg

-- Compare name components by their bytes so public key types reduce in an importing module.
attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq in
/-- The specifications of both programs. -/
def spec (n : Name) : Spec rt :=
  if n = ``isEven then natBoolSpec isEven
  else if n = redArg10 then redArgSpec (isEven 10 = true)
  else if n = redArg7 then redArgSpec (isEven 7 = true)
  else if n = ``rootIsEven10 then rootSpec abi (isEven 10 = true)
  else rootSpec abi (isEven 7 = true)

/-- The specifications, with results independent of the state. -/
def specs : Specs frame where
  spec := spec
  res_grow n s s' b r _ h := by
    revert b
    by_cases h1 : n = ``isEven
    · subst h1; exact fun _ h => h
    by_cases h2 : n = redArg10
    · subst h2; exact fun _ h => h
    by_cases h3 : n = redArg7
    · subst h3; exact fun _ h => h
    by_cases h4 : n = ``rootIsEven10
    · subst h4; exact fun _ h => h
    rw [show spec n = rootSpec abi (isEven 7 = true) by simp [spec, h1, h2, h3, h4]]
    exact fun _ h => h

/-- Level of each declaration in the compiled call graph (callees lower). -/
def level (n : Name) : Nat :=
  if n = ``isEven then 0 else if n = redArg10 ∨ n = redArg7 then 1 else 2

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq in
/-- The source measure: the structural argument of `isEven`. -/
def measure : Key specs → Nat
  | ⟨n, a⟩ => if h : n = ``isEven then (cast (congrArg (fun m => (specs.spec m).A) h) a : Nat) else 0

/-- The rank: lexicographic on (level, measure). -/
abbrev rankRel : WellFoundedRelation (Key specs) := levelRank level measure

/-- The measure of an `isEven` key is its argument. -/
theorem measure_isEven (n : Nat) : measure ⟨``isEven, n⟩ = n := rfl

/-- `isEven` keys decrease with their argument. -/
theorem rank_isEven {m n : Nat} (h : m < n) : rankRel.rel ⟨``isEven, m⟩ ⟨``isEven, n⟩ := by
  show Prod.Lex _ _ (level ``isEven, measure ⟨``isEven, m⟩) (level ``isEven, measure ⟨``isEven, n⟩)
  rw [measure_isEven, measure_isEven]
  exact Prod.Lex.right _ h

/-! ## The bodies -/

/-- The compiled body of `isEven`, in every program that contains it. -/
theorem step_isEven {P : List (Decl .impure)} (hP : declNames P ``isEven) :
    Step specs P prim rankRel.rel isEven.impure := by
  sx_nat_entry [isEven.impure], r = boolVal (isEven n)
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
  by_cases hn : n = 0
  · subst hn
    refine wp_cases hd₃ (boolVal_tag _ s₃) rfl ?_
    exact wp_return hd₃ ⟨rfl, g₀₃, hinv⟩
  · have ht : (boolVal (decide (n = 0))).caseTag? s₃ = some 0 := by simp [boolVal_tag, hn]
    refine wp_cases hd₃ ht rfl ?_
    let s₄ := s₃.write (u 4) (.tagged 1)
    have g₀₄ : Grow s₀ s₄ := Grow.trans g₀₃ (Grow.write _ _ _)
    have hv₄ : NatRep s₄ n v := NatRep.grow (Grow.trans (Grow.write _ _ _) g₀₄) hv
    refine wp_let_lit (.natImmediate hn1) ?_
    obtain ⟨r₅, s₅, hc₅, hrep₅, hg₅, hi₅, hr₅⟩ :=
      natSub_contract (s := s₄) hinv hv₄ (NatRep.small hn1)
    refine wp_let_fap (s' := s₅) (v := r₅)
      (.cons (.fvar (by sx_read))
        (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₅) ?_
    let s₅' := s₅.write (u 5) r₅
    have hi₅' : Inv s₅' := hi₅
    obtain ⟨r₆, s₆, hc₆, hres₆, hg₆, hi₆, hr₆⟩ :=
      hreal ⟨``isEven, n - 1⟩ hP (rank_isEven (by omega))
        [r₅] s₅' ⟨r₅, rfl, NatRep.grow (Grow.write _ _ _) hrep₅⟩ hi₅'
    have hres₆' : r₆ = boolVal (isEven (n - 1)) := hres₆
    refine wp_let_fap (s' := s₆) (v := r₆)
      (.cons (.fvar (by sx_read)) .nil) hc₆ ?_
    let s₆' := s₆.write (u 6) r₆
    have g₀₆ : Grow s₀ s₆' :=
      Grow.trans (Grow.trans (Grow.trans (Grow.trans g₀₄ hg₅) (Grow.write _ _ _)) hg₆)
        (Grow.write _ _ _)
    have hd₆ : s₆'.read (u 6) = some r₆ := by sx_read
    have heq : isEven n = !isEven (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [isEven]
    cases hb : isEven (n - 1)
    · have ht₆ : r₆.caseTag? s₆' = some 0 := by rw [hres₆', hb]; rfl
      refine wp_cases hd₆ ht₆ rfl ?_
      refine wp_let_lit .uint8 ?_
      exact wp_return (by sx_read)
        ⟨by rw [heq, hb]; rfl, Grow.trans g₀₆ (Grow.write _ _ _), hi₆⟩
    · have ht₆ : r₆.caseTag? s₆' = some 1 := by rw [hres₆', hb]; rfl
      refine wp_cases hd₆ ht₆ rfl ?_
      have hd₃' : s₆'.read (u 3) = some (boolVal (decide (n = 0))) := by sx_read
      exact wp_return hd₃' ⟨by rw [heq, hb, decide_eq_false hn]; rfl, g₀₆, hi₆⟩

/-- The compiled `rootIsEven10._redArg`: call `isEven` on the literal `10` and return the result. -/
theorem step_redArg10 {P : List (Decl .impure)} (hP : declNames P ``isEven) :
    Step specs P prim rankRel.rel rootIsEven10.redArg.impure := by
  sx_redArg_entry rootIsEven10.redArg.impure, isEven 10 = true
  let s₂ := s₀.write (u 2) (.tagged 10)
  have hm : (10 : Nat) < bound := by decide
  refine wp_let_lit (.natImmediate hm) ?_
  obtain ⟨r, s₃, hc, hres, hg, hi, -⟩ :=
    hreal ⟨``isEven, (10 : Nat)⟩ hP
      (levelRank_level (by show level ``isEven < level redArg10; decide)) [.tagged 10] s₂
      ⟨.tagged 10, rfl, NatRep.small hm⟩ hinv
  have hres' : r = boolVal (isEven 10) := hres
  refine wp_let_fap (s' := s₃) (v := r)
    (.cons (.fvar (by sx_read)) .nil) hc ?_
  exact wp_return (by sx_read)
    ⟨by rw [hres']; cases isEven 10 <;> rfl,
      Grow.trans (Grow.trans (Grow.write _ _ _) hg) (Grow.write _ _ _), hi⟩

/-- The compiled root `rootIsEven10`: call its `_redArg` with an erased argument. -/
theorem step_root10 {P : List (Decl .impure)} (hP : declNames P redArg10) :
    Step specs P prim rankRel.rel rootIsEven10.impure := by
  sx_root_step rootIsEven10.impure, redArg10, hP,
    levelRank_level (by show level redArg10 < level ``rootIsEven10; decide), isEven 10 = true

/-- The compiled `rootIsEven7._redArg`: call `isEven` on the literal `7` and return the result. -/
theorem step_redArg7 {P : List (Decl .impure)} (hP : declNames P ``isEven) :
    Step specs P prim rankRel.rel rootIsEven7.redArg.impure := by
  sx_redArg_entry rootIsEven7.redArg.impure, isEven 7 = true
  let s₂ := s₀.write (u 2) (.tagged 7)
  have hm : (7 : Nat) < bound := by decide
  refine wp_let_lit (.natImmediate hm) ?_
  obtain ⟨r, s₃, hc, hres, hg, hi, -⟩ :=
    hreal ⟨``isEven, (7 : Nat)⟩ hP
      (levelRank_level (by show level ``isEven < level redArg7; decide)) [.tagged 7] s₂
      ⟨.tagged 7, rfl, NatRep.small hm⟩ hinv
  have hres' : r = boolVal (isEven 7) := hres
  refine wp_let_fap (s' := s₃) (v := r)
    (.cons (.fvar (by sx_read)) .nil) hc ?_
  exact wp_return (by sx_read)
    ⟨by rw [hres']; cases isEven 7 <;> rfl,
      Grow.trans (Grow.trans (Grow.write _ _ _) hg) (Grow.write _ _ _), hi⟩

/-- The compiled root `rootIsEven7`: call its `_redArg` with an erased argument. -/
theorem step_root7 {P : List (Decl .impure)} (hP : declNames P redArg7) :
    Step specs P prim rankRel.rel rootIsEven7.impure := by
  sx_root_step rootIsEven7.impure, redArg7, hP,
    levelRank_level (by show level redArg7 < level ``rootIsEven7; decide), isEven 7 = true

/-! ## The checks -/

/-- The recorded program of the check `isEven 10 = true`. -/
noncomputable def program10 : Program :=
  ⟨[isEven.impure, rootIsEven10.redArg.impure, rootIsEven10.impure], [``Nat.decEq, ``Nat.sub]⟩

/-- The recorded program of the check `isEven 7 = true`. -/
noncomputable def program7 : Program :=
  ⟨[isEven.impure, rootIsEven7.redArg.impure, rootIsEven7.impure], [``Nat.decEq, ``Nat.sub]⟩

/-- The guard accepts `program10`. -/
theorem program10_guard : Guard.check program10 = true := by decide

/-- The guard accepts `program7`. -/
theorem program7_guard : Guard.check program7 = true := by decide

/-- The top-half certificate for `isEven 10 = true`. -/
noncomputable def certificate10 : Certificate program10 rootIsEven10.impure (isEven 10 = true) where
  check :=
    { guard := program10_guard
      root_mem := by simp [program10]
      root_sig := by exact ⟨rfl, rfl⟩
      S := specs
      root_spec := by rfl
      rank := rankRel.rel
      rank_wf := rankRel.wf
      steps := by
        have hP : declNames program10.decls ``isEven := List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
        have hR : declNames program10.decls redArg10 :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        intro d hd
        simp only [program10, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact step_isEven hP
        · exact step_redArg10 hP
        · exact step_root10 hR }

/-- The top-half certificate for `isEven 7 = true` (a false proposition). -/
noncomputable def certificate7 : Certificate program7 rootIsEven7.impure (isEven 7 = true) where
  check :=
    { guard := program7_guard
      root_mem := by simp [program7]
      root_sig := by exact ⟨rfl, rfl⟩
      S := specs
      root_spec := by rfl
      rank := rankRel.rel
      rank_wf := rankRel.wf
      steps := by
        have hP : declNames program7.decls ``isEven := List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
        have hR : declNames program7.decls redArg7 :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        intro d hd
        simp only [program7, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact step_isEven hP
        · exact step_redArg7 hP
        · exact step_root7 hR }

end CertiLean.Source.Corpus.IsEvenCheck

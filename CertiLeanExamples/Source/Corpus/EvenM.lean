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
# Top-half check for `evenM 7 = false`: mutual recursion

The program is the recorded compiled code of `CertiLean.Source.Corpus`: real Lean 4.37
compiler output, under the RC-off pass configuration of `CertiLean.Source.DropRC`, recorded by
`#record_impure` (the mutually recursive `evenM` and `oddM`, the root's `_redArg` and the root),
with the externs `Nat.decEq` and `Nat.sub`. The two bodies are proved separately against one
family of specifications; every edge of the cycle `evenM → oddM → evenM` decreases the `Nat`
argument, so the rank is (level in the compiled call graph, `Nat` argument) with `evenM` and
`oddM` on the same level.

`certificateEvenM7.topHalf` (`Model.Certificate.topHalf`) says that the recorded root has a closed
run in the source semantics that returns `boolVal (decide (evenM 7 = false))`; the equational
content is the `Step` proofs, the guard contributes structural well-formedness and fragment
membership only, and nothing here is about the emitted C. `certificateEvenM7` is a
`Model.Certificate`, with the pinned frame, primitives and ABI of `CertiLean.Source.Model`; the
statement of `certificateEvenM7.topHalf` is an example in `CertiLeanTest.Source.HeapChanges`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

namespace CertiLean.Source.Corpus.EvenMCheck

open CertiLean.Source CertiLean.Source.Model
open CertiLean renaming uniqFVarId → u

/-- The compiled name of `rootEvenM7._redArg`. -/
abbrev redArgEvenM7 : Name := `CertiLean.Source.Corpus.rootEvenM7._redArg

-- Compare name components by their bytes so public key types reduce in an importing module.
attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq in
/-- The specifications of the program. -/
def spec (n : Name) : Spec rt :=
  if n = ``evenM then natBoolSpec evenM
  else if n = ``oddM then natBoolSpec oddM
  else if n = redArgEvenM7 then redArgSpec (evenM 7 = false)
  else rootSpec abi (evenM 7 = false)

/-- The specifications, with results independent of the state. -/
def specs : Specs frame where
  spec := spec
  res_grow n s s' b r _ h := by
    revert b
    by_cases h1 : n = ``evenM
    · subst h1; exact fun _ h => h
    by_cases h2 : n = ``oddM
    · subst h2; exact fun _ h => h
    by_cases h3 : n = redArgEvenM7
    · subst h3; exact fun _ h => h
    rw [show spec n = rootSpec abi (evenM 7 = false) by simp [spec, h1, h2, h3]]
    exact fun _ h => h

/-- Level of each declaration in the compiled call graph (callees lower; `evenM` and `oddM`
share a level). -/
def level (n : Name) : Nat :=
  if n = ``evenM ∨ n = ``oddM then 0 else if n = redArgEvenM7 then 1 else 2

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq in
/-- The source measure: the structural argument of `evenM` and `oddM`. -/
def measure : Key specs → Nat
  | ⟨n, a⟩ =>
    if h : n = ``evenM then (cast (congrArg (fun m => (specs.spec m).A) h) a : Nat)
    else if h' : n = ``oddM then (cast (congrArg (fun m => (specs.spec m).A) h') a : Nat)
    else 0

/-- The rank: lexicographic on (level, measure). -/
abbrev rankRel : WellFoundedRelation (Key specs) := levelRank level measure

/-- The measure of an `evenM` key is its argument. -/
theorem measure_evenM (n : Nat) : measure ⟨``evenM, n⟩ = n := rfl

/-- The measure of an `oddM` key is its argument. -/
theorem measure_oddM (n : Nat) : measure ⟨``oddM, n⟩ = n := rfl

/-- The call `evenM n → oddM m` decreases when `m < n`. -/
theorem rank_oddM {m n : Nat} (h : m < n) : rankRel.rel ⟨``oddM, m⟩ ⟨``evenM, n⟩ := by
  show Prod.Lex _ _ (level ``oddM, measure ⟨``oddM, m⟩) (level ``evenM, measure ⟨``evenM, n⟩)
  rw [measure_oddM, measure_evenM, show level ``oddM = 0 by decide,
    show level ``evenM = 0 by decide]
  exact Prod.Lex.right _ h

/-- The call `oddM n → evenM m` decreases when `m < n`. -/
theorem rank_evenM {m n : Nat} (h : m < n) : rankRel.rel ⟨``evenM, m⟩ ⟨``oddM, n⟩ := by
  show Prod.Lex _ _ (level ``evenM, measure ⟨``evenM, m⟩) (level ``oddM, measure ⟨``oddM, n⟩)
  rw [measure_oddM, measure_evenM, show level ``oddM = 0 by decide,
    show level ``evenM = 0 by decide]
  exact Prod.Lex.right _ h

/-! ## The bodies -/

/-- The compiled body of `evenM`, in every program that contains `oddM`. -/
theorem step_evenM {P : List (Decl .impure)} (hP : declNames P ``oddM) :
    Step specs P prim rankRel.rel evenM.impure := by
  sx_nat_entry [evenM.impure], r = boolVal (evenM n)
  have hn0 : (0 : Nat) < bound := by decide
  have hn1 : (1 : Nat) < bound := by decide
  let s₃ := (s₀.write (u 2) (.tagged 0)).write (u 3) (boolVal (decide (n = 0)))
  refine wp_let_lit (.natImmediate hn0) ?_
  refine wp_let_fap (v := boolVal (decide (n = 0)))
    (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
    (hprim _ _ _ _ _ (natDecEq_contract (NatRep.grow (by sx_grow) hv) (NatRep.small hn0))) ?_
  have hd₃ : s₃.read (u 3) = some (boolVal (decide (n = 0))) := by sx_read
  by_cases hn : n = 0
  · subst hn
    refine wp_cases hd₃ (boolVal_tag _ s₃) rfl ?_
    exact wp_return hd₃ ⟨by simp [evenM] <;> rfl, by sx_grow, hinv⟩
  · have ht : (boolVal (decide (n = 0))).caseTag? s₃ = some 0 := by simp [boolVal_tag, hn]
    refine wp_cases hd₃ ht rfl ?_
    refine wp_let_lit (.natImmediate hn1) ?_
    obtain ⟨r₅, s₅, hc₅, hrep₅, hg₅, hi₅, -⟩ :=
      natSub_contract (s := s₃.write (u 4) (.tagged 1)) hinv (NatRep.grow (by sx_grow) hv)
        (NatRep.small hn1)
    refine wp_let_fap (s' := s₅) (v := r₅)
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₅) ?_
    obtain ⟨r₆, s₆, hc₆, hres₆, hg₆, hi₆, -⟩ :=
      hreal ⟨``oddM, n - 1⟩ hP (rank_oddM (by omega))
        [r₅] (s₅.write (u 5) r₅) ⟨r₅, rfl, NatRep.grow (Grow.write _ _ _) hrep₅⟩ hi₅
    have hres₆' : r₆ = boolVal (oddM (n - 1)) := hres₆
    refine wp_let_fap (s' := s₆) (v := r₆) (.cons (.fvar (by sx_read)) .nil) hc₆ ?_
    have heq : evenM n = oddM (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [evenM]
    exact wp_return (by sx_read) ⟨by rw [hres₆', heq], by sx_grow, hi₆⟩

/-- The compiled body of `oddM`, in every program that contains `evenM`. -/
theorem step_oddM {P : List (Decl .impure)} (hP : declNames P ``evenM) :
    Step specs P prim rankRel.rel oddM.impure := by
  sx_nat_entry [oddM.impure], r = boolVal (oddM n)
  have hn0 : (0 : Nat) < bound := by decide
  have hn1 : (1 : Nat) < bound := by decide
  let s₃ := (s₀.write (u 2) (.tagged 0)).write (u 3) (boolVal (decide (n = 0)))
  refine wp_let_lit (.natImmediate hn0) ?_
  refine wp_let_fap (v := boolVal (decide (n = 0)))
    (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
    (hprim _ _ _ _ _ (natDecEq_contract (NatRep.grow (by sx_grow) hv) (NatRep.small hn0))) ?_
  have hd₃ : s₃.read (u 3) = some (boolVal (decide (n = 0))) := by sx_read
  by_cases hn : n = 0
  · subst hn
    refine wp_cases hd₃ (boolVal_tag _ s₃) rfl ?_
    refine wp_let_lit .uint8 ?_
    exact wp_return (by sx_read) ⟨by rw [show oddM 0 = false by simp [oddM]] <;> rfl, by sx_grow,
      hinv⟩
  · have ht : (boolVal (decide (n = 0))).caseTag? s₃ = some 0 := by simp [boolVal_tag, hn]
    refine wp_cases hd₃ ht rfl ?_
    refine wp_let_lit (.natImmediate hn1) ?_
    obtain ⟨r₆, s₆, hc₆, hrep₆, hg₆, hi₆, -⟩ :=
      natSub_contract (s := s₃.write (u 5) (.tagged 1)) hinv (NatRep.grow (by sx_grow) hv)
        (NatRep.small hn1)
    refine wp_let_fap (s' := s₆) (v := r₆)
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₆) ?_
    obtain ⟨r₇, s₇, hc₇, hres₇, hg₇, hi₇, -⟩ :=
      hreal ⟨``evenM, n - 1⟩ hP (rank_evenM (by omega))
        [r₆] (s₆.write (u 6) r₆) ⟨r₆, rfl, NatRep.grow (Grow.write _ _ _) hrep₆⟩ hi₆
    have hres₇' : r₇ = boolVal (evenM (n - 1)) := hres₇
    refine wp_let_fap (s' := s₇) (v := r₇) (.cons (.fvar (by sx_read)) .nil) hc₇ ?_
    have heq : oddM n = evenM (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [oddM]
    exact wp_return (by sx_read) ⟨by rw [hres₇', heq], by sx_grow, hi₇⟩

/-- The compiled `rootEvenM7._redArg`: call `evenM` on the literal `7` and negate the result by
a `cases` on it. -/
theorem step_redArgEvenM7 {P : List (Decl .impure)} (hP : declNames P ``evenM) :
    Step specs P prim rankRel.rel rootEvenM7.redArg.impure := by
  sx_redArg_entry rootEvenM7.redArg.impure, evenM 7 = false
  have hm : (7 : Nat) < bound := by decide
  have h7 : evenM 7 = false := by decide
  refine wp_let_lit (.natImmediate hm) ?_
  obtain ⟨r, s₃, hc, hres, hg, hi, hr⟩ :=
    hreal ⟨``evenM, (7 : Nat)⟩ hP
      (levelRank_level (by show level ``evenM < level redArgEvenM7; decide))
      [.tagged 7] (s₀.write (u 2) (.tagged 7)) ⟨.tagged 7, rfl, NatRep.small hm⟩ hinv
  have hres' : r = boolVal (evenM 7) := hres
  rw [h7] at hres'
  subst hres'
  refine wp_let_fap (s' := s₃) (.cons (.fvar (by sx_read)) .nil) hc ?_
  refine wp_cases (v := boolVal false) (by sx_read)
    (boolVal_tag false (s₃.write (u 3) (boolVal false))) rfl ?_
  refine wp_let_lit .uint8 ?_
  exact wp_return (by sx_read) ⟨by rw [h7] <;> rfl, by sx_grow, hi⟩

/-- The compiled root `rootEvenM7`: call its `_redArg` with an erased argument. -/
theorem step_rootEvenM7 {P : List (Decl .impure)} (hP : declNames P redArgEvenM7) :
    Step specs P prim rankRel.rel rootEvenM7.impure := by
  sx_root_step rootEvenM7.impure, redArgEvenM7, hP,
    levelRank_level (by show level redArgEvenM7 < level ``rootEvenM7; decide), evenM 7 = false

/-! ## The check -/

/-- The recorded program of the check `evenM 7 = false`. -/
noncomputable def programEvenM7 : Program :=
  ⟨[evenM.impure, oddM.impure, rootEvenM7.redArg.impure, rootEvenM7.impure],
    [``Nat.decEq, ``Nat.sub]⟩

/-- The guard accepts `programEvenM7`. -/
theorem programEvenM7_guard : Guard.check programEvenM7 = true := by decide

/-- The top-half certificate for `evenM 7 = false`. -/
noncomputable def certificateEvenM7 :
    Certificate programEvenM7 rootEvenM7.impure (evenM 7 = false) where
  check :=
    { guard := programEvenM7_guard
      root_mem := by simp [programEvenM7]
      root_sig := by exact ⟨rfl, rfl⟩
      S := specs
      root_spec := by rfl
      rank := rankRel.rel
      rank_wf := rankRel.wf
      steps := by
        have hE : declNames programEvenM7.decls ``evenM :=
          List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
        have hO : declNames programEvenM7.decls ``oddM :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        have hR : declNames programEvenM7.decls redArgEvenM7 :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            rfl⟩
        intro d hd
        simp only [programEvenM7, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact step_evenM hO
        · exact step_oddM hE
        · exact step_redArgEvenM7 hE
        · exact step_rootEvenM7 hR }

end CertiLean.Source.Corpus.EvenMCheck

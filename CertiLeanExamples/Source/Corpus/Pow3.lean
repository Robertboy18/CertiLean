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
# Top-half check for `pow3 5 = 243`

The program is the recorded compiled code of `CertiLean.Source.Corpus`: real Lean 4.37
compiler output, under the RC-off pass configuration of `CertiLean.Source.DropRC`, recorded by
`#record_impure` (`pow3`, the root's `_redArg` and the root). The externs are `Nat.decEq`,
`Nat.sub`, `UInt32.mul` and `UInt32.decEq`: `pow3` recurses on a represented `Nat` and returns an
unboxed `UInt32` scalar. The rank is (level of the callee in the compiled call graph, `Nat`
argument).

`certificatePow3.topHalf` (`Model.Certificate.topHalf`) says that the recorded root has a closed run
in the source semantics that returns `boolVal (decide (pow3 5 = 243))`; the equational content is
the `Step` proofs, the guard contributes structural well-formedness and fragment membership only,
and nothing here is about the emitted C. `certificatePow3` is a `Model.Certificate`, with the pinned
frame, primitives and ABI of `CertiLean.Source.Model`; the statement of `certificatePow3.topHalf`
is an example in `CertiLeanTest.Source.HeapChanges`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean CertiLean.Runtime

namespace CertiLean.Source.Corpus.Pow3Check

open CertiLean.Source CertiLean.Source.Model
open CertiLean renaming uniqFVarId → u

/-- The compiled name of `rootPow3._redArg`. -/
abbrev redArgPow3 : Name := `CertiLean.Source.Corpus.rootPow3._redArg

/-- `pow3`: a represented `Nat` argument, the unboxed `UInt32` result. -/
def pow3Spec : Spec rt where
  A := Nat
  B := UInt32
  meaning := pow3
  args s n vs := ∃ v, vs = [v] ∧ NatRep s n v
  res _ b r := r = .scalar (.uint32 b)

-- Compare name components by their bytes so public key types reduce in an importing module.
attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq in
/-- The specifications of the program. -/
def spec (n : Name) : Spec rt :=
  if n = ``pow3 then pow3Spec
  else if n = redArgPow3 then redArgSpec (pow3 5 = 243)
  else rootSpec abi (pow3 5 = 243)

/-- The specifications, with results independent of the state. -/
def specs : Specs frame where
  spec := spec
  res_grow n s s' b r _ h := by
    revert b
    by_cases h1 : n = ``pow3
    · subst h1; exact fun _ h => h
    by_cases h2 : n = redArgPow3
    · subst h2; exact fun _ h => h
    rw [show spec n = rootSpec abi (pow3 5 = 243) by simp [spec, h1, h2]]
    exact fun _ h => h

/-- Level of each declaration in the compiled call graph (callees lower). -/
def level (n : Name) : Nat :=
  if n = ``pow3 then 0 else if n = redArgPow3 then 1 else 2

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq in
/-- The source measure: the structural argument of `pow3`. -/
def measure : Key specs → Nat
  | ⟨n, a⟩ => if h : n = ``pow3 then (cast (congrArg (fun m => (specs.spec m).A) h) a : Nat) else 0

/-- The rank: lexicographic on (level, measure). -/
abbrev rankRel : WellFoundedRelation (Key specs) := levelRank level measure

/-- `pow3` keys decrease with their argument. -/
theorem rank_pow3 {m n : Nat} (h : m < n) : rankRel.rel ⟨``pow3, m⟩ ⟨``pow3, n⟩ :=
  levelRank_measure rfl h

/-! ## The bodies -/

/-- The compiled body of `pow3`, in every program that contains it. -/
theorem step_pow3 {P : List (Decl .impure)} (hP : declNames P ``pow3) :
    Step specs P prim rankRel.rel pow3.impure := by
  sx_nat_entry [pow3.impure], r = .scalar (.uint32 (pow3 n))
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
    refine wp_let_lit .uint32 ?_
    exact wp_return (by sx_read) ⟨rfl, by sx_grow, hinv⟩
  · have ht : (boolVal (decide (n = 0))).caseTag? s₃ = some 0 := by simp [boolVal_tag, hn]
    refine wp_cases hd₃ ht rfl ?_
    refine wp_let_lit (.natImmediate hn1) ?_
    obtain ⟨r₆, s₆, hc₆, hrep₆, hg₆, hi₆, -⟩ :=
      natSub_contract (s := s₃.write (u 5) (.tagged 1)) hinv (NatRep.grow (by sx_grow) hv)
        (NatRep.small hn1)
    refine wp_let_fap (s' := s₆) (v := r₆)
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil)) (hprim _ _ _ _ _ hc₆) ?_
    refine wp_let_lit .uint32 ?_
    let s₇ := (s₆.write (u 6) r₆).write (u 7) (Value.scalar (.uint32 3))
    obtain ⟨r₈, s₈, hc₈, hres₈, hg₈, hi₈, hr₈⟩ :=
      hreal ⟨``pow3, n - 1⟩ hP (rank_pow3 (by omega))
        [r₆] s₇ ⟨r₆, rfl, NatRep.grow (by sx_grow) hrep₆⟩ hi₆
    have hres₈' : r₈ = Value.scalar (.uint32 (pow3 (n - 1))) := hres₈
    subst hres₈'
    refine wp_let_fap (s' := s₈) (.cons (.fvar (by sx_read)) .nil) hc₈ ?_
    refine wp_let_fap (v := Value.scalar (.uint32 (3 * pow3 (n - 1))))
      (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
      (hprim _ _ _ _ _ (.row rfl)) ?_
    have heq : pow3 n = 3 * pow3 (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [pow3]
    exact wp_return (by sx_read) ⟨by rw [heq], by sx_grow, hi₈⟩

/-- The compiled `rootPow3._redArg`: call `pow3` on the literal `5` and compare with the `UInt32`
literal `243`. -/
theorem step_redArgPow3 {P : List (Decl .impure)} (hP : declNames P ``pow3) :
    Step specs P prim rankRel.rel rootPow3.redArg.impure := by
  sx_redArg_entry rootPow3.redArg.impure, pow3 5 = 243
  have hm : (5 : Nat) < bound := by decide
  refine wp_let_lit (.natImmediate hm) ?_
  obtain ⟨r, s₃, hc, hres, hg, hi, hr⟩ :=
    hreal ⟨``pow3, (5 : Nat)⟩ hP (levelRank_level (by show level ``pow3 < level redArgPow3; decide))
      [.tagged 5] (s₀.write (u 2) (.tagged 5)) ⟨.tagged 5, rfl, NatRep.small hm⟩ hinv
  have hres' : r = Value.scalar (.uint32 (pow3 5)) := hres
  subst hres'
  refine wp_let_fap (s' := s₃) (.cons (.fvar (by sx_read)) .nil) hc ?_
  refine wp_let_lit .uint32 ?_
  refine wp_let_fap (.cons (.fvar (by sx_read)) (.cons (.fvar (by sx_read)) .nil))
    (hprim _ _ _ _ _ (.row rfl)) ?_
  exact wp_return (by sx_read) ⟨rfl, by sx_grow, hi⟩

/-- The compiled root `rootPow3`: call its `_redArg` with an erased argument. -/
theorem step_rootPow3 {P : List (Decl .impure)} (hP : declNames P redArgPow3) :
    Step specs P prim rankRel.rel rootPow3.impure := by
  sx_root_step rootPow3.impure, redArgPow3, hP,
    levelRank_level (by show level redArgPow3 < level ``rootPow3; decide), pow3 5 = 243

/-! ## The check -/

/-- The recorded program of the check `pow3 5 = 243`. -/
noncomputable def programPow3 : Program :=
  ⟨[pow3.impure, rootPow3.redArg.impure, rootPow3.impure],
    [``Nat.decEq, ``Nat.sub, ``UInt32.mul, ``UInt32.decEq]⟩

/-- The guard accepts `programPow3`. -/
theorem programPow3_guard : Guard.check programPow3 = true := by decide

/-- The top-half certificate for `pow3 5 = 243`. -/
noncomputable def certificatePow3 : Certificate programPow3 rootPow3.impure (pow3 5 = 243) where
  check :=
    { guard := programPow3_guard
      root_mem := by simp [programPow3]
      root_sig := by exact ⟨rfl, rfl⟩
      S := specs
      root_spec := by rfl
      rank := rankRel.rel
      rank_wf := rankRel.wf
      steps := by
        have hP : declNames programPow3.decls ``pow3 := List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
        have hR : declNames programPow3.decls redArgPow3 :=
          List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
        intro d hd
        simp only [programPow3, List.mem_cons, List.mem_nil_iff, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact step_pow3 hP
        · exact step_redArgPow3 hP
        · exact step_rootPow3 hR }

end CertiLean.Source.Corpus.Pow3Check

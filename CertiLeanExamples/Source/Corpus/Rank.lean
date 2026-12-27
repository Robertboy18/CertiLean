/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Interface

/-!
# The rank of the corpus checks

Each check of `CertiLean.Source.Corpus.*` ranks the keys of its program by the level of the
name in the compiled call graph (callees lower) and then by a measure of the key (the structural
argument of a recursive declaration): `levelRank level measure`. A call to a lower level
decreases (`levelRank_level`), and so does a call at the same level with a smaller measure
(`levelRank_measure`).
-/

@[expose] public section

open Lean

namespace CertiLean.Source.Corpus

variable {rt : RuntimeModel} {F : Frame rt} {S : Specs F}

/-- The rank of keys lexicographic on the level of the name and the measure of the key. -/
abbrev levelRank (level : Name → Nat) (measure : Key S → Nat) : WellFoundedRelation (Key S) :=
  invImage (fun k => (level k.1, measure k)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)

/-- Keys decrease with the level. -/
theorem levelRank_level {level : Name → Nat} {measure : Key S → Nat} {k k' : Key S}
    (h : level k.1 < level k'.1) : (levelRank level measure).rel k k' :=
  Prod.Lex.left _ _ h

/-- Keys of the same level decrease with the measure. -/
theorem levelRank_measure {level : Name → Nat} {measure : Key S → Nat} {k k' : Key S}
    (hl : level k.1 = level k'.1) (h : measure k < measure k') :
    (levelRank level measure).rel k k' :=
  show Prod.Lex _ _ (level k.1, measure k) (level k'.1, measure k') from hl ▸ Prod.Lex.right _ h

end CertiLean.Source.Corpus

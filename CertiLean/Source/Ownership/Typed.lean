/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Check

import all Lean.Compiler.LCNF.Basic

/-!
# Typing facts of impure code that the ownership checker does not check

`LetTyped decl`: a constructor `let` has as many arguments as the constructor has fields, and an
object projection `let` has a reference type (`refType`). Both are facts of well-formed LCNF that
the checker does not test; carrying the value invariant of the checker state across a constructor
or an object projection needs them.

`LetsHold P code`: a predicate `P` holds for every `let` of `code`, through join point bodies and
every alternative of `cases` (mutual structural recursion over `Code`, `FunDecl`, `Cases` and the
alternatives).

`CodeTyped code` is `LetsHold LetTyped code`: every `let` of `code` is typed; `CodeTyped.cases`
is `LetsHold.cases` for it.

`LetsHold.cases`: `LetsHold P (.cases cs)` gives `LetsHold P` of the code of every alternative;
`LetsHold.ofCases` (with `AltListLetsHold.of_mem`) is the converse.
-/

@[expose] public section

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF

/-- The typing facts of a `let` that the `Tracks` lift needs and the checker does not check:
a constructor has as many arguments as fields, and an object projection has a reference type. -/
def LetTyped (decl : LetDecl .impure) : Prop :=
  (∀ info args, decl.value = .ctor info args → args.size = info.size) ∧
    ∀ i y h, decl.value = .oproj i y h → (refType decl.type).isSome = true

variable {P : LetDecl .impure → Prop}

mutual
/-- `LetsHold P code`: `P` holds for every `let` of `code`, through join point bodies and the
alternatives of `cases`; a local function declaration `fun` is not entered and counts as holding. -/
def LetsHold (P : LetDecl .impure → Prop) : Code .impure → Prop
  | .let d k => P d ∧ LetsHold P k
  | .fun _ _ _ => True
  | .jp d k => FunLetsHold P d ∧ LetsHold P k
  | .jmp _ _ => True
  | .cases cs => CasesLetsHold P cs
  | .return _ => True
  | .unreach _ => True
  | .oset _ _ _ k _ => LetsHold P k
  | .uset _ _ _ k _ => LetsHold P k
  | .sset _ _ _ _ _ k _ => LetsHold P k
  | .setTag _ _ k _ => LetsHold P k
  | .inc _ _ _ _ k _ => LetsHold P k
  | .dec _ _ _ _ _ k _ => LetsHold P k
  | .del _ k _ => LetsHold P k
  termination_by structural c => c
/-- `LetsHold P` of the body of a join point. -/
def FunLetsHold (P : LetDecl .impure → Prop) : FunDecl .impure → Prop
  | .mk _ _ _ _ b => LetsHold P b
  termination_by structural d => d
/-- `LetsHold P` of every alternative of a `cases`. -/
def CasesLetsHold (P : LetDecl .impure → Prop) : Cases .impure → Prop
  | .mk _ _ _ alts => AltsLetsHold P alts
  termination_by structural cs => cs
/-- `LetsHold P` of every alternative in an array. -/
def AltsLetsHold (P : LetDecl .impure → Prop) : Array (Alt .impure) → Prop
  | ⟨alts⟩ => AltListLetsHold P alts
  termination_by structural alts => alts
/-- `LetsHold P` of every alternative in a list. -/
def AltListLetsHold (P : LetDecl .impure → Prop) : List (Alt .impure) → Prop
  | [] => True
  | a :: alts => AltLetsHold P a ∧ AltListLetsHold P alts
  termination_by structural alts => alts
/-- `LetsHold P` of the code of an alternative. -/
def AltLetsHold (P : LetDecl .impure → Prop) : Alt .impure → Prop
  | .alt _ _ k _ => LetsHold P k
  | .ctorAlt _ k _ => LetsHold P k
  | .default k => LetsHold P k
  termination_by structural a => a
end

/-- `AltListLetsHold P` gives `LetsHold P` of the code of each member. -/
theorem AltListLetsHold.mem : ∀ {alts : List (Alt .impure)}, AltListLetsHold P alts →
    ∀ alt ∈ alts, LetsHold P alt.getCode
  | [], _, _, h => nomatch h
  | a :: alts, ⟨ha, hrest⟩, alt, hmem => by
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases alt <;> simpa [AltLetsHold, Alt.getCode] using ha
      · exact AltListLetsHold.mem hrest alt hmem

/-- `LetsHold P` of `cases cs` gives `LetsHold P` of the code of every alternative of `cs`. -/
theorem LetsHold.cases {cs : Cases .impure} (h : LetsHold P (.cases cs)) :
    ∀ alt ∈ cs.alts, LetsHold P alt.getCode := by
  obtain ⟨tn, rty, d, ⟨alts⟩⟩ := cs
  simp only [LetsHold, CasesLetsHold, AltsLetsHold] at h
  intro alt hmem
  exact AltListLetsHold.mem h alt (Array.mem_def.mp hmem)

/-- `LetsHold P` of the code of each member gives `AltListLetsHold P`. -/
theorem AltListLetsHold.of_mem : ∀ {alts : List (Alt .impure)},
    (∀ alt ∈ alts, LetsHold P alt.getCode) → AltListLetsHold P alts
  | [], _ => by simp only [AltListLetsHold]
  | a :: alts, h => by
      simp only [AltListLetsHold]
      refine ⟨?_, AltListLetsHold.of_mem fun alt halt => h alt (List.mem_cons_of_mem a halt)⟩
      cases a <;> simpa [AltLetsHold, Alt.getCode] using h _ List.mem_cons_self

/-- `LetsHold P` of the code of every alternative of `cs` gives `LetsHold P` of `cases cs`. -/
theorem LetsHold.ofCases {cs : Cases .impure}
    (h : ∀ alt ∈ cs.alts.toList, LetsHold P alt.getCode) : LetsHold P (.cases cs) := by
  obtain ⟨tn, rty, d, ⟨alts⟩⟩ := cs
  simp only [LetsHold, CasesLetsHold, AltsLetsHold]
  exact AltListLetsHold.of_mem h

/-- `CodeTyped code`: every `let` of `code` is typed (`LetTyped`). -/
def CodeTyped (code : Code .impure) : Prop := LetsHold LetTyped code

/-- `CodeTyped` of `cases cs` gives `CodeTyped` of the code of every alternative of `cs`. -/
theorem CodeTyped.cases {cs : Cases .impure} (h : CodeTyped (.cases cs)) :
    ∀ alt ∈ cs.alts, CodeTyped alt.getCode :=
  LetsHold.cases h

end CertiLean.Source.Ownership.Invariant

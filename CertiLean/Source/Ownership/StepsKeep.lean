/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Ownership.CasesLayoutSteps
import CertiLean.Source.Ownership.JoinCases

/-!
# Runs that keep a condition of states

A run of the impure LCNF in the source model with ghost reference counts passes from step to step.
Here a condition `Inv` of states that every step of a checked code keeps holds at every state of
the run, for every program and every condition:

* `layoutCheckedLets c l types code`: a decidable check that every `let` of `code` passes `l`,
  that no join point parameter binds a variable of `types` (`untyped`), that every `cases` passes
  `c`, and that `code` has no `setTag`. `layoutCheckedLets_value`, `casesLayoutCheckedLets_alt`:
  the check of the code of a join point and of every alternative.
* `knownCheckedLets c l types known code`: `layoutCheckedLets` at a condition `l known` of the
  `let`s that reads the case tags `known` at each `let`: the code of a constructor alternative of
  a `cases` of `discr` knows also the tag of its constructor at `discr` (`knownAt`), the code of a
  join point knows none. `knownCheckedLets_value`, `casesKnownCheckedLets_alt`: the check of the
  code of a join point and of every alternative. `layoutCheckedLets_known`: `layoutCheckedLets`
  is its instance at a condition that reads no tag.
* `osetsChecked o code`: a decidable check that every object store `oset x[i] := a` of `code`
  passes `o x i a`. `osetsChecked_true`: every code passes it at the condition true.
  `osetsChecked_value`, `casesOsetsChecked_alt`: the check of the code of a join point and of
  every alternative.
* `StepsKeep primitives R types o Inv`: the steps other than a `let`, a `cases` and a `setTag`
  keep `Inv`: the write of a variable that `untyped` accepts (`bindParams_untyped`: so the binding
  of join point parameters), an object store that `o` accepts, a word store and a byte store.
* `CasesFit.ofSteps`: every code that `layoutCheckedLets c l types` and `osetsChecked o` accept and
  whose `let`s satisfy `P` (`LetsHold P`) fits a condition `fit` at its `cases`, from a state of
  `Inv`, at jump facts that hold where `Inv` holds, when `fit` holds at the alternatives of each
  `cases` that `c` accepts where `Inv` holds and the write of each `let` that passes `l` and `P`
  keeps `Inv` (`hwrite`). Reference count steps keep the state under `ghostRC`.
* `exec_stepsKnown`: a run of a code that `knownCheckedLets c l types known` and `osetsChecked o`
  accept, from a state of `Inv known` at a condition `Inv` of the known tags and the state, is a
  run under its calls at a condition `Q` of the function, the arguments and the caller state, when
  `Q` holds at the calls of each `let` that passes `P` (`hcalls`), and if it returns, it returns
  in a state of `Inv []`, when the steps keep `Inv known` at every `known`, a `cases` passes from
  `Inv known` to `Inv` with the tag of the value of its discriminant (`hcase`) and `Inv known`
  gives `Inv []` (`hforget`). `exec_steps`: its instance at a condition and a check that read no
  tag, for the codes that `layoutCheckedLets c l types` accepts; `exec_stepsRestrict` and
  `exec_stepsKeep` are its two parts.
* `LetsHold.of_forall`: `LetsHold P` of every code at a condition `P` of every `let`.
* `StepsRel o rel`: a relation of states that composes and holds along the steps other than a
  call, a `cases` and a `setTag`, at the object stores that `o` accepts. `StepsRel.stepsKeep`:
  `rel start` is a condition of `StepsKeep`; `LayoutsKept.stepsRel`: `LayoutsKept` is such a
  relation at every object store.
* `exec_keeps`, `closedCall_keeps`: a run of such a code, and every closed call of a program whose
  bodies pass both checks, are steps of every relation of `StepsRel o`, under primitives and calls
  whose steps are steps of it (`Primitives.Keeps`).
-/

namespace CertiLean.Source.Ownership.Invariant

open Lean Lean.Compiler.LCNF
open CertiLean.Runtime

mutual
/-- `layoutCheckedLets c l types code`: every `let` of `code` passes the condition `l`, no
parameter of a join point binds a variable of `types` (`untyped`), every `cases` passes `c`, and
`code` has no `setTag`. -/
def layoutCheckedLets (c : FVarId → List (Alt .impure) → Bool) (l : LetDecl .impure → Bool)
    (types : List (FVarId × Name)) : Code .impure → Bool
  | .let d k => l d && layoutCheckedLets c l types k
  | .fun _ _ _ => true
  | .jp d k => funLayoutCheckedLets c l types d && layoutCheckedLets c l types k
  | .jmp _ _ => true
  | .cases cs => casesLayoutCheckedLets c l types cs
  | .return _ => true
  | .unreach _ => true
  | .oset _ _ _ k _ => layoutCheckedLets c l types k
  | .uset _ _ _ k _ => layoutCheckedLets c l types k
  | .sset _ _ _ _ _ k _ => layoutCheckedLets c l types k
  | .setTag _ _ _ _ => false
  | .inc _ _ _ _ k _ => layoutCheckedLets c l types k
  | .dec _ _ _ _ _ k _ => layoutCheckedLets c l types k
  | .del _ k _ => layoutCheckedLets c l types k
  termination_by structural code => code
/-- `layoutCheckedLets` of a join point: its parameters are not variables of `types`, and its code
passes `layoutCheckedLets`. -/
def funLayoutCheckedLets (c : FVarId → List (Alt .impure) → Bool) (l : LetDecl .impure → Bool)
    (types : List (FVarId × Name)) : FunDecl .impure → Bool
  | .mk _ _ params _ b => params.toList.all (fun param => untyped types param.fvarId) &&
      layoutCheckedLets c l types b
  termination_by structural decl => decl
/-- `layoutCheckedLets` at a `cases`: `c`, and `layoutCheckedLets` of every alternative. -/
def casesLayoutCheckedLets (c : FVarId → List (Alt .impure) → Bool) (l : LetDecl .impure → Bool)
    (types : List (FVarId × Name)) : Cases .impure → Bool
  | .mk _ _ discr alts => c discr alts.toList && altsLayoutCheckedLets c l types alts
  termination_by structural cs => cs
/-- `layoutCheckedLets` of the alternatives in an array. -/
def altsLayoutCheckedLets (c : FVarId → List (Alt .impure) → Bool) (l : LetDecl .impure → Bool)
    (types : List (FVarId × Name)) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListLayoutCheckedLets c l types alts
  termination_by structural alts => alts
/-- `layoutCheckedLets` of the alternatives in a list. -/
def altListLayoutCheckedLets (c : FVarId → List (Alt .impure) → Bool)
    (l : LetDecl .impure → Bool) (types : List (FVarId × Name)) : List (Alt .impure) → Bool
  | [] => true
  | a :: alts => altLayoutCheckedLets c l types a && altListLayoutCheckedLets c l types alts
  termination_by structural alts => alts
/-- `layoutCheckedLets` of the code of an alternative. -/
def altLayoutCheckedLets (c : FVarId → List (Alt .impure) → Bool) (l : LetDecl .impure → Bool)
    (types : List (FVarId × Name)) : Alt .impure → Bool
  | .alt _ _ k _ => layoutCheckedLets c l types k
  | .ctorAlt _ k _ => layoutCheckedLets c l types k
  | .default k => layoutCheckedLets c l types k
  termination_by structural alt => alt
end

section Checked
variable {types : List (FVarId × Name)}

/-- `layoutCheckedLets` of a join point gives it of its code. -/
theorem layoutCheckedLets_value {c : FVarId → List (Alt .impure) → Bool}
    {l : LetDecl .impure → Bool} {decl : FunDecl .impure}
    (h : funLayoutCheckedLets c l types decl = true) :
    layoutCheckedLets c l types decl.value = true := by
  obtain ⟨_, _, _, _, _⟩ := decl
  exact ((Bool.and_eq_true _ _).mp h).2

end Checked

mutual
/-- `knownCheckedLets c l types known code`: `layoutCheckedLets` at a condition `l` of the `let`s
that reads the case tags known at the `let`: `known` lists variables with the case tag of their
values, the code of an alternative `ctorAlt info` of a `cases` of `discr` knows also
`(discr, info.cidx)`, and the code of a join point knows none (it runs from every jump to it). -/
def knownCheckedLets (c : FVarId → List (Alt .impure) → Bool)
    (l : List (FVarId × Nat) → LetDecl .impure → Bool) (types : List (FVarId × Name))
    (known : List (FVarId × Nat)) : Code .impure → Bool
  | .let d k => l known d && knownCheckedLets c l types known k
  | .fun _ _ _ => true
  | .jp d k => funKnownCheckedLets c l types d && knownCheckedLets c l types known k
  | .jmp _ _ => true
  | .cases cs => casesKnownCheckedLets c l types known cs
  | .return _ => true
  | .unreach _ => true
  | .oset _ _ _ k _ => knownCheckedLets c l types known k
  | .uset _ _ _ k _ => knownCheckedLets c l types known k
  | .sset _ _ _ _ _ k _ => knownCheckedLets c l types known k
  | .setTag _ _ _ _ => false
  | .inc _ _ _ _ k _ => knownCheckedLets c l types known k
  | .dec _ _ _ _ _ k _ => knownCheckedLets c l types known k
  | .del _ k _ => knownCheckedLets c l types known k
  termination_by structural code => code
/-- `knownCheckedLets` of a join point: its parameters are not variables of `types`, and its code
passes `knownCheckedLets` at no known tag. -/
def funKnownCheckedLets (c : FVarId → List (Alt .impure) → Bool)
    (l : List (FVarId × Nat) → LetDecl .impure → Bool) (types : List (FVarId × Name)) :
    FunDecl .impure → Bool
  | .mk _ _ params _ b => params.toList.all (fun param => untyped types param.fvarId) &&
      knownCheckedLets c l types [] b
  termination_by structural decl => decl
/-- `knownCheckedLets` at a `cases`: `c`, and `knownCheckedLets` of every alternative. -/
def casesKnownCheckedLets (c : FVarId → List (Alt .impure) → Bool)
    (l : List (FVarId × Nat) → LetDecl .impure → Bool) (types : List (FVarId × Name))
    (known : List (FVarId × Nat)) : Cases .impure → Bool
  | .mk _ _ discr alts => c discr alts.toList && altsKnownCheckedLets c l types known discr alts
  termination_by structural cs => cs
/-- `knownCheckedLets` of the alternatives in an array of a `cases` of `discr`. -/
def altsKnownCheckedLets (c : FVarId → List (Alt .impure) → Bool)
    (l : List (FVarId × Nat) → LetDecl .impure → Bool) (types : List (FVarId × Name))
    (known : List (FVarId × Nat)) (discr : FVarId) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListKnownCheckedLets c l types known discr alts
  termination_by structural alts => alts
/-- `knownCheckedLets` of the alternatives in a list of a `cases` of `discr`. -/
def altListKnownCheckedLets (c : FVarId → List (Alt .impure) → Bool)
    (l : List (FVarId × Nat) → LetDecl .impure → Bool) (types : List (FVarId × Name))
    (known : List (FVarId × Nat)) (discr : FVarId) : List (Alt .impure) → Bool
  | [] => true
  | a :: alts => altKnownCheckedLets c l types known discr a &&
      altListKnownCheckedLets c l types known discr alts
  termination_by structural alts => alts
/-- `knownCheckedLets` of the code of an alternative of a `cases` of `discr`: a constructor
alternative knows the tag of its constructor at `discr`. -/
def altKnownCheckedLets (c : FVarId → List (Alt .impure) → Bool)
    (l : List (FVarId × Nat) → LetDecl .impure → Bool) (types : List (FVarId × Name))
    (known : List (FVarId × Nat)) (discr : FVarId) : Alt .impure → Bool
  | .alt _ _ k _ => knownCheckedLets c l types known k
  | .ctorAlt info k _ => knownCheckedLets c l types ((discr, info.cidx) :: known) k
  | .default k => knownCheckedLets c l types known k
  termination_by structural alt => alt
end

/-- `knownAt discr known alt`: the case tags known in the code of an alternative `alt` of a
`cases` of `discr` where `known` is known: the tag of its constructor at `discr` added at a
constructor alternative. -/
def knownAt (discr : FVarId) (known : List (FVarId × Nat)) : Alt .impure → List (FVarId × Nat)
  | .ctorAlt info _ _ => (discr, info.cidx) :: known
  | _ => known

section Known
variable {types : List (FVarId × Name)}

/-- `knownCheckedLets` of a join point gives it of its code at no known tag. -/
theorem knownCheckedLets_value {c : FVarId → List (Alt .impure) → Bool}
    {l : List (FVarId × Nat) → LetDecl .impure → Bool} {decl : FunDecl .impure}
    (h : funKnownCheckedLets c l types decl = true) :
    knownCheckedLets c l types [] decl.value = true := by
  obtain ⟨_, _, _, _, _⟩ := decl
  exact ((Bool.and_eq_true _ _).mp h).2

/-- `knownCheckedLets` of a `cases` gives it of the code of every alternative at the tags known
there (`knownAt`). -/
theorem casesKnownCheckedLets_alt {c : FVarId → List (Alt .impure) → Bool}
    {l : List (FVarId × Nat) → LetDecl .impure → Bool} {known : List (FVarId × Nat)}
    {cs : Cases .impure} (h : casesKnownCheckedLets c l types known cs = true) :
    ∀ alt ∈ cs.alts.toList,
      knownCheckedLets c l types (knownAt cs.discr known alt) alt.getCode = true := by
  obtain ⟨_, _, _, ⟨alts⟩⟩ := cs
  intro alt hmem
  have hl := ((Bool.and_eq_true _ _).mp h).2
  simp only [altsKnownCheckedLets] at hl
  clear h
  induction alts with
  | nil => nomatch hmem
  | cons a alts ih =>
      have hcons := (Bool.and_eq_true _ _).mp hl
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases alt <;> exact hcons.1
      · exact ih hmem hcons.2

mutual
/-- `layoutCheckedLets c l` is `knownCheckedLets c` at the condition `l` at every known tags. -/
theorem layoutCheckedLets_known {c : FVarId → List (Alt .impure) → Bool}
    {l : LetDecl .impure → Bool} :
    ∀ (code : Code .impure) (known : List (FVarId × Nat)),
      knownCheckedLets c (fun _ => l) types known code = layoutCheckedLets c l types code
  | .let d k, _ => by simp only [knownCheckedLets, layoutCheckedLets, layoutCheckedLets_known k]
  | .jp d k, _ => by
      simp only [knownCheckedLets, layoutCheckedLets, funLayoutCheckedLets_known d,
        layoutCheckedLets_known k]
  | .cases cs, _ => by
      simp only [knownCheckedLets, layoutCheckedLets, casesLayoutCheckedLets_known cs]
  | .oset _ _ _ k _, _ | .uset _ _ _ k _, _ | .sset _ _ _ _ _ k _, _ | .inc _ _ _ _ k _, _
    | .dec _ _ _ _ _ k _, _ | .del _ k _, _ => by
      simp only [knownCheckedLets, layoutCheckedLets, layoutCheckedLets_known k]
  | .fun .., _ | .jmp .., _ | .return _, _ | .unreach _, _ | .setTag .., _ => by
      simp only [knownCheckedLets, layoutCheckedLets]
/-- `layoutCheckedLets_known` of a join point. -/
theorem funLayoutCheckedLets_known {c : FVarId → List (Alt .impure) → Bool}
    {l : LetDecl .impure → Bool} :
    ∀ decl : FunDecl .impure,
      funKnownCheckedLets c (fun _ => l) types decl = funLayoutCheckedLets c l types decl
  | .mk _ _ _ _ b => by
      simp only [funKnownCheckedLets, funLayoutCheckedLets, layoutCheckedLets_known b]
/-- `layoutCheckedLets_known` at a `cases`. -/
theorem casesLayoutCheckedLets_known {c : FVarId → List (Alt .impure) → Bool}
    {l : LetDecl .impure → Bool} :
    ∀ (cs : Cases .impure) (known : List (FVarId × Nat)),
      casesKnownCheckedLets c (fun _ => l) types known cs = casesLayoutCheckedLets c l types cs
  | .mk _ _ _ ⟨alts⟩, _ => by
      simp only [casesKnownCheckedLets, casesLayoutCheckedLets, altsKnownCheckedLets,
        altsLayoutCheckedLets, altListLayoutCheckedLets_known alts]
/-- `layoutCheckedLets_known` of the alternatives in a list. -/
theorem altListLayoutCheckedLets_known {c : FVarId → List (Alt .impure) → Bool}
    {l : LetDecl .impure → Bool} :
    ∀ (alts : List (Alt .impure)) (known : List (FVarId × Nat)) (discr : FVarId),
      altListKnownCheckedLets c (fun _ => l) types known discr alts =
        altListLayoutCheckedLets c l types alts
  | [], _, _ => by simp only [altListKnownCheckedLets, altListLayoutCheckedLets]
  | a :: alts, _, _ => by
      simp only [altListKnownCheckedLets, altListLayoutCheckedLets, altLayoutCheckedLets_known a,
        altListLayoutCheckedLets_known alts]
/-- `layoutCheckedLets_known` of the code of an alternative. -/
theorem altLayoutCheckedLets_known {c : FVarId → List (Alt .impure) → Bool}
    {l : LetDecl .impure → Bool} :
    ∀ (alt : Alt .impure) (known : List (FVarId × Nat)) (discr : FVarId),
      altKnownCheckedLets c (fun _ => l) types known discr alt = altLayoutCheckedLets c l types alt
  | .alt _ _ k _, _, _ | .ctorAlt _ k _, _, _ | .default k, _, _ => by
      simp only [altKnownCheckedLets, altLayoutCheckedLets, layoutCheckedLets_known k]
end

/-- `layoutCheckedLets` of a `cases` gives it of the code of every alternative
(`casesKnownCheckedLets_alt` by `layoutCheckedLets_known`). -/
theorem casesLayoutCheckedLets_alt {c : FVarId → List (Alt .impure) → Bool}
    {l : LetDecl .impure → Bool} {cs : Cases .impure}
    (h : casesLayoutCheckedLets c l types cs = true) :
    ∀ alt ∈ cs.alts.toList, layoutCheckedLets c l types alt.getCode = true :=
  fun alt hmem => (layoutCheckedLets_known _ (knownAt cs.discr [] alt)).symm.trans
    (casesKnownCheckedLets_alt ((casesLayoutCheckedLets_known cs []).trans h) alt hmem)

end Known

mutual
/-- `osetsChecked o code`: every object store `oset x[i] := a` of `code`, through join point bodies
and alternatives, passes the condition `o x i a`. -/
def osetsChecked (o : FVarId → Nat → Arg .impure → Bool) : Code .impure → Bool
  | .let _ k => osetsChecked o k
  | .fun _ _ _ => true
  | .jp d k => funOsetsChecked o d && osetsChecked o k
  | .jmp _ _ => true
  | .cases cs => casesOsetsChecked o cs
  | .return _ => true
  | .unreach _ => true
  | .oset x i a k _ => o x i a && osetsChecked o k
  | .uset _ _ _ k _ => osetsChecked o k
  | .sset _ _ _ _ _ k _ => osetsChecked o k
  | .setTag _ _ k _ => osetsChecked o k
  | .inc _ _ _ _ k _ => osetsChecked o k
  | .dec _ _ _ _ _ k _ => osetsChecked o k
  | .del _ k _ => osetsChecked o k
  termination_by structural code => code
/-- `osetsChecked` of the code of a join point. -/
def funOsetsChecked (o : FVarId → Nat → Arg .impure → Bool) : FunDecl .impure → Bool
  | .mk _ _ _ _ b => osetsChecked o b
  termination_by structural decl => decl
/-- `osetsChecked` of every alternative of a `cases`. -/
def casesOsetsChecked (o : FVarId → Nat → Arg .impure → Bool) : Cases .impure → Bool
  | .mk _ _ _ alts => altsOsetsChecked o alts
  termination_by structural cs => cs
/-- `osetsChecked` of the alternatives in an array. -/
def altsOsetsChecked (o : FVarId → Nat → Arg .impure → Bool) : Array (Alt .impure) → Bool
  | ⟨alts⟩ => altListOsetsChecked o alts
  termination_by structural alts => alts
/-- `osetsChecked` of the alternatives in a list. -/
def altListOsetsChecked (o : FVarId → Nat → Arg .impure → Bool) : List (Alt .impure) → Bool
  | [] => true
  | a :: alts => altOsetsChecked o a && altListOsetsChecked o alts
  termination_by structural alts => alts
/-- `osetsChecked` of the code of an alternative. -/
def altOsetsChecked (o : FVarId → Nat → Arg .impure → Bool) : Alt .impure → Bool
  | .alt _ _ k _ => osetsChecked o k
  | .ctorAlt _ k _ => osetsChecked o k
  | .default k => osetsChecked o k
  termination_by structural alt => alt
end

mutual
/-- `osetsChecked` accepts every code at the condition that accepts every object store. -/
theorem osetsChecked_true : ∀ code : Code .impure, osetsChecked (fun _ _ _ => true) code = true
  | .let _ k | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _
    | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => by
      simp only [osetsChecked, Bool.true_and]
      exact osetsChecked_true k
  | .fun .. | .jmp .. | .return _ | .unreach _ => by simp only [osetsChecked]
  | .jp d k => by
      simp only [osetsChecked, Bool.and_eq_true]
      exact ⟨funOsetsChecked_true d, osetsChecked_true k⟩
  | .cases cs => by
      simp only [osetsChecked]
      exact casesOsetsChecked_true cs
  termination_by structural code => code
/-- `osetsChecked_true` of the code of a join point. -/
theorem funOsetsChecked_true :
    ∀ decl : FunDecl .impure, funOsetsChecked (fun _ _ _ => true) decl = true
  | .mk _ _ _ _ b => by
      simp only [funOsetsChecked]
      exact osetsChecked_true b
  termination_by structural decl => decl
/-- `osetsChecked_true` at a `cases`. -/
theorem casesOsetsChecked_true :
    ∀ cs : Cases .impure, casesOsetsChecked (fun _ _ _ => true) cs = true
  | .mk _ _ _ ⟨alts⟩ => by
      simp only [casesOsetsChecked, altsOsetsChecked]
      exact altListOsetsChecked_true alts
  termination_by structural cs => cs
/-- `osetsChecked_true` of the alternatives in a list. -/
theorem altListOsetsChecked_true :
    ∀ alts : List (Alt .impure), altListOsetsChecked (fun _ _ _ => true) alts = true
  | [] => by simp only [altListOsetsChecked]
  | a :: alts => by
      simp only [altListOsetsChecked, Bool.and_eq_true]
      exact ⟨altOsetsChecked_true a, altListOsetsChecked_true alts⟩
  termination_by structural alts => alts
/-- `osetsChecked_true` of an alternative. -/
theorem altOsetsChecked_true :
    ∀ alt : Alt .impure, altOsetsChecked (fun _ _ _ => true) alt = true
  | .alt _ _ k _ | .ctorAlt _ k _ | .default k => by
      simp only [altOsetsChecked]
      exact osetsChecked_true k
  termination_by structural alt => alt
end

/-- `osetsChecked` of a join point gives it of its code. -/
theorem osetsChecked_value {o : FVarId → Nat → Arg .impure → Bool} {decl : FunDecl .impure}
    (h : funOsetsChecked o decl = true) : osetsChecked o decl.value = true := by
  obtain ⟨_, _, _, _, _⟩ := decl
  exact h

/-- `osetsChecked` of a list of alternatives gives it of the code of each. -/
theorem altListOsetsChecked_mem {o : FVarId → Nat → Arg .impure → Bool} :
    ∀ {alts : List (Alt .impure)}, altListOsetsChecked o alts = true →
      ∀ alt ∈ alts, osetsChecked o alt.getCode = true
  | a :: _, h, alt, hmem => by
      simp only [altListOsetsChecked, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with rfl | hmem
      · cases alt <;> exact h.1
      · exact altListOsetsChecked_mem h.2 alt hmem

/-- `osetsChecked` of a `cases` gives it of the code of every alternative. -/
theorem casesOsetsChecked_alt {o : FVarId → Nat → Arg .impure → Bool} {cs : Cases .impure}
    (h : casesOsetsChecked o cs = true) :
    ∀ alt ∈ cs.alts.toList, osetsChecked o alt.getCode = true := by
  obtain ⟨_, _, _, ⟨alts⟩⟩ := cs
  exact altListOsetsChecked_mem h

/-- `StepsKeep primitives R types o Inv`: the steps of a run under the calls of `R` other than a
`let`, a `cases` and a `setTag` keep the condition `Inv` of states: the write of a variable that
`untyped` accepts, an object store `oset x[index] := arg` that `o x index arg` accepts (of the
value of `arg`, into the value of `x`), a word store and a byte store. -/
structure StepsKeep (primitives : Primitives) (R : Source.CallRel (ghostRC (model primitives)))
    (types : List (FVarId × Name)) (o : FVarId → Nat → Arg .impure → Bool)
    (Inv : Runtime.State → Prop) : Prop where
  write : ∀ {state : Runtime.State} {x : FVarId} {value : Runtime.Value},
    untyped types x = true → Inv state → Inv (state.write x value)
  objectSet : ∀ {state state' : Runtime.State} {x : FVarId} {index : Nat} {arg : Arg .impure}
    {target value : Runtime.Value}, o x index arg = true → state.read x = some target →
    EvalArg (Source.withCall (ghostRC (model primitives)) R) state arg value →
    ObjectSet target index value state state' → Inv state → Inv state'
  usizeSet : ∀ {state state' : Runtime.State} {target value : Runtime.Value} {index : Nat},
    USizeSet target index value state state' → Inv state → Inv state'
  scalarSet : ∀ {byteOrder : ByteOrder} {state state' : Runtime.State}
    {target value : Runtime.Value} {index offset : Nat} {type : Expr},
    ScalarSet byteOrder target index offset value type state state' → Inv state → Inv state'

section Steps
variable {primitives : Primitives} {R : Source.CallRel (ghostRC (model primitives))}
  {types : List (FVarId × Name)} {o : FVarId → Nat → Arg .impure → Bool}
  {Inv : Runtime.State → Prop} (hsteps : StepsKeep primitives R types o Inv)
  {fit : Runtime.State → Alt .impure → Runtime.Value → Prop}
  {c : FVarId → List (Alt .impure) → Bool}
  (hc : ∀ state discr alts, Inv state → c discr alts = true →
    ∀ alt ∈ alts, ∀ value tag, state.read discr = some value → value.caseTag? state = some tag →
      selectAlt? tag alts = some alt.getCode →
        (∀ info code, alt = .ctorAlt info code → info.cidx = tag) → fit state alt value)
  {l : LetDecl .impure → Bool} {P : LetDecl .impure → Prop}
  (hwrite : ∀ (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value}, l d = true → P d →
    EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v →
    Inv s → Inv (s'.write d.fvarId v))
include hsteps hc hwrite
-- the recursive calls of the mutual block below take these variables as fixed parameters
set_option linter.unusedSectionVars false

mutual
/-- **`CasesFit` from steps that keep a condition**: at a condition `fit`, every code that
`layoutCheckedLets c l types` and `osetsChecked o` accept and whose `let`s all satisfy `P`
(`LetsHold P`) fits from a state of `Inv`, at jump facts `jumps` that hold where `Inv` holds,
where the other steps keep `Inv` (`hsteps`), `fit` holds at every alternative of a `cases` that `c`
accepts in a state of `Inv` (`hc`) and the write of each `let` that passes `l` and `P` keeps `Inv`
(`hwrite`). The reference count steps keep the state under `ghostRC`. For every program, every
condition and every such code. -/
theorem CasesFit.ofSteps :
    ∀ (code : Code .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, Inv state → jumps j args state) →
      layoutCheckedLets c l types code = true → LetsHold P code → osetsChecked o code = true →
      ∀ state, Inv state →
      CasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state code
  | .let d k, _, hj, hcheck, hlets, hosets, state, h => by
      simp only [layoutCheckedLets, Bool.and_eq_true] at hcheck
      simp only [LetsHold] at hlets
      simp only [osetsChecked] at hosets
      simp only [CasesFit]
      intro _ _ hev
      exact CasesFit.ofSteps k hj hcheck.2 hlets.2 hosets _ (hwrite d hcheck.1 hlets.1 hev h)
  | .fun .., _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .jp d k, _, hj, hcheck, hlets, hosets, state, h => by
      simp only [layoutCheckedLets, Bool.and_eq_true] at hcheck
      simp only [LetsHold] at hlets
      simp only [osetsChecked, Bool.and_eq_true] at hosets
      simp only [CasesFit]
      refine CasesFit.ofSteps k ?_ hcheck.2 hlets.2 hosets.2 state h
      intro j args state' h'
      split
      · exact fun values _ =>
          FunCasesFit.ofSteps d hj hcheck.1 hlets.1 hosets.1 values state' h'
      · exact hj j args state' h'
  | .jmp j args, _, hj, _, _, _, state, h => by
      simp only [CasesFit]
      exact hj j args.toList state h
  | .cases cs, _, hj, hcheck, hlets, hosets, state, h => by
      simp only [layoutCheckedLets] at hcheck
      simp only [LetsHold] at hlets
      simp only [osetsChecked] at hosets
      simp only [CasesFit]
      exact CasesCasesFit.ofSteps cs hj hcheck hlets hosets state h
  | .return _, _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .unreach _, _, _, _, _, _, _, _ => by simp only [CasesFit]
  | .oset _ _ _ k _, _, hj, hcheck, hlets, hosets, _, h => by
      simp only [layoutCheckedLets] at hcheck
      simp only [LetsHold] at hlets
      simp only [osetsChecked, Bool.and_eq_true] at hosets
      simp only [CasesFit]
      exact fun _ _ _ htarget harg hset => CasesFit.ofSteps k hj hcheck hlets hosets.2 _
        (hsteps.objectSet hosets.1 htarget harg hset h)
  | .uset _ _ _ k _, _, hj, hcheck, hlets, hosets, _, h => by
      simp only [layoutCheckedLets] at hcheck
      simp only [LetsHold] at hlets
      simp only [osetsChecked] at hosets
      simp only [CasesFit]
      exact fun _ _ _ _ _ hset => CasesFit.ofSteps k hj hcheck hlets hosets _
        (hsteps.usizeSet hset h)
  | .sset _ _ _ _ _ k _, _, hj, hcheck, hlets, hosets, _, h => by
      simp only [layoutCheckedLets] at hcheck
      simp only [LetsHold] at hlets
      simp only [osetsChecked] at hosets
      simp only [CasesFit]
      exact fun _ _ _ _ _ hset => CasesFit.ofSteps k hj hcheck hlets hosets _
        (hsteps.scalarSet hset h)
  | .setTag _ _ _ _, _, _, hcheck, _, _, _, _ => by
      simp only [layoutCheckedLets] at hcheck; cases hcheck
  | .inc _ _ _ _ k _, _, hj, hcheck, hlets, hosets, state, h
    | .dec _ _ _ _ _ k _, _, hj, hcheck, hlets, hosets, state, h
    | .del _ k _, _, hj, hcheck, hlets, hosets, state, h => by
      simp only [layoutCheckedLets] at hcheck
      simp only [LetsHold] at hlets
      simp only [osetsChecked] at hosets
      simp only [CasesFit]
      intro _ state' _ hstep
      have hstate : state' = state := hstep
      exact CasesFit.ofSteps k hj hcheck hlets hosets _ (hstate ▸ h)
  termination_by structural code => code
/-- `CasesFit.ofSteps` of the code of a join point that `funLayoutCheckedLets` and
`funOsetsChecked` accept, from every state of `Inv`: the binding of its parameters writes only
variables that `untyped` accepts (`bindParams_untyped`). -/
theorem FunCasesFit.ofSteps :
    ∀ (decl : FunDecl .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, Inv state → jumps j args state) →
      funLayoutCheckedLets c l types decl = true → FunLetsHold P decl →
      funOsetsChecked o decl = true → ∀ values state, Inv state →
      FunCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps values state decl
  | .mk _ _ _ _ b, _, hj, hcheck, hlets, hosets, _, _, h => by
      simp only [funLayoutCheckedLets, Bool.and_eq_true] at hcheck
      simp only [FunLetsHold] at hlets
      simp only [funOsetsChecked] at hosets
      simp only [FunCasesFit]
      intro bound hbind
      exact CasesFit.ofSteps b hj hcheck.2 hlets hosets bound (bindParams_untyped hsteps.write
        hcheck.1 ((Source.bindParams_withCall R _ _ _).symm.trans hbind) h)
  termination_by structural decl => decl
/-- `CasesFit.ofSteps` at a `cases`. -/
theorem CasesCasesFit.ofSteps :
    ∀ (cs : Cases .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, Inv state → jumps j args state) →
      casesLayoutCheckedLets c l types cs = true → CasesLetsHold P cs →
      casesOsetsChecked o cs = true → ∀ state, Inv state →
      CasesCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state cs
  | .mk _ _ _ ⟨alts⟩, _, hj, hcheck, hlets, hosets, state, h => by
      simp only [casesLayoutCheckedLets, altsLayoutCheckedLets, Bool.and_eq_true] at hcheck
      simp only [CasesLetsHold, AltsLetsHold] at hlets
      simp only [casesOsetsChecked, altsOsetsChecked] at hosets
      simp only [CasesCasesFit, AltsCasesFit]
      exact ⟨hc state _ _ h hcheck.1, AltListCasesFit.ofSteps alts hj hcheck.2 hlets hosets state h⟩
  termination_by structural cs => cs
/-- `CasesFit.ofSteps` of the alternatives in a list. -/
theorem AltListCasesFit.ofSteps :
    ∀ (alts : List (Alt .impure)) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, Inv state → jumps j args state) →
      altListLayoutCheckedLets c l types alts = true → AltListLetsHold P alts →
      altListOsetsChecked o alts = true → ∀ state, Inv state →
      AltListCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state alts
  | [], _, _, _, _, _, _, _ => by simp only [AltListCasesFit]
  | a :: alts, _, hj, hcheck, hlets, hosets, state, h => by
      simp only [altListLayoutCheckedLets, Bool.and_eq_true] at hcheck
      simp only [AltListLetsHold] at hlets
      simp only [altListOsetsChecked, Bool.and_eq_true] at hosets
      simp only [AltListCasesFit]
      exact ⟨AltCasesFit.ofSteps a hj hcheck.1 hlets.1 hosets.1 state h,
        AltListCasesFit.ofSteps alts hj hcheck.2 hlets.2 hosets.2 state h⟩
  termination_by structural alts => alts
/-- `CasesFit.ofSteps` of the code of an alternative. -/
theorem AltCasesFit.ofSteps :
    ∀ (alt : Alt .impure) {jumps : FVarId → List (Arg .impure) → Runtime.State → Prop},
      (∀ j args state, Inv state → jumps j args state) →
      altLayoutCheckedLets c l types alt = true → AltLetsHold P alt →
      altOsetsChecked o alt = true → ∀ state, Inv state →
      AltCasesFit (Source.withCall (ghostRC (model primitives)) R) fit jumps state alt
  | .alt _ _ k _, _, hj, hcheck, hlets, hosets, state, h
    | .ctorAlt _ k _, _, hj, hcheck, hlets, hosets, state, h
    | .default k, _, hj, hcheck, hlets, hosets, state, h => by
      simp only [altLayoutCheckedLets] at hcheck
      simp only [AltLetsHold] at hlets
      simp only [altOsetsChecked] at hosets
      simp only [AltCasesFit]
      exact CasesFit.ofSteps k hj hcheck hlets hosets state h
  termination_by structural alt => alt
end

end Steps

/-- **A run from steps that keep a condition at the known case tags**: a run of a code that
`knownCheckedLets c l types known` and `osetsChecked o` accept and whose `let`s satisfy `P`
(`LetsHold P`, also at the code of every join point of `joins`, checked at no known tag), from a
state of `Inv known`, is a run under the calls of `R` at a condition `Q` of the function, the
arguments and the caller state, and if it returns, it returns in a state of `Inv []`, where for
every known tags `known` the other steps keep `Inv known` (`hsteps`), the write of each `let` `d`
that passes `l known` and `P` keeps `Inv known` (`hwrite`), `Q` holds at the arguments of each
call of a `let` that satisfies `P` from a state of `Inv known` (`hcalls`), a `cases` of `discr`
whose value has the case tag `tag` passes from `Inv known` to `Inv ((discr, tag) :: known)`
(`hcase`, at the alternative of a constructor; the default alternative keeps `known`) and
`Inv known` gives `Inv []` (`hforget`, at a jump and at the return). The reference count steps
keep the state under `ghostRC`. For every program, every condition and every such code. -/
theorem exec_stepsKnown {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {types : List (FVarId × Name)}
    {o : FVarId → Nat → Arg .impure → Bool} {Inv : List (FVarId × Nat) → Runtime.State → Prop}
    {c : FVarId → List (Alt .impure) → Bool} {l : List (FVarId × Nat) → LetDecl .impure → Bool}
    {P : LetDecl .impure → Prop} {Q : Name → List Runtime.Value → Runtime.State → Prop}
    (hsteps : ∀ known, StepsKeep primitives R types o (Inv known))
    (hwrite : ∀ known (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value},
      l known d = true → P d →
      EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v →
      Inv known s → Inv known (s'.write d.fvarId v))
    (hcalls : ∀ known (d : LetDecl .impure) f args (s : Runtime.State) (vs : List Runtime.Value),
      P d → d.value = .fap f args →
      EvalArgs (Source.withCall (ghostRC (model primitives)) R) s args.toList vs →
      Inv known s → Q f vs s)
    (hcase : ∀ known discr (s : Runtime.State) value tag, s.read discr = some value →
      value.caseTag? s = some tag → Inv known s → Inv ((discr, tag) :: known) s)
    (hforget : ∀ known (s : Runtime.State), Inv known s → Inv [] s)
    {joins : JoinEnv} {code : Code .impure}
    {state : (Source.withCall (ghostRC (model primitives)) R).State}
    {res : ExecResult (Source.withCall (ghostRC (model primitives)) R)}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code res)
    (hjoins : ∀ j decl, joins j = some decl → funKnownCheckedLets c l types decl = true ∧
      LetsHold P decl.value ∧ osetsChecked o decl.value = true) :
    ∀ known, knownCheckedLets c l types known code = true → LetsHold P code →
      osetsChecked o code = true → Inv known state →
      Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R)
          fun f vs s s' v => R f vs s s' v ∧ Q f vs s) joins state code
        (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) _ res) ∧
      ∀ value final, res = .returned value final → Inv [] final := by
  induction hexec with
  | letStep hv _ ih =>
      intro known hcode hlets hosets h
      simp only [knownCheckedLets, Bool.and_eq_true] at hcode
      simp only [LetsHold] at hlets
      simp only [osetsChecked] at hosets
      exact (ih hjoins known hcode.2 hlets.2 hosets (hwrite _ _ hcode.1 hlets.1 hv h)).imp_left
        (Exec.letStep (evalLet_restrict (fun f args hlv vs hev hcallR =>
          ⟨hcallR, hcalls _ _ f args _ vs hlets.1 hlv hev h⟩) hv))
  | joinPoint _ ih =>
      intro known hcode hlets hosets h
      simp only [knownCheckedLets, Bool.and_eq_true] at hcode
      simp only [LetsHold] at hlets
      simp only [osetsChecked, Bool.and_eq_true] at hosets
      refine (ih (fun j decl hj => ?_) known hcode.2 hlets.2 hosets.2 h).imp_left Exec.joinPoint
      simp only [JoinEnv.insert] at hj
      split at hj
      · cases hj
        exact ⟨hcode.1, FunLetsHold.value hlets.1, osetsChecked_value hosets.1⟩
      · exact hjoins j decl hj
  | jump hj ha hb _ ih =>
      intro known _ _ _ h
      obtain ⟨hdecl, hdlets, hdosets⟩ := hjoins _ _ hj
      have hparams : ∀ decl : FunDecl .impure, funKnownCheckedLets c l types decl = true →
          decl.params.toList.all (fun param => untyped types param.fvarId) = true := by
        intro decl h
        cases decl
        simp only [funKnownCheckedLets, Bool.and_eq_true] at h
        exact h.1
      exact (ih hjoins [] (knownCheckedLets_value hdecl) hdlets hdosets
        (bindParams_untyped (hsteps []).write (hparams _ hdecl)
          ((Source.bindParams_withCall R _ _ _).symm.trans hb) (hforget _ _ h))).imp_left
        (Exec.jump hj (Source.evalArgs_withCall ha) ((Source.bindParams_withCall _ _ _ _).trans hb))
  | cases hd ht hs _ ih =>
      intro known hcode hlets hosets h
      simp only [knownCheckedLets] at hcode
      simp only [osetsChecked] at hosets
      obtain ⟨alt, hmem, rfl, hcidx⟩ := selectAlt?_alt hs
      refine (ih hjoins _ (casesKnownCheckedLets_alt hcode alt hmem)
        (LetsHold.cases hlets alt (Array.mem_toList_iff.mp hmem))
        (casesOsetsChecked_alt hosets alt hmem) ?_).imp_left (Exec.cases hd ht hs)
      cases alt with
      | ctorAlt info code =>
          show Inv ((_, info.cidx) :: known) _
          rw [hcidx info code rfl]
          exact hcase known _ _ _ _ hd ht h
      | alt _ _ _ impossible => cases impossible
      | default code => exact h
  | «return» hv =>
      intro known _ _ _ h
      refine ⟨.return hv, fun _ _ hres => ?_⟩
      injection hres with _ hfinal
      subst hfinal
      exact hforget _ _ h
  | unreachable => exact fun _ _ _ _ _ => ⟨.unreachable, fun _ _ hres => by cases hres⟩
  | objectSet h1 h2 hset _ ih =>
      intro known hcode hlets hosets h
      simp only [knownCheckedLets] at hcode
      simp only [LetsHold] at hlets
      simp only [osetsChecked, Bool.and_eq_true] at hosets
      exact (ih hjoins known hcode hlets hosets.2
        ((hsteps known).objectSet hosets.1 h1 h2 hset h)).imp_left
        (Exec.objectSet h1 (Source.evalArg_withCall h2) hset)
  | usizeSet h1 h2 hset _ ih =>
      intro known hcode hlets hosets h
      simp only [knownCheckedLets] at hcode
      simp only [LetsHold] at hlets
      simp only [osetsChecked] at hosets
      exact (ih hjoins known hcode hlets hosets ((hsteps known).usizeSet hset h)).imp_left
        (Exec.usizeSet h1 h2 hset)
  | scalarSet h1 h2 hset _ ih =>
      intro known hcode hlets hosets h
      simp only [knownCheckedLets] at hcode
      simp only [LetsHold] at hlets
      simp only [osetsChecked] at hosets
      exact (ih hjoins known hcode hlets hosets ((hsteps known).scalarSet hset h)).imp_left
        (Exec.scalarSet h1 h2 hset)
  | setTag =>
      intro _ hcode
      simp only [knownCheckedLets] at hcode
      cases hcode
  | increment h1 hinc _ ih =>
      intro known hcode hlets hosets h
      simp only [knownCheckedLets] at hcode
      simp only [LetsHold] at hlets
      simp only [osetsChecked] at hosets
      exact (ih hjoins known hcode hlets hosets ((show _ = _ from hinc) ▸ h)).imp_left
        (Exec.increment h1 hinc)
  | decrement h1 hdec _ ih =>
      intro known hcode hlets hosets h
      simp only [knownCheckedLets] at hcode
      simp only [LetsHold] at hlets
      simp only [osetsChecked] at hosets
      exact (ih hjoins known hcode hlets hosets ((show _ = _ from hdec) ▸ h)).imp_left
        (Exec.decrement h1 hdec)
  | delete h1 hdel _ ih =>
      intro known hcode hlets hosets h
      simp only [knownCheckedLets] at hcode
      simp only [LetsHold] at hlets
      simp only [osetsChecked] at hosets
      exact (ih hjoins known hcode hlets hosets ((show _ = _ from hdel) ▸ h)).imp_left
        (Exec.delete h1 hdel)

section Runs
variable {primitives : Primitives}
  {R : Source.CallRel (ghostRC (model primitives))} {types : List (FVarId × Name)}
  {o : FVarId → Nat → Arg .impure → Bool} {Inv : Runtime.State → Prop}
  {c : FVarId → List (Alt .impure) → Bool} {l : LetDecl .impure → Bool}
  {P : LetDecl .impure → Prop} {Q : Name → List Runtime.Value → Runtime.State → Prop}
  (hsteps : StepsKeep primitives R types o Inv)
  (hwrite : ∀ (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value}, l d = true →
    P d → EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v →
    Inv s → Inv (s'.write d.fvarId v))
  (hcalls : ∀ (d : LetDecl .impure) f args (s : Runtime.State) (vs : List Runtime.Value), P d →
    d.value = .fap f args →
    EvalArgs (Source.withCall (ghostRC (model primitives)) R) s args.toList vs → Inv s →
    Q f vs s)
  {joins : JoinEnv} {code : Code .impure}
  {state : (Source.withCall (ghostRC (model primitives)) R).State}
  {res : ExecResult (Source.withCall (ghostRC (model primitives)) R)}
  (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code res)
  (hjoins : ∀ j decl, joins j = some decl → funLayoutCheckedLets c l types decl = true ∧
    LetsHold P decl.value ∧ osetsChecked o decl.value = true)
include hsteps hwrite hcalls hexec hjoins

/-- **A run from steps that keep a condition**: a run of a code that `layoutCheckedLets c l types`
and `osetsChecked o` accept and whose `let`s satisfy `P` (`LetsHold P`, also at the code of every
join point of `joins`), from a state of `Inv`, is a run under the calls of `R` at a condition `Q`
of the function, the arguments and the caller state, and if it returns, it returns in a state of
`Inv`, where the other steps keep `Inv` (`hsteps`), the write of each `let` that passes `l` and
`P` keeps `Inv` (`hwrite`), and `Q` holds at the arguments of each call of a `let` that satisfies
`P` from a state of `Inv` (`hcalls`): `exec_stepsKnown` at a condition and a check that read no
known tag (`layoutCheckedLets_known`). The reference count steps keep the state under `ghostRC`.
For every program, every condition and every such code. -/
theorem exec_steps :
    layoutCheckedLets c l types code = true → LetsHold P code → osetsChecked o code = true →
      Inv state →
      Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R)
          fun f vs s s' v => R f vs s s' v ∧ Q f vs s) joins state code
        (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) _ res) ∧
      ∀ value final, res = .returned value final → Inv final :=
  fun hcode hlets hosets h => exec_stepsKnown (Inv := fun _ => Inv) (l := fun _ => l)
    (fun _ => hsteps) (fun _ => hwrite) (fun _ => hcalls) (fun _ _ _ _ _ _ _ h => h)
    (fun _ _ h => h) hexec
    (fun j decl hj => ⟨(funLayoutCheckedLets_known decl).trans (hjoins j decl hj).1,
      (hjoins j decl hj).2⟩)
    [] ((layoutCheckedLets_known code []).trans hcode) hlets hosets h

/-- **A run under calls at a condition, from steps that keep a condition**: a run of a code that
`layoutCheckedLets c l types` and `osetsChecked o` accept and whose `let`s satisfy `P`
(`LetsHold P`, also at the code of every join point of `joins`), from a state of `Inv`, is a run
under the calls of `R` at a condition `Q` of the function, the arguments and the caller state,
where the other steps keep `Inv` (`hsteps`), the write of each `let` that passes `l` and `P`
keeps `Inv` (`hwrite`), and `Q` holds at the arguments of each call of a `let` that satisfies `P`
from a state of `Inv` (`hcalls`): the first part of `exec_steps`. For every program, every
condition and every such code. -/
theorem exec_stepsRestrict :
    layoutCheckedLets c l types code = true → LetsHold P code → osetsChecked o code = true →
      Inv state →
      Exec (Source.withCall (Source.withCall (ghostRC (model primitives)) R)
          fun f vs s s' v => R f vs s s' v ∧ Q f vs s) joins state code
        (Source.ExecResult.withCall (Source.withCall (ghostRC (model primitives)) R) _ res) :=
  fun hcode hlets hosets h => (exec_steps hsteps hwrite hcalls hexec hjoins hcode hlets hosets h).1

end Runs

/-- **A run from a state of a condition that the steps keep returns in a state of it**: a run of a
code that `layoutCheckedLets c l types` and `osetsChecked o` accept and whose `let`s satisfy `P`
(`LetsHold P`, also at the code of every join point of `joins`), from a state of `Inv`, returns in
a state of `Inv`, where the other steps keep `Inv` (`hsteps`) and the write of each `let` that
passes `l` and `P` keeps `Inv` (`hwrite`): the second part of `exec_steps`, at the condition
true of the calls. For every program, every condition and every such code. -/
theorem exec_stepsKeep {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {types : List (FVarId × Name)}
    {o : FVarId → Nat → Arg .impure → Bool} {Inv : Runtime.State → Prop}
    {c : FVarId → List (Alt .impure) → Bool} {l : LetDecl .impure → Bool}
    {P : LetDecl .impure → Prop}
    (hsteps : StepsKeep primitives R types o Inv)
    (hwrite : ∀ (d : LetDecl .impure) {s s' : Runtime.State} {v : Runtime.Value}, l d = true →
      P d → EvalLet (Source.withCall (ghostRC (model primitives)) R) s d.type d.value s' v →
      Inv s → Inv (s'.write d.fvarId v))
    {joins : JoinEnv} {code : Code .impure}
    {state final : (Source.withCall (ghostRC (model primitives)) R).State}
    {value : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code
      (.returned value final))
    (hjoins : ∀ j decl, joins j = some decl → funLayoutCheckedLets c l types decl = true ∧
      LetsHold P decl.value ∧ osetsChecked o decl.value = true) :
    layoutCheckedLets c l types code = true → LetsHold P code → osetsChecked o code = true →
      Inv state → Inv final :=
  fun hcode hlets hosets h => (exec_steps (Q := fun _ _ _ => True) hsteps hwrite
    (fun _ _ _ _ _ _ _ _ _ => trivial) hexec hjoins hcode hlets hosets h).2 _ _ rfl

mutual
/-- `LetsHold P` of every code, at a condition `P` of every `let`. -/
theorem LetsHold.of_forall {P : LetDecl .impure → Prop} (h : ∀ d, P d) :
    ∀ code : Code .impure, LetsHold P code
  | .let d k => by simp only [LetsHold]; exact ⟨h d, LetsHold.of_forall h k⟩
  | .jp d k => by simp only [LetsHold]; exact ⟨FunLetsHold.of_forall h d, LetsHold.of_forall h k⟩
  | .cases cs => by simp only [LetsHold]; exact CasesLetsHold.of_forall h cs
  | .oset _ _ _ k _ | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .setTag _ _ k _ | .inc _ _ _ _ k _
    | .dec _ _ _ _ _ k _ | .del _ k _ => by simp only [LetsHold]; exact LetsHold.of_forall h k
  | .fun .. | .jmp .. | .return _ | .unreach _ => by simp only [LetsHold]
  termination_by structural code => code
/-- `LetsHold.of_forall` of a join point. -/
theorem FunLetsHold.of_forall {P : LetDecl .impure → Prop} (h : ∀ d, P d) :
    ∀ decl : FunDecl .impure, FunLetsHold P decl
  | .mk _ _ _ _ b => by simp only [FunLetsHold]; exact LetsHold.of_forall h b
  termination_by structural decl => decl
/-- `LetsHold.of_forall` at a `cases`. -/
theorem CasesLetsHold.of_forall {P : LetDecl .impure → Prop} (h : ∀ d, P d) :
    ∀ cs : Cases .impure, CasesLetsHold P cs
  | .mk _ _ _ ⟨alts⟩ => by
      simp only [CasesLetsHold, AltsLetsHold]
      exact AltListLetsHold.of_forall h alts
  termination_by structural cs => cs
/-- `LetsHold.of_forall` of the alternatives in a list. -/
theorem AltListLetsHold.of_forall {P : LetDecl .impure → Prop} (h : ∀ d, P d) :
    ∀ alts : List (Alt .impure), AltListLetsHold P alts
  | [] => by simp only [AltListLetsHold]
  | a :: alts => by
      simp only [AltListLetsHold]
      exact ⟨AltLetsHold.of_forall h a, AltListLetsHold.of_forall h alts⟩
  termination_by structural alts => alts
/-- `LetsHold.of_forall` of the code of an alternative. -/
theorem AltLetsHold.of_forall {P : LetDecl .impure → Prop} (h : ∀ d, P d) :
    ∀ alt : Alt .impure, AltLetsHold P alt
  | .alt _ _ k _ | .ctorAlt _ k _ | .default k => by
      simp only [AltLetsHold]; exact LetsHold.of_forall h k
  termination_by structural alt => alt
end

/-- `StepsRel o rel`: a relation `rel` of states that composes and holds along the steps of a run
of the impure LCNF in the source model with ghost reference counts other than a call, a `cases`
and a `setTag`: from a state to every state with its heap and its next address, along a
constructor allocation, an object store `oset x[index] := arg` that `o x index arg` accepts (into
the value of `x`), a word store and a byte store. -/
structure StepsRel (o : FVarId → Nat → Arg .impure → Bool)
    (rel : Runtime.State → Runtime.State → Prop) : Prop where
  trans : ∀ {state state' state'' : Runtime.State}, rel state state' → rel state' state'' →
    rel state state''
  ofHeap : ∀ {state state' : Runtime.State}, state'.heap = state.heap →
    state'.next = state.next → rel state state'
  constructorAllocation : ∀ {info : CtorInfo} {fields : List Runtime.Value}
    {state state' : Runtime.State} {result : Runtime.Value},
    ConstructorAllocation info fields state state' result → rel state state'
  objectSet : ∀ {state state' : Runtime.State} {x : FVarId} {index : Nat} {arg : Arg .impure}
    {target value : Runtime.Value}, o x index arg = true → state.read x = some target →
    ObjectSet target index value state state' → rel state state'
  usizeSet : ∀ {state state' : Runtime.State} {target value : Runtime.Value} {index : Nat},
    USizeSet target index value state state' → rel state state'
  scalarSet : ∀ {byteOrder : ByteOrder} {state state' : Runtime.State}
    {target value : Runtime.Value} {index offset : Nat} {type : Expr},
    ScalarSet byteOrder target index offset value type state state' → rel state state'

/-- A relation of `StepsRel` holds from every state to itself. -/
theorem StepsRel.refl {o : FVarId → Nat → Arg .impure → Bool}
    {rel : Runtime.State → Runtime.State → Prop} (h : StepsRel o rel) (state : Runtime.State) :
    rel state state :=
  h.ofHeap rfl rfl

/-- A relation of `StepsRel` holds along a binding of parameters in `ghostRC (model primitives)`:
it writes only locals. -/
theorem StepsRel.bindParams {o : FVarId → Nat → Arg .impure → Bool}
    {rel : Runtime.State → Runtime.State → Prop} (h : StepsRel o rel) {primitives : Primitives}
    {params : List (Param .impure)} {values : List Runtime.Value} {state bound : Runtime.State}
    (hbind : CertiLean.bindParams (ghostRC (model primitives)) params values state = some bound) :
    rel state bound :=
  have ⟨hheap, hnext⟩ := State.heap_next_of_bindParams
    ((bindParams_ghostRC (rt := model primitives) _ _ _).symm.trans hbind)
  h.ofHeap hheap hnext

/-- **A relation of `StepsRel` from a start state is a condition that the steps keep**
(`StepsKeep`): the write of a variable keeps the heap and the next address. For every relation,
every start state, every program and every calls. -/
theorem StepsRel.stepsKeep {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {types : List (FVarId × Name)}
    {o : FVarId → Nat → Arg .impure → Bool} {rel : Runtime.State → Runtime.State → Prop}
    (h : StepsRel o rel) (start : Runtime.State) : StepsKeep primitives R types o (rel start) :=
  ⟨fun _ hs => h.trans hs (h.ofHeap rfl rfl),
    fun ho hx _ hset hs => h.trans hs (h.objectSet ho hx hset),
    fun hset hs => h.trans hs (h.usizeSet hset), fun hset hs => h.trans hs (h.scalarSet hset)⟩

/-- `LayoutsKept` is a relation of `StepsRel` at every object store: each such step keeps the
tag and the field counts of every old cell. -/
theorem LayoutsKept.stepsRel : StepsRel (fun _ _ _ => true) LayoutsKept :=
  ⟨LayoutsKept.trans, fun hheap hnext => LayoutsKept.ofHeap hheap (Nat.le_of_eq hnext.symm),
    LayoutsKept.constructorAllocation, fun _ _ hset => LayoutsKept.objectSet hset,
    LayoutsKept.usizeSet, LayoutsKept.scalarSet⟩

/-- **A run is a step of every relation of `StepsRel`**: a run of a code that
`layoutCheckedLets c l types` and `osetsChecked o` accept (also at the code of every join point
of `joins`) is a step of a relation `rel` of `StepsRel o`, under primitives whose transitions are
steps of `rel` and calls of `R` that are: `exec_stepsKeep` at `rel state` (`StepsRel.stepsKeep`),
every `let` by `evalLet_keeps`. For every program, every relation and every such code. -/
theorem exec_keeps {primitives : Primitives}
    {R : Source.CallRel (ghostRC (model primitives))} {c : FVarId → List (Alt .impure) → Bool}
    {l : LetDecl .impure → Bool} {types : List (FVarId × Name)}
    {o : FVarId → Nat → Arg .impure → Bool} {rel : Runtime.State → Runtime.State → Prop}
    (hrel : StepsRel o rel) (hprims : primitives.Keeps rel)
    (hcall : ∀ f vs (s s' : Runtime.State) v, R f vs s s' v → rel s s')
    {joins : JoinEnv} {code : Code .impure}
    {state final : (Source.withCall (ghostRC (model primitives)) R).State}
    {value : (Source.withCall (ghostRC (model primitives)) R).Value}
    (hexec : Exec (Source.withCall (ghostRC (model primitives)) R) joins state code
      (.returned value final))
    (hjoins : ∀ j decl, joins j = some decl → funLayoutCheckedLets c l types decl = true ∧
      osetsChecked o decl.value = true) :
    layoutCheckedLets c l types code = true → osetsChecked o code = true → rel state final :=
  fun hcode hosets => exec_stepsKeep (P := fun _ => True) (hrel.stepsKeep state)
    (fun _ _ _ _ _ _ hv hs => hrel.trans hs (hrel.trans
      (evalLet_keeps hrel.refl hrel.constructorAllocation hprims
        (fun _ _ _ _ _ _ _ h => hcall _ _ _ _ _ h) hv) (hrel.ofHeap rfl rfl)))
    hexec (fun j decl hj => ⟨(hjoins j decl hj).1, LetsHold.of_forall (fun _ => trivial) _,
      (hjoins j decl hj).2⟩) hcode (LetsHold.of_forall (fun _ => trivial) code) hosets
    (hrel.refl state)

/-- **Every closed call is a step of every relation of `StepsRel`**: every closed call of
`decls` at an external call relation `prim`, under primitives whose transitions are steps of a
relation `rel` of `StepsRel o` and calls of `prim` that are steps of `rel`, when
`layoutCheckedLets c l types` and `osetsChecked o` accept every body of `decls`: by the induction of `closedCall`, a body is entered and left with the heap of the call
(`StepsRel.ofHeap`, `StepsRel.bindParams`) and its run is a step of `rel` (`exec_keeps`). For
every program, every relation and every external call relation. -/
theorem closedCall_keeps {primitives : Primitives} {decls : List (Decl .impure)}
    {c : FVarId → List (Alt .impure) → Bool} {l : LetDecl .impure → Bool}
    {types : List (FVarId × Name)} {o : FVarId → Nat → Arg .impure → Bool}
    {rel : Runtime.State → Runtime.State → Prop} (hrel : StepsRel o rel)
    {prim : Source.CallRel (ghostRC (model primitives))} (hprims : primitives.Keeps rel)
    (hcall : ∀ f vs (s s' : Runtime.State) v, prim f vs s s' v → rel s s')
    (hbodies : ∀ d ∈ decls, ∀ body, d.value = .code body →
      layoutCheckedLets c l types body = true ∧ osetsChecked o body = true)
    {function : Name} {values : List Runtime.Value} {state state' : Runtime.State}
    {value : Runtime.Value}
    (h : Source.closedCall (rt := ghostRC (model primitives)) decls prim
      Source.Model.enter Source.Model.leave function values state state' value) :
    rel state state' :=
  h (fun _ _ (s s' : Runtime.State) _ => rel s s') hcall
    fun d hd body hval _ s _ _ _ hbind hexec =>
      hrel.trans (hrel.trans (hrel.ofHeap (state' := Source.Model.enter s) rfl rfl)
        (hrel.trans (hrel.bindParams hbind)
          (exec_keeps hrel hprims (fun _ _ _ _ _ h => h) hexec
            (fun _ _ h => by simp [JoinEnv.empty] at h) (hbodies d hd body hval).1
            (hbodies d hd body hval).2))) (hrel.ofHeap rfl rfl)

end CertiLean.Source.Ownership.Invariant

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Impure.Semantics

/-!
# Data-valued transfer to the selected case alternative

`selectAlt?_of_forall` transfers a proposition about every alternative of a `cases` node to the
body that `selectAlt?` selects. The readiness families of the simulation are `Type`-valued and
indexed by the alternative list: a value of the family `L` at `alternative :: alternatives` holds a
value of the alternative family `A` at `alternative` and a value of `L` at `alternatives`. For such
families the transfer is a definition by recursion on the list: `findCtorBody?_rec`,
`findDefaultBody?_rec` and `selectAlt?_rec` take the head and tail projections of `L` and the code
projections of `A` at a constructor arm and at a default arm, and return the value of the code family
`P` at the selected body. One definition serves every such family and every program.
-/

@[expose] public section

namespace CertiLean

open Lean.Compiler.LCNF

universe u v w

variable {A : Alt .impure → Sort u} {L : List (Alt .impure) → Sort v}
  {P : Code .impure → Sort w}

/-- The value of `P` at the constructor arm `findCtorBody?` selects, from a value of the list
family `L` at the alternatives. -/
def findCtorBody?_rec
    (head : ∀ {alternative alternatives}, L (alternative :: alternatives) → A alternative)
    (tail : ∀ {alternative alternatives}, L (alternative :: alternatives) → L alternatives)
    (ctorAlt : ∀ {info code}, A (.ctorAlt info code) → P code)
    {tag : Nat} {body : Code .impure} {alternatives : List (Alt .impure)}
    (ready : L alternatives) (selection : findCtorBody? tag alternatives = some body) :
    P body :=
  match alternatives, ready, selection with
  | [], _, selection => absurd selection (by simp [findCtorBody?])
  | .alt _ _ _ impossible :: _, _, _ => False.elim (by cases impossible)
  | .ctorAlt info code :: _, ready, selection =>
      if hit : info.cidx = tag then
        have codeEqual : code = body := by simpa [findCtorBody?, hit] using selection
        codeEqual ▸ ctorAlt (head ready)
      else
        findCtorBody?_rec head tail ctorAlt (tag := tag) (tail ready)
          (by simpa [findCtorBody?, hit] using selection)
  | .default _ :: _, ready, selection =>
      findCtorBody?_rec head tail ctorAlt (tag := tag) (tail ready) (by simpa [findCtorBody?] using selection)

/-- The value of `P` at the default arm `findDefaultBody?` selects, from a value of the list family
`L` at the alternatives. -/
def findDefaultBody?_rec
    (head : ∀ {alternative alternatives}, L (alternative :: alternatives) → A alternative)
    (tail : ∀ {alternative alternatives}, L (alternative :: alternatives) → L alternatives)
    (default : ∀ {code}, A (.default code) → P code)
    {body : Code .impure} {alternatives : List (Alt .impure)}
    (ready : L alternatives) (selection : findDefaultBody? alternatives = some body) :
    P body :=
  match alternatives, ready, selection with
  | [], _, selection => absurd selection (by simp [findDefaultBody?])
  | .alt _ _ _ impossible :: _, _, _ => False.elim (by cases impossible)
  | .ctorAlt _ _ :: _, ready, selection =>
      findDefaultBody?_rec head tail default (tail ready)
        (by simpa [findDefaultBody?] using selection)
  | .default code :: _, ready, selection =>
      have codeEqual : code = body := by simpa [findDefaultBody?] using selection
      codeEqual ▸ default (head ready)

/-- The value of `P` at the body `selectAlt?` selects, from a value of the list family `L` at the
alternatives: the data-valued form of `selectAlt?_of_forall`. -/
def selectAlt?_rec
    (head : ∀ {alternative alternatives}, L (alternative :: alternatives) → A alternative)
    (tail : ∀ {alternative alternatives}, L (alternative :: alternatives) → L alternatives)
    (ctorAlt : ∀ {info code}, A (.ctorAlt info code) → P code)
    (default : ∀ {code}, A (.default code) → P code)
    {tag : Nat} {body : Code .impure} {alternatives : List (Alt .impure)}
    (ready : L alternatives) (selection : selectAlt? tag alternatives = some body) :
    P body :=
  match found : findCtorBody? tag alternatives with
  | some code =>
      have codeEqual : code = body := by simpa [selectAlt?, found] using selection
      codeEqual ▸ findCtorBody?_rec head tail ctorAlt ready found
  | none =>
      findDefaultBody?_rec head tail default ready (by simpa [selectAlt?, found] using selection)

end CertiLean

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Clight

/-!
# A boolean equality of Clight types

`typeBeq` compares two types by structural recursion, so that the kernel evaluates it, and `eq_of_typeBeq` says that
it decides equality. The lowering compares declared locals with it, and linking (`Concrete/Link.lean`) the types of
externals and globals.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open CertiLean.CompCert.V318

mutual
/-- Boolean equality of Clight types. -/
def typeBeq : Clight.CType → Clight.CType → Bool
  | .void, .void => true
  | .int size signedness attr, .int size' signedness' attr' =>
    decide (size = size') && decide (signedness = signedness') && decide (attr = attr')
  | .long signedness attr, .long signedness' attr' =>
    decide (signedness = signedness') && decide (attr = attr')
  | .float size attr, .float size' attr' => decide (size = size') && decide (attr = attr')
  | .pointer element attr, .pointer element' attr' =>
    typeBeq element element' && decide (attr = attr')
  | .array element length attr, .array element' length' attr' =>
    typeBeq element element' && decide (length = length') && decide (attr = attr')
  | .function arguments result convention, .function arguments' result' convention' =>
    typesBeq arguments arguments' && typeBeq result result' && decide (convention = convention')
  | .struct name attr, .struct name' attr' => decide (name = name') && decide (attr = attr')
  | .union name attr, .union name' attr' => decide (name = name') && decide (attr = attr')
  | _, _ => false
/-- Boolean equality of lists of Clight types. -/
def typesBeq : List Clight.CType → List Clight.CType → Bool
  | [], [] => true
  | type :: types, type' :: types' => typeBeq type type' && typesBeq types types'
  | _, _ => false
end

/-- `typeBeq` decides equality. -/
theorem eq_of_typeBeq :
    ∀ {type type' : Clight.CType}, typeBeq type type' = true → type = type' := by
  intro type
  induction type using Clight.CType.rec
    (motive_2 := fun types => ∀ {types'}, typesBeq types types' = true → types = types') with
  | void | int | long | float => intro type' h; cases type' <;> simp_all [typeBeq]
  | pointer _ _ ih =>
    intro type' h; cases type' <;> simp [typeBeq] at h; rw [ih h.1, h.2]
  | array _ _ _ ih =>
    intro type' h; cases type' <;> simp [typeBeq] at h; rw [ih h.1.1, h.1.2, h.2]
  | function _ _ _ ih ih' =>
    intro type' h; cases type' <;> simp [typeBeq] at h; rw [ih h.1.1, ih' h.1.2, h.2]
  | struct | union => intro type' h; cases type' <;> simp_all [typeBeq]
  | nil => rename_i types' h; cases types' <;> simp_all [typesBeq]
  | cons _ _ ih ih' =>
    rename_i types' h; cases types' <;> simp [typesBeq] at h; rw [ih h.1, ih' h.2]

end CertiLean.Source.Claim

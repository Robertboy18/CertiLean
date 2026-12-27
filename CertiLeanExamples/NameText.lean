/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all Init.Data.String.Substring
import all Init.Data.String.Slice.Pattern
import all Init.Data.ToString.Name
import all Lean.Data.Name
import all Init.Prelude
public import Lean.Setup

/-!
# `Name.toString` on plain names, in the kernel

The C file header written by Lean's emitter prints the module name and every
import with `toString`. Lean 4.37's `Name.toString` decides for each string
component whether to escape it with `«»`. That decision calls the `partial`
function `needsNoEscapeAsciiRest`, and the escape flag itself depends on the
opaque `String.Internal.contains`, so the kernel cannot evaluate `toString` on a
name with a string component.

For a component that starts with an identifier character and continues with
identifier characters the decision has one outcome whatever the partial
function returns: the second disjunct of `needsNoEscape` holds. `plain` checks
this for every component, and the kernel evaluates it. `toString_eq` proves that
`toString` then agrees with `Name.toStringWithSep "." false`, which joins the
components with dots and which the kernel evaluates.
-/

@[expose] public section

namespace CertiLean.EndToEnd.NameText

open Lean

/-- The characters of `s` after the first, as `Name.escapePart` scans them. -/
def tailChars (s : String) : List Char :=
  ((s.toRawSubstring.drop 1).toSlice?.get!).copy.toList

/-- `Name.toString` prints the component `s` as it is. -/
def plainPart (s : String) : Bool :=
  decide (s.utf8ByteSize > 0) && isIdFirst s.front && (tailChars s).all isIdRest

/-- Every string component of the name is a `plainPart`. -/
def plain : Name → Bool
  | .anonymous => true
  | .str parent s => plain parent && plainPart s
  | .num parent _ => plain parent

/--
For a `plainPart` component `s`, `Name.escapePart s` (with `force := false`) returns `s`
unescaped: the second disjunct of `needsNoEscape` holds, whatever the partial
`needsNoEscapeAsciiRest` returns.
-/
theorem escapePart_eq {s : String} (part : plainPart s = true) :
    Name.escapePart s = some s := by
  simp only [plainPart, Bool.and_eq_true, decide_eq_true_eq] at part
  obtain ⟨⟨nonempty, first⟩, rest⟩ := part
  unfold Name.escapePart
  split
  · split
    · rfl
    · next escaped =>
        exact (escaped (Bool.and_eq_true_iff.mpr ⟨rfl, Bool.or_eq_true_iff.mpr
          (Or.inr (Bool.and_eq_true_iff.mpr
            ⟨first, String.Slice.all_bool_eq.trans rest⟩))⟩)).elim
  · next empty => exact absurd nonempty empty

/--
On a plain name the escape flag does not change `Name.toStringWithSep`, for
the token test `fun _ => false` that `Name.toString` passes.
-/
theorem toStringWithSep_eq (escape : Bool) :
    ∀ (name : Name), plain name = true →
      Name.toStringWithSep "." escape name (fun _ => false) =
        Name.toStringWithSep "." false name (fun _ => false)
  | .anonymous, _ => rfl
  | .num .anonymous _, _ => rfl
  | .num (.str parent s) value, isPlain => by
      rw [Name.toStringWithSep.eq_def, Name.toStringWithSep.eq_def (n := .num _ value)]
      simp only
      rw [toStringWithSep_eq escape (.str parent s) isPlain]
  | .num (.num parent index) value, isPlain => by
      rw [Name.toStringWithSep.eq_def, Name.toStringWithSep.eq_def (n := .num _ value)]
      simp only
      rw [toStringWithSep_eq escape (.num parent index) isPlain]
  | .str .anonymous s, isPlain => by
      simp only [plain, Bool.true_and] at isPlain
      cases escape
      · rfl
      · show (Name.escapePart s false).getD s = s
        rw [escapePart_eq isPlain]
        rfl
  | .str (.str parent part) s, isPlain => by
      rw [plain.eq_2, Bool.and_eq_true] at isPlain
      rw [Name.toStringWithSep.eq_4 "." escape _ (.str parent part) s Name.noConfusion,
        Name.toStringWithSep.eq_4 "." false _ (.str parent part) s Name.noConfusion]
      simp only [Bool.and_false, Bool.false_eq_true, ite_false]
      rw [toStringWithSep_eq escape (.str parent part) isPlain.1]
      congr 1
      cases escape
      · rfl
      · show (Name.escapePart s false).getD s = s
        rw [escapePart_eq isPlain.2]
        rfl
  | .str (.num parent index) s, isPlain => by
      rw [plain.eq_2, Bool.and_eq_true] at isPlain
      rw [Name.toStringWithSep.eq_4 "." escape _ (.num parent index) s Name.noConfusion,
        Name.toStringWithSep.eq_4 "." false _ (.num parent index) s Name.noConfusion]
      simp only [Bool.and_false, Bool.false_eq_true, ite_false]
      rw [toStringWithSep_eq escape (.num parent index) isPlain.1]
      congr 1
      cases escape
      · rfl
      · show (Name.escapePart s false).getD s = s
        rw [escapePart_eq isPlain.2]
        rfl

/-- `toString` on a plain name joins its components with dots. -/
theorem toString_eq {name : Name} (isPlain : plain name = true) :
    toString name = Name.toStringWithSep "." false name (fun _ => false) :=
  toStringWithSep_eq _ name isPlain

/-- `toString` on an import, as `Lean.Setup` defines it. -/
theorem toString_import (imported : Import) :
    toString imported =
      (if imported.isExported then "public " else "") ++
        (if imported.isMeta then "meta " else "") ++ "import " ++
        (if imported.importAll then "all " else "") ++ toString imported.module :=
  rfl

end CertiLean.EndToEnd.NameText

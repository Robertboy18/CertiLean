/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.Utf8
public import Lean.Compiler.LCNF.Types

import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Compiler.LCNF.Types
import all Lean.Data.Name
import all Lean.Expr

/-!
# Name comparisons by UTF-8 bytes

The checks that the entry certificates evaluate (`EntryCheck.typeCheck`, the lexical checks of
`Fragment`) compare `Lean.Name`s and `Lean.FVarId`s. Lean's `Name.beq` compares the string
components by `String.decEq`, which is slow to evaluate by conversion (see `Utf8`). This module
gives the same comparisons with the string components compared by their UTF-8 bytes:

* `Name.bytesEq`, by recursion on the two names, with `Name.bytesEq_eq` (it is `Name.beq`, which compiled code runs)
  and `Name.bytesEq_iff` (it decides equality);
* `FVarId.bytesBEq`, the boolean equality of free variable identifiers by `Name.bytesEq`, with
  `FVarId.bytesBEq_eq` (it is the default `BEq FVarId`), `FVarId.contains_bytesBEq`
  (`List.contains` with it is `List.contains` with the default one) and the instance `FVarId.bytesLawfulBEq` (it is
  lawful), so that a check that uses it as a local instance is proved sound by the lemmas of the default instance;
* `Name.bytesBEq` and `Name.bytesDecEq`, the boolean and the decidable equality of names by
  `Name.bytesEq`, with `Name.bytesBEq_eq` (it is `Lean.Name.instBEq`), `Name.bytesDecEq_eq` (it is
  `Lean.Name.instDecidableEq`) and the instance `Name.bytesLawfulBEq` (it is lawful): a definition
  that makes them local instances decides `n == m`, `n = m`, `n ∈ l`, `List.contains`, `List.find?`
  by `==` and `List.Nodup` on names by bytes, with the text of the definition unchanged, and has its
  default-instance form by the rewrites `Name.bytesBEq_eq` and `Name.bytesDecEq_eq`;
* `Expr.bytesIsConstOf` and `Name.bytesIsPrefixOf`, `Lean.Expr.isConstOf` and `Lean.Name.isPrefixOf` with the name
  comparisons by `Name.bytesBEq`, with `Expr.bytesIsConstOf_eq` and `Name.bytesIsPrefixOf_eq` (they are Lean's);
* `Expr.bytesIsAppOf`, `Expr.bytesIsVoid` and `Expr.bytesIsErased`, `Lean.Expr.isAppOf` and the LCNF tests
  `Lean.Expr.isVoid` and `Lean.Expr.isErased` with the name comparison by `Name.bytesBEq`, with `Expr.bytesIsAppOf_eq`,
  `Expr.bytesIsVoid_eq` and `Expr.bytesIsErased_eq` (they are Lean's);
* `Name.bytesToString` and `Import.bytesToString`, `toString` on names and on imports as Lean prints them, with the
  string and name comparisons that decide whether to escape the components (`Lean.Name.isInaccessibleUserName`,
  `Lean.Name.hasMacroScopes` and the test for the hole `_`) by UTF-8 bytes (`Name.bytesIsInaccessibleUserName`,
  `Name.bytesHasMacroScopes`, `Name.bytesText`), with `Name.bytesToString_eq` (it is `Lean.Name.instToString`) and
  `Import.bytesToString_eq` (it is `Lean.instToStringImport`), and the `simp` forms `Name.toString_bytesToString` and
  `Import.toString_bytesToString`. The escape decision itself (`Lean.Name.escapePart`, through
  `Lean.Name.toStringWithSep`) is Lean's: it compares characters and calls the `partial` function
  `needsNoEscapeAsciiRest`, and compares no two strings.
-/

@[expose] public section

namespace CertiLean.EmitC.Utf8

open Lean

/-- The equality of two names, the string components compared by their UTF-8 bytes and the numeric ones by `Nat.beq`, from
the last component on, up to the first one in which they differ. It is written with recursors: a kernel evaluation takes
three recursor steps for each pair of components besides the comparison of the components. -/
noncomputable def Name.bytesEq : Name → Name → Bool :=
  Name.rec (motive := fun _ => Name → Bool)
    (Name.rec (motive := fun _ => Bool) true (fun _ _ _ => false) (fun _ _ _ => false))
    (fun _ leftString next => Name.rec (motive := fun _ => Bool) false
      (fun right rightString _ => Bool.rec (motive := fun _ => Bool) false (next right)
        (equalBytes (bytes leftString) (bytes rightString)))
      (fun _ _ _ => false))
    (fun _ leftNumber next => Name.rec (motive := fun _ => Bool) false (fun _ _ _ => false)
      (fun right rightNumber _ => Bool.rec (motive := fun _ => Bool) false (next right)
        (Nat.beq leftNumber rightNumber)))

/-- `Name.bytesEq` of two names that end in a string. -/
theorem Name.bytesEq_str (left right : Name) (leftString rightString : String) :
    Name.bytesEq (.str left leftString) (.str right rightString) =
      (equalBytes (bytes leftString) (bytes rightString) && Name.bytesEq left right) := by
  show Bool.rec (motive := fun _ => Bool) false (Name.bytesEq left right)
    (equalBytes (bytes leftString) (bytes rightString)) = _
  cases equalBytes (bytes leftString) (bytes rightString) <;> rfl

/-- `Name.bytesEq` of two names that end in a number. -/
theorem Name.bytesEq_num (left right : Name) (leftNumber rightNumber : Nat) :
    Name.bytesEq (.num left leftNumber) (.num right rightNumber) =
      (leftNumber == rightNumber && Name.bytesEq left right) := by
  show Bool.rec (motive := fun _ => Bool) false (Name.bytesEq left right) (Nat.beq leftNumber rightNumber) = _
  rw [natBeq_eq]
  cases leftNumber == rightNumber <;> rfl

/-- The byte comparison `Name.bytesEq` is `Name.beq`, which compiled code runs in its place. -/
@[csimp]
theorem Name.bytesEq_eq : Name.bytesEq = Name.beq := by
  funext left right
  induction left generalizing right with
  | anonymous => cases right <;> rfl
  | str left leftString same =>
      cases right with
      | anonymous | num => rfl
      | str right rightString =>
          rw [Name.bytesEq_str, same, Name.beq, equalBytes_eq, decideBytes, Bool.beq_eq_decide_eq]
          simp only [bytes_inj]
  | num left leftNumber same =>
      cases right with
      | anonymous | str => rfl
      | num right rightNumber => rw [Name.bytesEq_num, same, Name.beq]

/-- `Name.bytesEq` decides the equality of names. -/
theorem Name.bytesEq_iff {left right : Name} : Name.bytesEq left right = true ↔ left = right := by
  rw [Name.bytesEq_eq]
  exact Name.beq_iff_eq

/-- The boolean equality of free variable identifiers by `Name.bytesEq`. -/
@[instance_reducible]
def FVarId.bytesBEq : BEq FVarId where
  beq left right := Name.bytesEq left.name right.name

/-- The byte comparison `FVarId.bytesBEq` is the default boolean equality of free variable
identifiers. -/
theorem FVarId.bytesBEq_eq : FVarId.bytesBEq = instBEqFVarId := by
  unfold FVarId.bytesBEq
  rw [Name.bytesEq_eq]
  rfl

/-- The boolean equality `FVarId.bytesBEq` of free variable identifiers is lawful, so that the lemmas about a lawful
`==` (`beq_iff_eq`, `List.lookup` and `List.contains` facts) apply to it. -/
instance FVarId.bytesLawfulBEq : @LawfulBEq FVarId FVarId.bytesBEq :=
  letI := FVarId.bytesBEq
  { eq_of_beq := fun {left right} same => by
      cases left
      cases right
      exact congrArg FVarId.mk (Name.bytesEq_iff.mp same)
    rfl := fun {_} => Name.bytesEq_iff.mpr rfl }

/-- `List.contains` with `FVarId.bytesBEq` is `List.contains` with the default boolean equality. -/
@[simp]
theorem FVarId.contains_bytesBEq (bound : List FVarId) (fvarId : FVarId) :
    @List.contains FVarId FVarId.bytesBEq bound fvarId = bound.contains fvarId := by
  rw [FVarId.bytesBEq_eq]

/-- The boolean equality of names by `Name.bytesEq`, for a local instance. -/
@[instance_reducible]
def Name.bytesBEq : BEq Name where
  beq := Name.bytesEq

/-- The byte comparison `Name.bytesBEq` is the default boolean equality `Lean.Name.instBEq` of names. -/
theorem Name.bytesBEq_eq : Name.bytesBEq = Lean.Name.instBEq := by
  unfold Name.bytesBEq
  rw [Name.bytesEq_eq]
  rfl

/-- The boolean equality `Name.bytesBEq` of names is lawful, so that the lemmas about a lawful `==` (`beq_iff_eq`,
`List.contains_iff_mem`, the decision of `n ∈ l` by `List.instDecidableMemOfLawfulBEq`) apply to it. -/
instance Name.bytesLawfulBEq : @LawfulBEq Name Name.bytesBEq := by
  rw [Name.bytesBEq_eq]
  infer_instance

/-- The decidable equality of names by `Name.bytesEq`, for a local instance. -/
@[instance_reducible]
def Name.bytesDecEq : DecidableEq Name := fun left right =>
  match same : Name.bytesEq left right with
  | true => isTrue (Name.bytesEq_iff.mp same)
  | false => isFalse fun equal => Bool.false_ne_true (same.symm.trans (Name.bytesEq_iff.mpr equal))

/-- The byte decision `Name.bytesDecEq` is the default decidable equality `Lean.Name.instDecidableEq` of names. -/
theorem Name.bytesDecEq_eq : Name.bytesDecEq = Lean.Name.instDecidableEq := by
  funext left right
  exact Subsingleton.elim _ _


section ByteComparisons

attribute [local instance high] decEq
attribute [-instance] String.instLinearOrderPackage

/-- `Lean.Name.isInaccessibleUserName` with the string comparison by UTF-8 bytes (`decEq`): whether the last string
component of the name contains `✝` or is `_inaccessible`. -/
def Name.bytesIsInaccessibleUserName : Name → Bool
  | .str _ s => (String.Internal.contains s '✝') || s == "_inaccessible"
  | .num p _ => Name.bytesIsInaccessibleUserName p
  | _ => false

/-- `Lean.Name.hasMacroScopes` with the string comparison by UTF-8 bytes (`decEq`): whether the last string component
of the name is `_hyg`. -/
def Name.bytesHasMacroScopes : Name → Bool
  | .str _ s => s == "_hyg"
  | .num p _ => Name.bytesHasMacroScopes p
  | _ => false

end ByteComparisons

/-- The byte test `Name.bytesIsInaccessibleUserName` is `Lean.Name.isInaccessibleUserName`. -/
theorem Name.bytesIsInaccessibleUserName_eq :
    Name.bytesIsInaccessibleUserName = Lean.Name.isInaccessibleUserName := by
  funext name
  induction name with
  | anonymous => rfl
  | str parent s =>
    rw [Name.bytesIsInaccessibleUserName, Lean.Name.isInaccessibleUserName, beq_eq]
  | num parent index inner =>
    simp only [Name.bytesIsInaccessibleUserName, Lean.Name.isInaccessibleUserName, inner]

/-- The byte test `Name.bytesHasMacroScopes` is `Lean.Name.hasMacroScopes`. -/
theorem Name.bytesHasMacroScopes_eq : Name.bytesHasMacroScopes = Lean.Name.hasMacroScopes := by
  funext name
  induction name with
  | anonymous => rfl
  | str parent s =>
    rw [Name.bytesHasMacroScopes, Lean.Name.hasMacroScopes, beq_eq]
  | num parent index inner =>
    simp only [Name.bytesHasMacroScopes, Lean.Name.hasMacroScopes, inner]

section ByteComparisons

attribute [local instance high] Name.bytesBEq

/-- `Lean.Expr.isConstOf` with the name comparison by UTF-8 bytes (`Name.bytesBEq`): whether the expression is the
constant `name`, at any universe levels. -/
def Expr.bytesIsConstOf : Expr → Name → Bool
  | .const constant _, name => constant == name
  | _, _ => false

/-- `Lean.Name.isPrefixOf` with the name comparison by UTF-8 bytes (`Name.bytesBEq`): whether `pre` is `name` or one
of its prefixes, the names obtained by dropping last components. -/
def Name.bytesIsPrefixOf : Name → Name → Bool
  | pre, .anonymous => pre == .anonymous
  | pre, name@(.num parent _) => pre == name || Name.bytesIsPrefixOf pre parent
  | pre, name@(.str parent _) => pre == name || Name.bytesIsPrefixOf pre parent

end ByteComparisons

/-- The byte test `Expr.bytesIsConstOf` is `Lean.Expr.isConstOf`. -/
theorem Expr.bytesIsConstOf_eq : Expr.bytesIsConstOf = Lean.Expr.isConstOf := by
  funext expression name
  cases expression <;> first
    | rfl
    | (rw [Expr.bytesIsConstOf, Lean.Expr.isConstOf, Name.bytesBEq_eq])

/-- The byte test `Name.bytesIsPrefixOf` is `Lean.Name.isPrefixOf`. -/
theorem Name.bytesIsPrefixOf_eq : Name.bytesIsPrefixOf = Lean.Name.isPrefixOf := by
  funext pre name
  induction name with
  | anonymous =>
    rw [Name.bytesIsPrefixOf, Lean.Name.isPrefixOf, Name.bytesBEq_eq]
  | str parent s inner =>
    rw [Name.bytesIsPrefixOf, Lean.Name.isPrefixOf, Name.bytesBEq_eq, inner]
  | num parent index inner =>
    rw [Name.bytesIsPrefixOf, Lean.Name.isPrefixOf, Name.bytesBEq_eq, inner]

section ByteComparisons

attribute [local instance high] Name.bytesBEq

/-- `Lean.Expr.isAppOf` with the name comparison by UTF-8 bytes (`Name.bytesBEq`): whether the head of the application
`expression` (`Lean.Expr.getAppFn`) is the constant `name`, at any universe levels. -/
def Expr.bytesIsAppOf (expression : Expr) (name : Name) : Bool :=
  match expression.getAppFn with
  | .const constant _ => constant == name
  | _ => false

end ByteComparisons

/-- The byte test `Expr.bytesIsAppOf` is `Lean.Expr.isAppOf`. -/
theorem Expr.bytesIsAppOf_eq : Expr.bytesIsAppOf = Lean.Expr.isAppOf := by
  funext expression name
  unfold Expr.bytesIsAppOf Lean.Expr.isAppOf
  rw [Name.bytesBEq_eq]
  generalize expression.getAppFn = head
  cases head <;> rfl

/-- `Lean.Expr.isVoid` with the name comparison by UTF-8 bytes (`Expr.bytesIsAppOf`): whether the head of the
application `expression` is the constant `lcVoid`, the type of the void values of LCNF. -/
def Expr.bytesIsVoid (expression : Expr) : Bool :=
  Expr.bytesIsAppOf expression ``lcVoid

/-- `Lean.Expr.isErased` with the name comparison by UTF-8 bytes (`Expr.bytesIsAppOf`): whether the head of the
application `expression` is the constant `lcErased`, the type of the erased values of LCNF. -/
def Expr.bytesIsErased (expression : Expr) : Bool :=
  Expr.bytesIsAppOf expression ``lcErased

/-- The byte test `Expr.bytesIsVoid` is `Lean.Expr.isVoid`. -/
theorem Expr.bytesIsVoid_eq : Expr.bytesIsVoid = Lean.Expr.isVoid := by
  funext expression
  rw [Expr.bytesIsVoid, Expr.bytesIsAppOf_eq]
  rfl

/-- The byte test `Expr.bytesIsErased` is `Lean.Expr.isErased`. -/
theorem Expr.bytesIsErased_eq : Expr.bytesIsErased = Lean.Expr.isErased := by
  funext expression
  rw [Expr.bytesIsErased, Expr.bytesIsAppOf_eq]
  rfl

section ByteComparisons

attribute [local instance high] Name.bytesBEq

/-- `toString` on the name `n` as Lean prints it (`Lean.Name.toString` with escaping on), with the name and string
comparisons of the escape flag by UTF-8 bytes: the components joined by `.` by `Lean.Name.toStringWithSep`, which
escapes a component with `«»` as Lean does unless the flag is off, and the flag is off when the name is inaccessible
(`Name.bytesIsInaccessibleUserName`), has macro scopes (`Name.bytesHasMacroScopes`) or is pseudo-syntax (the hole `_`,
compared by `Name.bytesBEq`, or a first component that starts with `#` or `?`). -/
def Name.bytesText (n : Name) : String :=
  Lean.Name.toStringWithSep "."
    (true && !Name.bytesIsInaccessibleUserName n && !Name.bytesHasMacroScopes n && !maybePseudoSyntax) n
    (fun _ => false)
where
  maybePseudoSyntax :=
    if n == `_ then
      true
    else if let .str _ s := n.getRoot then
      "#".isPrefixOf s || "?".isPrefixOf s
    else
      false

end ByteComparisons

/-- `Name.bytesText` is Lean's `toString` on names, at every name. -/
theorem Name.bytesText_eq (n : Name) : Name.bytesText n = toString n := by
  unfold Name.bytesText Name.bytesText.maybePseudoSyntax
  rw [Name.bytesIsInaccessibleUserName_eq, Name.bytesHasMacroScopes_eq, Name.bytesBEq_eq]
  rfl

/-- `toString` on names by `Name.bytesText`, for a local instance. -/
@[instance_reducible]
def Name.bytesToString : ToString Name where
  toString := Name.bytesText

/-- The byte `toString` `Name.bytesToString` is Lean's `Lean.Name.instToString`. -/
theorem Name.bytesToString_eq : Name.bytesToString = Lean.Name.instToString := by
  unfold Name.bytesToString
  rw [show Name.bytesText = fun n => toString n from funext Name.bytesText_eq]

/-- `toString` by `Name.bytesToString` is Lean's `toString` on names. -/
@[simp]
theorem Name.toString_bytesToString (n : Name) : @toString Name Name.bytesToString n = toString n :=
  Name.bytesText_eq n

section ByteComparisons

attribute [local instance high] Name.bytesToString

/-- `toString` on imports as Lean prints them (`Lean.instToStringImport`), with the module name printed by
`Name.bytesToString`, for a local instance. -/
@[instance_reducible]
def Import.bytesToString : ToString Import := ⟨fun imp =>
  s!"{if imp.isExported then "public " else ""}{if imp.isMeta then "meta " else ""}import \
    {if imp.importAll then "all " else ""}{imp.module}"⟩

end ByteComparisons

/-- The byte `toString` `Import.bytesToString` is Lean's `Lean.instToStringImport`. -/
theorem Import.bytesToString_eq : Import.bytesToString = Lean.instToStringImport := by
  unfold Import.bytesToString
  rw [Name.bytesToString_eq]
  rfl

/-- `toString` by `Import.bytesToString` is Lean's `toString` on imports. -/
@[simp]
theorem Import.toString_bytesToString (imported : Import) :
    @toString Import Import.bytesToString imported = toString imported := by
  rw [Import.bytesToString_eq]

end CertiLean.EmitC.Utf8

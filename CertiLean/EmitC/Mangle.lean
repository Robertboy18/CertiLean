/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Eqns

public import CertiLean.Base.Utf8
public import Lean.Compiler.NameMangling
public import Lean.Elab.Command

import all Init.Data.Repr
import all Lean.Compiler.NameMangling

/-!
# Kernel-evaluable name mangling

Lean 4.37 mangles names with `String.mangleAux` and `checkDisambiguation`,
which recurse on `String.Pos` by well-founded recursion. The kernel cannot
unfold them, so no transparent emitter stage that names a C local or a module
initializer can be evaluated by the kernel when it calls `Name.mangle`.

This module transcribes the same algorithm by structural recursion on the
character list of each string component, which the kernel evaluates.
`name_eq` proves that the transcription is Lean's `Name.mangle`, and
`moduleInitializationFunctionName_eq` does the same for
`mkModuleInitializationFunctionName`. The upstream definitions are private to
`Lean.Compiler.NameMangling`; `expose_pinned_name_mangling` gives them and their
unfolding equations public names, so a renamed or removed upstream definition
fails this module.
-/

@[expose] public section

namespace CertiLean.EmitC.Mangle

open Lean

namespace Upstream

open Lean Meta Elab Command in
/--
Add an `abbrev` alias for each private Lean 4.37 mangling definition, and an
`eq_def` theorem for each recursive one, restated over the aliases.
-/
elab "expose_pinned_name_mangling" : command => do
  let mod := `Lean.Compiler.NameMangling
  let defs : Array (Name × Name) := #[
    (`String.mangleAux, `CertiLean.EmitC.Mangle.Upstream.mangleAux),
    (`Lean.checkLowerHex, `CertiLean.EmitC.Mangle.Upstream.checkLowerHex),
    (`Lean.checkDisambiguation, `CertiLean.EmitC.Mangle.Upstream.checkDisambiguation),
    (`Lean.needDisambiguation, `CertiLean.EmitC.Mangle.Upstream.needDisambiguation),
    (`Lean.Name.mangleAux, `CertiLean.EmitC.Mangle.Upstream.nameAux),
    (`String.pushHex, `CertiLean.EmitC.Mangle.Upstream.pushHex)]
  let mut replacements : Array (Name × Name) := #[]
  for (user, alias) in defs do
    let source := mkPrivateNameCore mod user
    let some information := (← getEnv).find? source
      | throwError "pinned mangling definition is unavailable: {user}"
    liftCoreM <| addAndCompile <| .defnDecl {
      name := alias
      levelParams := information.levelParams
      type := information.type
      value := .const source (information.levelParams.map Level.param)
      hints := .abbrev
      safety := .safe }
    replacements := replacements.push (source, alias)
  let rename (e : Expr) : Expr := e.replace fun
    | .const n us => (replacements.find? (·.1 == n)).map fun (_, a) => .const a us
    | _ => none
  for (user, alias) in defs do
    if user == `String.pushHex then continue
    let source := mkPrivateNameCore mod user
    let some equation ← liftTermElabM <| getUnfoldEqnFor? source (nonRec := true)
      | throwError "pinned mangling equation is unavailable: {user}"
    let some information := (← getEnv).find? equation
      | throwError "missing equation {equation}"
    liftCoreM <| addDecl <| .thmDecl {
      name := alias ++ `eq_def
      levelParams := information.levelParams
      type := rename information.type
      value := .const equation (information.levelParams.map Level.param) }

expose_pinned_name_mangling

end Upstream

/-- `String.mangleAux` on the characters that remain after a position. -/
def chars : List Char → String → String
  | [], r => r
  | c :: rest, r =>
      if c.isAlpha || c.isDigit then
        chars rest (r.push c)
      else if c = '_' then
        chars rest (r ++ "__")
      else if c.toNat < 0x100 then
        chars rest (Upstream.pushHex 2 c.val (r ++ "_x"))
      else if c.toNat < 0x10000 then
        chars rest (Upstream.pushHex 4 c.val (r ++ "_u"))
      else
        chars rest (Upstream.pushHex 8 c.val (r ++ "_U"))

/-- `String.Internal.mangle`. -/
def string (s : String) : String :=
  chars s.toList ""

/-- `checkLowerHex` on the characters that remain after a position. -/
def checkLowerHex : Nat → List Char → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, ch :: rest =>
      (ch.isDigit || (ch.val >= 97 && ch.val <= 102)) &&
        checkLowerHex k rest

/-- `checkDisambiguation` on the characters that remain after a position. -/
def checkDisambiguation : List Char → Bool
  | [] => true
  | b :: rest =>
      if b = '_' then
        checkDisambiguation rest
      else if b = 'x' then
        checkLowerHex 2 rest
      else if b = 'u' then
        checkLowerHex 4 rest
      else if b = 'U' then
        checkLowerHex 8 rest
      else if b.val >= 48 && b.val <= 57 then
        true
      else
        false

/-- `needDisambiguation`. -/
def needDisambiguation (prev : Name) (next : String) : Bool :=
  (match prev with
    | .str _ s => s.toList.getLast? == some '_'
    | _ => false) ||
    checkDisambiguation next.toList

/-- `Name.mangleAux`. -/
def nameAux : Name → String
  | .anonymous => ""
  | .str p s =>
      let m := string s
      match p with
      | .anonymous =>
          if checkDisambiguation m.toList then "00" ++ m else m
      | p =>
          nameAux p ++
            (if needDisambiguation p m then "_00" else "_") ++ m
  | .num p n =>
      match p with
      | .anonymous => n.repr ++ "_"
      | p => nameAux p ++ "_" ++ n.repr ++ "_"

/-- `Name.mangle`. -/
def name (n : Name) (pre : String := "l_") : String :=
  pre ++ nameAux n

/-- `mkModuleInitializationStem`. -/
def moduleInitializationStem
    (moduleName : Name) (pkg? : Option PkgId := none) : String :=
  let pre := pkg?.elim "" (fun pkg => string pkg ++ "_")
  name moduleName pre

/-- `mkModuleInitializationFunctionName`. -/
def moduleInitializationFunctionName
    (moduleName : Name)
    (pkg? : Option PkgId := none)
    (phases : IRPhases := .all) : String :=
  mkModuleInitializationPrefix phases ++ "initialize_" ++
    moduleInitializationStem moduleName pkg?





/-- If `pos` splits `s` into `t` and `u` with `u.toList = cs`, then `Upstream.mangleAux s pos r` (Lean's
`String.mangleAux`) equals `chars cs r`. -/
theorem chars_eq (s : String) :
    ∀ (cs : List Char) (pos : s.Pos) (t u r : String),
      u.toList = cs → pos.Splits t u →
        Upstream.mangleAux s pos r = chars cs r
  | [], pos, t, u, r, toList_eq, splits => by
      have u_eq : u = "" := String.toList_eq_nil_iff.mp toList_eq
      have end_eq : pos = s.endPos := splits.eq_endPos_iff.mpr u_eq
      rw [Upstream.mangleAux.eq_def]
      simp only [end_eq, dite_true, chars]
  | c :: cs, pos, t, u, r, toList_eq, splits => by
      have u_eq : u = String.singleton c ++ String.ofList cs := by
        rw [← String.ofList_cons, ← toList_eq, String.ofList_toList]
      subst u_eq
      have nextSplits := splits.next
      have get_eq : pos.get splits.ne_endPos_of_singleton = c :=
        nextSplits.get_eq_of_singleton
      have ih := fun r' =>
        chars_eq s cs (pos.next splits.ne_endPos_of_singleton)
          (t ++ String.singleton c) (String.ofList cs) r'
          String.toList_ofList nextSplits
      rw [Upstream.mangleAux.eq_def]
      simp only [splits.ne_endPos_of_singleton, dite_false, get_eq, ih, chars]

/-- `string s` equals Lean's `String.Internal.mangle s`. -/
theorem string_eq (s : String) : string s = String.Internal.mangle s :=
  (chars_eq s s.toList s.startPos "" s "" rfl (String.splits_startPos s)).symm


/-- If `pos` splits `s` into `t` and `u` with `u.toList = cs`, then `Upstream.checkLowerHex k s pos` equals
`checkLowerHex k cs`. -/
theorem checkLowerHex_eq (s : String) :
    ∀ (k : Nat) (cs : List Char) (pos : s.Pos) (t u : String),
      u.toList = cs → pos.Splits t u →
        Upstream.checkLowerHex k s pos = checkLowerHex k cs
  | 0, cs, pos, t, u, _, _ => by
      rw [Upstream.checkLowerHex.eq_def]
      cases cs <;> rfl
  | k + 1, [], pos, t, u, toList_eq, splits => by
      have end_eq : pos = s.endPos :=
        splits.eq_endPos_iff.mpr (String.toList_eq_nil_iff.mp toList_eq)
      rw [Upstream.checkLowerHex.eq_def]
      simp only [end_eq, dite_true, checkLowerHex]
  | k + 1, c :: cs, pos, t, u, toList_eq, splits => by
      have u_eq : u = String.singleton c ++ String.ofList cs := by
        rw [← String.ofList_cons, ← toList_eq, String.ofList_toList]
      subst u_eq
      have nextSplits := splits.next
      have get_eq : pos.get splits.ne_endPos_of_singleton = c :=
        nextSplits.get_eq_of_singleton
      have ih :=
        checkLowerHex_eq s k cs (pos.next splits.ne_endPos_of_singleton)
          (t ++ String.singleton c) (String.ofList cs)
          String.toList_ofList nextSplits
      rw [Upstream.checkLowerHex.eq_def]
      simp only [splits.ne_endPos_of_singleton, dite_false, get_eq, ih,
        checkLowerHex]

/-- If `pos` splits `s` into `t` and `u` with `u.toList = cs`, then `Upstream.checkDisambiguation s pos` equals
`checkDisambiguation cs`. -/
theorem checkDisambiguation_eq (s : String) :
    ∀ (cs : List Char) (pos : s.Pos) (t u : String),
      u.toList = cs → pos.Splits t u →
        Upstream.checkDisambiguation s pos = checkDisambiguation cs
  | [], pos, t, u, toList_eq, splits => by
      have end_eq : pos = s.endPos :=
        splits.eq_endPos_iff.mpr (String.toList_eq_nil_iff.mp toList_eq)
      rw [Upstream.checkDisambiguation.eq_def]
      simp only [end_eq, ne_eq, not_true_eq_false, dite_false,
        checkDisambiguation]
  | c :: cs, pos, t, u, toList_eq, splits => by
      have u_eq : u = String.singleton c ++ String.ofList cs := by
        rw [← String.ofList_cons, ← toList_eq, String.ofList_toList]
      subst u_eq
      have nextSplits := splits.next
      have get_eq : pos.get splits.ne_endPos_of_singleton = c :=
        nextSplits.get_eq_of_singleton
      have ih :=
        checkDisambiguation_eq s cs (pos.next splits.ne_endPos_of_singleton)
          (t ++ String.singleton c) (String.ofList cs)
          String.toList_ofList nextSplits
      have hex (k : Nat) :=
        checkLowerHex_eq s k cs (pos.next splits.ne_endPos_of_singleton)
          (t ++ String.singleton c) (String.ofList cs)
          String.toList_ofList nextSplits
      rw [Upstream.checkDisambiguation.eq_def]
      simp only [ne_eq, splits.ne_endPos_of_singleton, not_false_eq_true,
        dite_true, get_eq, ih, hex, checkDisambiguation]

/-- `Upstream.checkDisambiguation` at `s.startPos` equals `checkDisambiguation s.toList`. -/
theorem checkDisambiguation_start_eq (s : String) :
    Upstream.checkDisambiguation s s.startPos = checkDisambiguation s.toList :=
  checkDisambiguation_eq s s.toList s.startPos "" s rfl
    (String.splits_startPos s)

/-- Upstream's last-character test (`s` is nonempty and the character before `s.endPos` is `'_'`), decided, equals
`s.toList.getLast? == some '_'`. -/
theorem lastUnderscore_eq (s : String) :
    decide (∃ h : s.endPos ≠ s.startPos,
        (s.endPos.prev h).get (by simp) = '_') =
      (s.toList.getLast? == some '_') := by
  by_cases empty : s.endPos = s.startPos
  · have s_eq : s = "" := by
      simpa [String.startPos_eq_endPos_iff] using empty.symm
    subst s_eq
    have noPrevious :
        ¬∃ h : "".endPos ≠ "".startPos,
          ("".endPos.prev h).get (by simp) = '_' :=
      fun ⟨notEmpty, _⟩ => notEmpty empty
    simp [noPrevious]
  · obtain ⟨front, s_eq⟩ :=
      (String.splits_endPos s).exists_eq_append_singleton_of_ne_startPos
        empty
    have last :
        s.toList.getLast? = some ((s.endPos.prev empty).get (by simp)) := by
      conv => lhs; rw [s_eq]
      simp
    simp only [empty, last, ne_eq, not_false_eq_true, exists_true_left]
    by_cases underscore :
        (s.endPos.prev empty).get (by simp) = '_'
    · simp [underscore]
    · simp [underscore]

/-- `Upstream.needDisambiguation prev next` equals `needDisambiguation prev next`. -/
theorem needDisambiguation_eq (prev : Name) (next : String) :
    Upstream.needDisambiguation prev next = needDisambiguation prev next := by
  rw [Upstream.needDisambiguation.eq_def]
  cases prev <;>
    simp only [needDisambiguation, checkDisambiguation_start_eq,
      lastUnderscore_eq]

/-- `nameAux n` equals `Upstream.nameAux n` (Lean's `Name.mangleAux`) for every name `n`. -/
theorem nameAux_eq : ∀ n : Name, nameAux n = Upstream.nameAux n
  | .anonymous => by
      rw [Upstream.nameAux.eq_def]
      rfl
  | .str p s => by
      rw [Upstream.nameAux.eq_def]
      cases p with
      | anonymous =>
          simp only [nameAux, string_eq, checkDisambiguation_start_eq]
      | str p' s' =>
          simp only [nameAux, string_eq, needDisambiguation_eq,
            nameAux_eq (.str p' s')]
      | num p' n' =>
          simp only [nameAux, string_eq, needDisambiguation_eq,
            nameAux_eq (.num p' n')]
  | .num p n => by
      rw [Upstream.nameAux.eq_def]
      cases p with
      | anonymous => rfl
      | str p' s' =>
          simp only [nameAux, nameAux_eq (.str p' s')]
      | num p' n' =>
          simp only [nameAux, nameAux_eq (.num p' n')]

/-- `name n pre` equals Lean's `n.mangle pre`. -/
theorem name_eq (n : Name) (pre : String) : name n pre = n.mangle pre := by
  show pre ++ nameAux n = pre ++ Upstream.nameAux n
  rw [nameAux_eq]

/-! ## Mangling to a list of characters -/

/-- The characters of a string, decoded from its UTF-8 bytes by the structural `Utf8.codes` (`characters_eq`). -/
def characters (s : String) : List Char :=
  (Utf8.codes (Utf8.bytes s)).map Char.ofNat

/-- `characters` is `String.toList`. -/
theorem characters_eq (s : String) : characters s = s.toList := by
  rw [characters, Utf8.codes_bytes, List.map_map]
  exact (List.map_congr_left fun c _ => Char.ofNat_toNat c).trans (List.map_id _)

/-- The characters that `chars` writes for one character. -/
def escape (c : Char) : List Char :=
  if c.isAlpha || c.isDigit then [c]
  else if c = '_' then ['_', '_']
  else if c.toNat < 0x100 then (Upstream.pushHex 2 c.val "_x").toList
  else if c.toNat < 0x10000 then (Upstream.pushHex 4 c.val "_u").toList
  else (Upstream.pushHex 8 c.val "_U").toList

/-- Upstream's `pushHex` only appends to its string. -/
theorem pushHex_append (count : Nat) (value : UInt32) (r s : String) :
    Upstream.pushHex count value (r ++ s) = r ++ Upstream.pushHex count value s := by
  induction count generalizing s with
  | zero => rfl
  | succ count inductionHypothesis =>
      show Upstream.pushHex count value ((r ++ s).push _) = r ++ Upstream.pushHex count value (s.push _)
      rw [← inductionHypothesis, String.push_eq_append, String.push_eq_append, String.append_assoc]

/-- `chars` writes the escapes of the characters in order. -/
theorem chars_eq_append : ∀ (cs : List Char) (r : String), chars cs r = r ++ String.ofList (cs.flatMap escape)
  | [], r => by simp [chars]
  | c :: rest, r => by
      rw [chars, List.flatMap_cons, String.ofList_append, ← String.append_assoc]
      simp only [chars_eq_append rest]
      unfold escape
      split
      · rw [String.push_eq_append]; rfl
      · split
        · rfl
        · split
          · rw [pushHex_append, String.ofList_toList]
          · split <;> rw [pushHex_append, String.ofList_toList]

/-- `string s` is the string of the escapes of the characters of `s`. -/
theorem string_eq_ofList (s : String) : string s = String.ofList ((characters s).flatMap escape) := by
  rw [string, chars_eq_append, characters_eq, String.empty_append]

/-- `needDisambiguation` on a list of characters. -/
def separates (prev : Name) (next : List Char) : Bool :=
  (match prev with
    | .str _ s => (characters s).getLast? == some '_'
    | _ => false) ||
    checkDisambiguation next

/-- `needDisambiguation` at the string of a list of characters is `separates` at the list. -/
theorem needDisambiguation_ofList (prev : Name) (next : List Char) :
    needDisambiguation prev (String.ofList next) = separates prev next := by
  unfold needDisambiguation separates
  rw [String.toList_ofList]
  cases prev <;> simp only [characters_eq]

/-- The characters of `nameAux n` (`nameAux_eq_ofList`). The kernel compares a string of a list of characters with a string
literal character by character, in a few steps for each, and a string built by appends byte by byte, in many. -/
def nameCharacters : Name → List Char
  | .anonymous => []
  | .str p s =>
      let m := (characters s).flatMap escape
      match p with
      | .anonymous => if checkDisambiguation m then '0' :: '0' :: m else m
      | p => nameCharacters p ++ if separates p m then '_' :: '0' :: '0' :: m else '_' :: m
  | .num p n =>
      match p with
      | .anonymous => Nat.toDigits 10 n ++ ['_']
      | p => nameCharacters p ++ '_' :: (Nat.toDigits 10 n ++ ['_'])

/-- The string of the digits of a number is its representation. -/
private theorem ofList_toDigits (n : Nat) : String.ofList (Nat.toDigits 10 n) = n.repr :=
  rfl

/-- `nameAux n` is the string of `nameCharacters n`, for every name `n`. -/
theorem nameAux_eq_ofList : ∀ n : Name, nameAux n = String.ofList (nameCharacters n)
  | .anonymous => rfl
  | .str p s => by
      cases p with
      | anonymous =>
          simp only [nameAux, nameCharacters, string_eq_ofList, String.toList_ofList]
          split
          · rw [show ("00" : String) = String.ofList ['0', '0'] from rfl, ← String.ofList_append]; rfl
          · rfl
      | str p' s' | num p' s' =>
          simp only [nameAux, nameCharacters, string_eq_ofList, needDisambiguation_ofList, nameAux_eq_ofList,
            String.ofList_append]
          split
          · rw [show ("_00" : String) = String.ofList ['_', '0', '0'] from rfl, String.append_assoc,
              ← String.ofList_append]; rfl
          · rw [show ("_" : String) = String.ofList ['_'] from rfl, String.append_assoc, ← String.ofList_append]; rfl
  | .num p n => by
      cases p with
      | anonymous =>
          simp only [nameAux, nameCharacters, String.ofList_append, ofList_toDigits]
      | str p' s' | num p' s' =>
          simp only [nameAux, nameCharacters, nameAux_eq_ofList, String.ofList_append, ofList_toDigits,
            show ∀ rest : List Char, String.ofList ('_' :: rest) = "_" ++ String.ofList rest from fun rest => by
              rw [show ("_" : String) = String.ofList ['_'] from rfl, ← String.ofList_append]; rfl,
            String.append_assoc]
          rfl

/-- `moduleInitializationStem moduleName pkg?` equals Lean's `mkModuleInitializationStem moduleName pkg?`. -/
theorem moduleInitializationStem_eq (moduleName : Name) (pkg? : Option PkgId) :
    moduleInitializationStem moduleName pkg? =
      mkModuleInitializationStem moduleName pkg? := by
  cases pkg? with
  | none =>
      simp [moduleInitializationStem, mkModuleInitializationStem, name_eq]
  | some pkg =>
      simp only [moduleInitializationStem, mkModuleInitializationStem,
        name_eq, string_eq, Option.elim]
      rfl

/-- `moduleInitializationFunctionName` equals Lean's `mkModuleInitializationFunctionName` for every module name,
package and phase set. -/
theorem moduleInitializationFunctionName_eq
    (moduleName : Name) (pkg? : Option PkgId) (phases : IRPhases) :
    moduleInitializationFunctionName moduleName pkg? phases =
      mkModuleInitializationFunctionName moduleName pkg? phases := by
  simp [moduleInitializationFunctionName, mkModuleInitializationFunctionName,
    moduleInitializationStem_eq]

end CertiLean.EmitC.Mangle

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public meta import CertiLean.ToClight.SelectionBytes

public import CertiLean.Base.KernelForm
public import CertiLean.ToClight.Function
public import CertiLean.ToClight.Main

/-!
# Cheaper forms of the lowering, for the kernel

The kernel evaluates the lowering of every function that it certifies. Three things make this expensive, and each of
them gets a second form with a proof that it is equal (`CertiLean.Base.KernelForm`). The text of the initialization gets
one for its search for the main function:

* `ofType`, `lowerExpr`, `lowerStatement` and the functions of their blocks recurse by a measure, whose evaluation reads
  every string literal of a statement for each statement above it. Their structural forms have no measure.
* `lowerItems` compares the name of each declaration with the names of all functions that the unit defines, which are
  several hundred with those of the header, and with all later declarations. `containsIndexed` and `redeclaresIndexed`
  look the name up in an index of the numbers of the names. The index of one list is one closed term, which the kernel
  evaluates once.
* `headerBodies` goes through the 268 functions of the integer table of `lean.h` and compares the name of each, byte by
  byte, with the names that the unit declares. Most units declare none of them. `selectIndexed` looks the declared names
  up in an index of the table, which is a literal.
* `Array.find?` reads each declaration by its position, and the kernel goes through all declarations in front of it each
  time. `Initialization.find_declaration_eq` gives the search in the list.

`EndToEnd.evaluateInKernel` uses them.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

structural_form ofType ofTypes
structural_form lowerExpr lowerExprList lowerLValue
structural_form lowerStatement lowerStatements lowerArms

/-! ## Names in lists -/

/-- `List.contains` for lists of bytes, by an index of their numbers (`KeyTrie.ofNumbers`). -/
noncomputable def containsBytesIndexed (names : List (List UInt8)) (name : List UInt8) : Bool :=
  (KeyTrie.ofNumbers (names.map Utf8.number)).hasNumber (Utf8.number name)

/-- The lookup in the index is `List.contains`. -/
theorem containsBytesIndexed_eq :
    containsBytesIndexed = @List.contains _ (@List.instBEq _ instBEqOfDecidableEq) := by
  funext names name
  apply Bool.eq_iff_iff.mpr
  rw [containsBytesIndexed, KeyTrie.hasNumber_ofNumbers]
  simp only [List.contains_iff_mem, List.mem_map, Utf8.number_inj, exists_eq_right]

/-- The index in the place of the comparison with the number of each name. -/
theorem containsBytesIndexed_eq_hasBytes : containsBytesIndexed = Utf8.hasBytes :=
  containsBytesIndexed_eq.trans Utf8.hasBytes_eq.symm

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.decEq
attribute [-instance] String.instLinearOrderPackage

/-- `List.contains` for names, by an index of the numbers of their UTF-8 bytes. -/
noncomputable def containsIndexed (names : List String) (name : String) : Bool :=
  (KeyTrie.ofNumbers (names.map fun name => Utf8.number (Utf8.bytes name))).hasNumber (Utf8.number (Utf8.bytes name))

/-- The comparison of names is that of `lowerItems`. -/
theorem containsIndexed_eq : containsIndexed = @List.contains String _ := by
  funext names name
  apply Bool.eq_iff_iff.mpr
  rw [containsIndexed, KeyTrie.hasNumber_ofNumbers]
  simp only [List.contains_iff_mem, List.mem_map, Utf8.number_inj, Utf8.bytes_inj, exists_eq_right]

end ByteComparisons

/-! ## Selections from the tables of the header -/

/-- `Utf8.selectByBytes` for a table whose keys have the numbers `numbers`, all of them in `index`. The index finds the
declared names that are keys. Most units declare none, and then the kernel does not go through the table. -/
noncomputable def selectIndexed {α : Type} (index : KeyTrie Nat Unit) (numbers : List Nat) (table : List α)
    (declared defined : List (List UInt8)) : List α :=
  match (declared.map Utf8.number).filter index.hasNumber with
  | [] => []
  | known => ((numbers.zip table).filter fun pair =>
      known.any (Nat.beq pair.1) && !(defined.map Utf8.number).any (Nat.beq pair.1)).map (·.2)

/-- The numbers of a list of names have the number of `key` exactly when the names have `key`. -/
private theorem any_number (names : List (List UInt8)) (key : List UInt8) :
    (names.map Utf8.number).any (Nat.beq (Utf8.number key)) = Utf8.hasBytes names key := by
  rw [Utf8.hasBytes_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_map, List.any_eq_true, Function.comp, Nat.beq_eq, Utf8.number_inj, Utf8.containsBytes,
    List.contains_iff_mem]
  exact ⟨fun ⟨_, member, same⟩ => same ▸ member, fun member => ⟨key, member, rfl⟩⟩

/-- The selection by numbers is the selection by bytes. -/
theorem selectIndexed_eq {α : Type} {index : KeyTrie Nat Unit} {numbers : List Nat} {keys : List (List UInt8)}
    (numbered : numbers = keys.map Utf8.number) (complete : numbers.all index.hasNumber = true) (table : List α) :
    selectIndexed index numbers table = Utf8.selectByBytes keys table := by
  subst numbered
  funext declared defined
  have unfolded : selectIndexed index (keys.map Utf8.number) table declared defined =
      (((keys.map Utf8.number).zip table).filter fun pair =>
        ((declared.map Utf8.number).filter index.hasNumber).any (Nat.beq pair.1) &&
          !(defined.map Utf8.number).any (Nat.beq pair.1)).map (·.2) := by
    unfold selectIndexed
    split
    · next none => simp [none]
    · rfl
  rw [unfolded, Utf8.selectByBytes, List.zip_map_left, List.filter_map, List.map_map]
  congr 1
  refine List.filter_congr fun pair member => ?_
  have known : index.hasNumber (Utf8.number pair.1) = true :=
    List.all_eq_true.mp complete _ (List.mem_map_of_mem (List.of_mem_zip member).1)
  have found : ((declared.map Utf8.number).filter index.hasNumber).any (Nat.beq (Utf8.number pair.1)) =
      (declared.map Utf8.number).any (Nat.beq (Utf8.number pair.1)) := by
    rw [List.any_filter]
    congr 1
    funext n
    cases same : Nat.beq (Utf8.number pair.1) n with
    | false => exact Bool.and_false _
    | true => rw [← Nat.eq_of_beq_eq_true same, known, Bool.and_true]
  simp only [Function.comp, Prod.map, id, found, any_number]

/-- The numbers of `headerSymbolBytes`. It is a literal, which the interpreter computes when this module is
elaborated. -/
def headerSymbolNumbers : List Nat := by
  run_tac do
    let number (bytes : List UInt8) : Nat := bytes.foldr (fun byte rest => rest * 256 + byte.toNat) 1
    (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr (headerSymbolBytes.map number))

/-- The index of `headerSymbolNumbers`, a literal as well. -/
def headerSymbolIndex : KeyTrie Nat Unit := by
  run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.toExpr (KeyTrie.ofNumbers headerSymbolNumbers))

/-- The functions of the integer table that a unit takes from the header, by the index of their names. -/
theorem select_headerSymbols_eq :
    selectIndexed headerSymbolIndex headerSymbolNumbers EmitC.UIntHeaderClight.definitions =
      Utf8.selectByBytes headerSymbolBytes EmitC.UIntHeaderClight.definitions :=
  selectIndexed_eq (by decide +kernel) (by decide +kernel) _

/-! ## Repeated declarations -/

/-- The number of the name that an item declares as a function. -/
noncomputable def declaredNumber? : Surface.ExternalItem → Option Nat
  | .functionDeclaration declaration => some (Utf8.number (Utf8.bytes declaration.name))
  | _ => none

/-- The index of the names that `items` declare as functions. The index of the items after the first one is a subterm of
its evaluation, so the kernel evaluates those of all tails of a list in one pass. The depth is a constant for this
reason; the lookup is right at every depth. -/
noncomputable def declaredIndex (items : List Surface.ExternalItem) : KeyTrie Nat Unit :=
  List.rec (motive := fun _ => KeyTrie Nat Unit) (.empty 6)
    (fun item _ index => match declaredNumber? item with
      | some number => index.insert (number % 65521) (number, ())
      | none => index)
    items

/-- `declaredIndex` is the index of the list of the declared numbers. -/
theorem declaredIndex_eq (items : List Surface.ExternalItem) :
    declaredIndex items = .ofList (· % 65521) 6 ((items.filterMap declaredNumber?).map (·, ())) := by
  induction items with
  | nil => rfl
  | cons item items same =>
      show (match declaredNumber? item with
        | some number => (declaredIndex items).insert (number % 65521) (number, ())
        | none => declaredIndex items) = _
      rw [List.filterMap_cons, same]
      cases declaredNumber? item <;> rfl

/-- `redeclares`, which compares the declarations only when a later one has the same name. -/
noncomputable def redeclaresIndexed (items : List Surface.ExternalItem)
    (declaration : Surface.FunctionDeclaration) : Bool :=
  (declaredIndex items).hasNumber (Utf8.number (Utf8.bytes declaration.name)) && redeclares items declaration

/-- The test in the index changes no result: a declaration that `redeclares` finds has its name in the index. -/
theorem redeclaresIndexed_eq : redeclaresIndexed = redeclares := by
  funext items declaration
  cases same : redeclares items declaration with
  | false => rw [redeclaresIndexed, same, Bool.and_false]
  | true =>
      rw [redeclaresIndexed, same, Bool.and_true, declaredIndex_eq, KeyTrie.hasNumber_ofList]
      exact List.contains_iff_mem.mpr (List.mem_filterMap.mpr ⟨_, mem_of_redeclares same, rfl⟩)

end CertiLean.EmitC.ToClight

/-! ## The search for the main function -/

open Lean.Compiler.LCNF in
/-- `Array.find?` is the search in the list of the declarations. -/
theorem CertiLean.EmitC.Initialization.find_declaration_eq :
    (fun (p : Decl .impure → Bool) (declarations : Array (Decl .impure)) => declarations.toList.find? p) =
      Array.find? := by
  funext p declarations
  exact Array.find?_toList

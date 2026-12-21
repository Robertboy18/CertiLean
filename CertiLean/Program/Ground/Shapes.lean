/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EmitC.KeyTrie
import CertiLean.Program.Ground.Represents

/-!
# The statics of a program decoded once

`groundValue?` reads a ground value by following the addresses of its statics: at each static it
finds the definition by its name (`findGlobalDefinition?`, which builds the UTF-8 bytes of the names
it passes) and decodes its initializer. In the kernel each theorem that reads a value does this work
again for every static it reaches.

`shapeTable items` decodes every item of `items` once (`StaticShape`, one level of
`groundValue?`) and replaces each address of an object field by the position of its static
(`staticPosition?`, which the kernel finds in one leaf of `staticPositions items`).
`shapeValue? (shapeTable items) fuel position` follows positions only.
`groundValue?_eq_shapeValue?` proves, for all items, fuel and names, that it is the value
`groundValue?` reads: a literal of `shapeTable items`, proved once, serves every read of the same
items.
-/

namespace CertiLean.EmitC.ToClight

/-- A word of an object field of a decoded static: the boxed scalar `value`, the static at position
`position` of the items, or a word that is neither (an even number, or an address that names no
global definition). -/
inductive ShapeWord where
  | boxed (value : Nat)
  | static (position : Nat)
  | invalid
  deriving Repr

/-- A static decoded one level: the value `groundValue?` reads of it, with the object fields not
followed. -/
inductive StaticShape where
  | string (data : String)
  | constructor (tag : Nat) (fields : List ShapeWord) (scalarWords : List Nat)
  | array (elements : List ShapeWord)
  | closure (function : String) (arity : Nat) (fixed : List ShapeWord)
  | byteArray (bytes : List Nat)
  deriving Repr

/-- The position among `items` of the first global definition named `name`, with names compared as
in `findGlobalDefinition?`. -/
def staticPosition? : List Surface.ExternalItem → String → Option Nat
  | [], _ => none
  | .globalDefinition definition :: rest, name =>
      if definition.name.toByteArray.data.toList.reverse =
          name.toByteArray.data.toList.reverse then
        some 0
      else
        (staticPosition? rest name).map (· + 1)
  | _ :: rest, name => (staticPosition? rest name).map (· + 1)

/-- The global definition at position `position` of `items`. -/
def globalDefinitionAt? (items : List Surface.ExternalItem) (position : Nat) :
    Option Surface.GlobalDefinition :=
  match items[position]? with
  | some (.globalDefinition definition) => some definition
  | _ => none

/-- `findGlobalDefinition?` is the definition at the position `staticPosition?` gives. -/
theorem findGlobalDefinition?_eq_bind (items : List Surface.ExternalItem) (name : String) :
    findGlobalDefinition? items name = (staticPosition? items name).bind (globalDefinitionAt? items) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      unfold findGlobalDefinition? at ih ⊢
      rw [List.findSome?_cons]
      cases item with
      | globalDefinition definition =>
          dsimp only
          by_cases bytes_eq : definition.name.toByteArray.data.toList.reverse =
              name.toByteArray.data.toList.reverse
          · simp only [bytes_eq, ↓reduceIte, staticPosition?, Option.bind_some, globalDefinitionAt?,
              List.getElem?_cons_zero]
          · simp only [bytes_eq, ↓reduceIte, staticPosition?]
            rw [ih]
            cases staticPosition? rest name <;> simp [globalDefinitionAt?]
      | _ =>
          dsimp only
          simp only [staticPosition?]
          rw [ih]
          cases staticPosition? rest name <;> simp [globalDefinitionAt?]

/-- The UTF-8 bytes of `name`, the last byte first: the key by which `staticPosition?` compares
names. -/
def nameKey (name : String) : List UInt8 :=
  name.toByteArray.data.toList.reverse

/-- All the bytes of a key folded into one number. Every byte counts: the statics of a module
share the ends of their names (`_value`), so the last bytes alone would put them in one leaf. -/
def nameKeyIndex (key : List UInt8) : Nat :=
  key.foldl (fun n b => 31 * n + b.toNat) 0

/-- The keys of the names of the global definitions of `items` with their positions, counted
from `start`, in the order of `items`. -/
def staticKeys (start : Nat) : List Surface.ExternalItem → List (List UInt8 × Nat)
  | [] => []
  | .globalDefinition definition :: rest =>
      (nameKey definition.name, start) :: staticKeys (start + 1) rest
  | _ :: rest => staticKeys (start + 1) rest

/-- The first key of `staticKeys start items` that is the key of `name` gives the position
`staticPosition?` finds, counted from `start`. -/
theorem lookup_staticKeys (start : Nat) (items : List Surface.ExternalItem) (name : String) :
    (staticKeys start items).lookup (nameKey name) =
      (staticPosition? items name).map (start + ·) := by
  induction items generalizing start with
  | nil => rfl
  | cons item rest ih =>
      cases item with
      | globalDefinition definition =>
          by_cases same : definition.name.toByteArray.data.toList.reverse =
              name.toByteArray.data.toList.reverse
          · have equal : (nameKey name == nameKey definition.name) = true :=
              beq_iff_eq.mpr (by unfold nameKey; exact same.symm)
            simp only [staticKeys, List.lookup, equal, staticPosition?, ite_eq_left same]
            rfl
          · have differ : (nameKey name == nameKey definition.name) = false :=
              beq_eq_false_iff_ne.mpr fun equal => same (by unfold nameKey at equal; exact equal.symm)
            simp only [staticKeys, List.lookup, differ, staticPosition?, ite_eq_right same, ih,
              Option.map_map]
            cases staticPosition? rest name with
            | none => rfl
            | some position => exact congrArg some (by simp only [Function.comp_apply]; omega)
      | _ =>
          simp only [staticKeys, staticPosition?, ih, Option.map_map]
          cases staticPosition? rest name with
          | none => rfl
          | some position => exact congrArg some (by simp only [Function.comp_apply]; omega)

/-- The positions of the global definitions of `items` by the keys of their names, in a `KeyTrie`
by `nameKeyIndex`, of the depth `KeyTrie.depthFor` of the number of items, so that a leaf holds a
few definitions at every size. -/
def staticPositions (items : List Surface.ExternalItem) : KeyTrie (List UInt8) Nat :=
  .ofList nameKeyIndex (KeyTrie.depthFor items.length) (staticKeys 0 items)

/-- The lookup of the key of `name` in its leaf of `staticPositions items` is
`staticPosition? items name` (`KeyTrie.lookup_bucket_ofList`). -/
theorem lookup_staticPositions (items : List Surface.ExternalItem) (name : String) :
    ((staticPositions items).bucket (nameKeyIndex (nameKey name))).lookup (nameKey name) =
      staticPosition? items name := by
  rw [staticPositions, KeyTrie.lookup_bucket_ofList, lookup_staticKeys]
  cases staticPosition? items name <;> simp

/-- The position of the global definition named `name`, found in its leaf of
`staticPositions items`: `staticPosition? items name` (`lookup_staticPositions`). -/
def staticPositionOf? (items : List Surface.ExternalItem) (name : String) : Option Nat :=
  ((staticPositions items).bucket (nameKeyIndex (nameKey name))).lookup (nameKey name)

/-- An object field word of `items` as a `ShapeWord`: odd numbers are boxed scalars, addresses the
position of their static, looked up in one leaf of `staticPositions items`, so that decoding all
the statics of `items` is not quadratic in their number. The compiled code runs
`ShapeWord.ofWordByScan` in place of it. -/
def ShapeWord.ofWord (items : List Surface.ExternalItem) : GroundWord → ShapeWord
  | .number word => if word % 2 = 1 then .boxed (word / 2) else .invalid
  | .address name =>
      match staticPositionOf? items name with
      | some position => .static position
      | none => .invalid

/-- `ShapeWord.ofWord` with the position found by `staticPosition?`, which the compiled code runs
in place of it (`ShapeWord.ofWord_eq_ofWordByScan`, `@[csimp]`): compiled code would build
`staticPositions items` again for every word. -/
def ShapeWord.ofWordByScan (items : List Surface.ExternalItem) : GroundWord → ShapeWord
  | .number word => if word % 2 = 1 then .boxed (word / 2) else .invalid
  | .address name =>
      match staticPosition? items name with
      | some position => .static position
      | none => .invalid

/-- `ShapeWord.ofWord` is `ShapeWord.ofWordByScan` (`lookup_staticPositions`). -/
@[csimp] theorem ShapeWord.ofWord_eq_ofWordByScan :
    @ShapeWord.ofWord = @ShapeWord.ofWordByScan := by
  funext items word
  cases word <;> simp only [ShapeWord.ofWord, ShapeWord.ofWordByScan, staticPositionOf?,
    lookup_staticPositions]

/-- The value of a `ShapeWord`, with `valueOf` for the statics. -/
def ShapeWord.value? (valueOf : Nat → Option GroundValue) : ShapeWord → Option GroundValue
  | .boxed value => some (.boxed value)
  | .static position => valueOf position
  | .invalid => none

/-- The definition `definition` of `items` decoded one level, with the checks of `groundValue?`. -/
def StaticShape.of? (items : List Surface.ExternalItem) (definition : Surface.GlobalDefinition) :
    Option StaticShape :=
  match definition.initializer with
  | none => none
  | some initializer =>
      if definition.type = .named "lean_string_object" then
        match StringObject.ofInitializer? initializer with
        | some object => if object.isGround then some (.string object.data) else none
        | none => none
      else if definition.type = .named "lean_ctor_object" then
        match GroundObject.ofInitializer? objectSizeOf "lean_ctor_object" initializer with
        | some (.constructor header objects) =>
            if header.referenceCount = 0 ∧ header.other ≤ objects.length then
              match (objects.drop header.other).mapM GroundWord.number? with
              | some scalarWords =>
                  some (.constructor header.tag ((objects.take header.other).map
                    (ShapeWord.ofWord items)) scalarWords)
              | none => none
            else
              none
        | _ => none
      else if definition.type = .named "lean_array_object" then
        match GroundObject.ofInitializer? objectSizeOf "lean_array_object" initializer with
        | some (.array header size capacity elements) =>
            if header.referenceCount = 0 ∧ header.other = 0 ∧
                header.tag = LeanHeader.constants.arrayTag ∧ size = elements.length ∧
                capacity = size then
              some (.array (elements.map (ShapeWord.ofWord items)))
            else
              none
        | _ => none
      else if definition.type = .named "lean_closure_object" then
        match GroundObject.ofInitializer? objectSizeOf "lean_closure_object" initializer with
        | some (.closure header function arity fixed objects) =>
            if header.referenceCount = 0 ∧ header.other = 0 ∧
                header.tag = LeanHeader.constants.closureTag ∧ fixed = objects.length ∧
                arity < 2 ^ 16 ∧ fixed < 2 ^ 16 then
              some (.closure function arity (objects.map (ShapeWord.ofWord items)))
            else
              none
        | _ => none
      else if definition.type = .named "lean_sarray_object" then
        match GroundObject.ofInitializer? objectSizeOf "lean_sarray_object" initializer with
        | some (.byteArray header size capacity bytes) =>
            if header.referenceCount = 0 ∧ header.other = 1 ∧
                header.tag = LeanHeader.constants.scalarArrayTag ∧ size = bytes.length ∧
                capacity = size then
              some (.byteArray bytes)
            else
              none
        | _ => none
      else
        none

/-- The value of a decoded static, with `valueOf` for the statics its fields name. -/
def StaticShape.value? (valueOf : Nat → Option GroundValue) : StaticShape → Option GroundValue
  | .string data => some (.string data)
  | .constructor tag fields scalarWords =>
      (fields.mapM (ShapeWord.value? valueOf)).map (.constructor tag · scalarWords)
  | .array elements => (elements.mapM (ShapeWord.value? valueOf)).map .array
  | .closure function arity fixed =>
      (fixed.mapM (ShapeWord.value? valueOf)).map (.closure function arity ·)
  | .byteArray bytes => some (.byteArray bytes)

/-- Every item of `items` decoded one level: the shape of each global definition that
`StaticShape.of?` decodes, none for the other items. -/
def shapeTable (items : List Surface.ExternalItem) : List (Option StaticShape) :=
  items.map fun
    | .globalDefinition definition => StaticShape.of? items definition
    | _ => none

/-- The value of the static at position `position` of the table `table`, following positions at
most `fuel` times. -/
def shapeValue? (table : List (Option StaticShape)) : Nat → Nat → Option GroundValue
  | 0, _ => none
  | fuel + 1, position =>
      match table[position]? with
      | some (some shape) => shape.value? (shapeValue? table fuel)
      | _ => none

/-- The entry of `shapeTable items` at a position: the decoded item at that position. -/
theorem shapeTable_getElem? (items : List Surface.ExternalItem) (position : Nat) :
    (shapeTable items)[position]? = items[position]?.map fun
      | .globalDefinition definition => StaticShape.of? items definition
      | _ => none := by
  simp only [shapeTable, List.getElem?_map]

/-- If decoding a word with `GroundValue.ofField? valueOf` agrees with decoding its shape word
(`ShapeWord.ofWord items`) with `ShapeWord.value? valueAt`, for every word, then the two decodings of a list of words
agree. -/
theorem mapM_map_ofWord {items : List Surface.ExternalItem} {valueOf : String → Option GroundValue}
    {valueAt : Nat → Option GroundValue}
    (agrees : ∀ word, GroundValue.ofField? valueOf word =
      ShapeWord.value? valueAt (ShapeWord.ofWord items word)) (words : List GroundWord) :
    words.mapM (GroundValue.ofField? valueOf) =
      (words.map (ShapeWord.ofWord items)).mapM (ShapeWord.value? valueAt) := by
  rw [List.mapM_map]
  exact congrArg (fun value => words.mapM value) (funext agrees)

/-- `groundValue?` is `shapeValue?` over `shapeTable`, at the position of the name. -/
theorem groundValue?_eq_shapeValue? (items : List Surface.ExternalItem) (fuel : Nat)
    (name : String) :
    groundValue? items fuel name =
      (staticPosition? items name).bind (shapeValue? (shapeTable items) fuel) := by
  induction fuel generalizing name with
  | zero => cases staticPosition? items name <;> rfl
  | succ fuel ih =>
      have agrees : ∀ word, GroundValue.ofField? (groundValue? items fuel) word =
          ShapeWord.value? (shapeValue? (shapeTable items) fuel) (ShapeWord.ofWord items word) := by
        intro word
        cases word with
        | number word =>
            simp only [GroundValue.ofField?, ShapeWord.ofWord]
            split <;> rfl
        | address target =>
            simp only [GroundValue.ofField?, ShapeWord.ofWord, staticPositionOf?,
              lookup_staticPositions, ih]
            cases staticPosition? items target <;> rfl
      rw [groundValue?, findGlobalDefinition?_eq_bind]
      cases position_eq : staticPosition? items name with
      | none => rfl
      | some position =>
          simp only [Option.bind_some, shapeValue?, shapeTable_getElem?]
          unfold globalDefinitionAt?
          cases items[position]? with
          | none => rfl
          | some item =>
              cases item with
              | globalDefinition definition =>
                  simp only [Option.map_some]
                  rw [StaticShape.of?]
                  cases definition.initializer with
                  | none => rfl
                  | some initializer =>
                      simp only
                      by_cases string : definition.type = .named "lean_string_object"
                      · simp only [eq_true string, ↓reduceIte]
                        cases StringObject.ofInitializer? initializer with
                        | none => rfl
                        | some object =>
                            by_cases ground : object.isGround = true <;>
                              simp [ground, StaticShape.value?]
                      by_cases ctor : definition.type = .named "lean_ctor_object"
                      · simp only [eq_false string, eq_true ctor, ↓reduceIte]
                        generalize GroundObject.ofInitializer? objectSizeOf "lean_ctor_object"
                          initializer = object
                        rcases object with _ | (⟨header, objects⟩ | _ | _ | _) <;> try rfl
                        by_cases shaped : header.referenceCount = 0 ∧ header.other ≤ objects.length
                        · simp only [eq_true shaped, ↓reduceIte, mapM_map_ofWord agrees]
                          cases (objects.drop header.other).mapM GroundWord.number? with
                          | none =>
                              cases ((objects.take header.other).map (ShapeWord.ofWord items)).mapM
                                (ShapeWord.value? (shapeValue? (shapeTable items) fuel)) <;> rfl
                          | some scalarWords =>
                              simp only [StaticShape.value?]
                              cases ((objects.take header.other).map (ShapeWord.ofWord items)).mapM
                                (ShapeWord.value? (shapeValue? (shapeTable items) fuel)) <;> rfl
                        · simp only [eq_false shaped, ↓reduceIte]
                      by_cases array : definition.type = .named "lean_array_object"
                      · simp only [eq_false string, eq_false ctor, eq_true array, ↓reduceIte]
                        generalize GroundObject.ofInitializer? objectSizeOf "lean_array_object"
                          initializer = object
                        rcases object with _ | (_ | _ | ⟨header, size, capacity, elements⟩ | _) <;>
                          try rfl
                        by_cases shaped : header.referenceCount = 0 ∧ header.other = 0 ∧
                            header.tag = LeanHeader.constants.arrayTag ∧ size = elements.length ∧
                            capacity = size
                        · simp only [eq_true shaped, ↓reduceIte, mapM_map_ofWord agrees,
                            StaticShape.value?]
                          cases (elements.map (ShapeWord.ofWord items)).mapM
                            (ShapeWord.value? (shapeValue? (shapeTable items) fuel)) <;> rfl
                        · simp only [eq_false shaped, ↓reduceIte]
                      by_cases closure : definition.type = .named "lean_closure_object"
                      · simp only [eq_false string, eq_false ctor, eq_false array, eq_true closure,
                          ↓reduceIte]
                        generalize GroundObject.ofInitializer? objectSizeOf "lean_closure_object"
                          initializer = object
                        rcases object with
                          _ | (_ | ⟨header, function, arity, fixed, objects⟩ | _ | _) <;> try rfl
                        by_cases shaped : header.referenceCount = 0 ∧ header.other = 0 ∧
                            header.tag = LeanHeader.constants.closureTag ∧ fixed = objects.length ∧
                            arity < 2 ^ 16 ∧ fixed < 2 ^ 16
                        · simp only [eq_true shaped, ↓reduceIte, mapM_map_ofWord agrees,
                            StaticShape.value?]
                          cases (objects.map (ShapeWord.ofWord items)).mapM
                            (ShapeWord.value? (shapeValue? (shapeTable items) fuel)) <;> rfl
                        · simp only [eq_false shaped, ↓reduceIte]
                      by_cases bytes : definition.type = .named "lean_sarray_object"
                      · simp only [eq_false string, eq_false ctor, eq_false array, eq_false closure,
                          eq_true bytes, ↓reduceIte]
                        generalize GroundObject.ofInitializer? objectSizeOf "lean_sarray_object"
                          initializer = object
                        rcases object with
                          _ | (_ | _ | _ | ⟨header, size, capacity, bytes⟩) <;> try rfl
                        by_cases shaped : header.referenceCount = 0 ∧ header.other = 1 ∧
                            header.tag = LeanHeader.constants.scalarArrayTag ∧
                            size = bytes.length ∧ capacity = size
                        · simp only [eq_true shaped, ↓reduceIte, StaticShape.value?]
                        · simp only [eq_false shaped, ↓reduceIte]
                      simp only [eq_false string, eq_false ctor, eq_false array, eq_false closure,
                        eq_false bytes, ↓reduceIte]
              | _ => rfl

/-- The position among `items` of the static that the pointer global `name` points to, as
`pointerGroundValue?` reads it: both definitions found in their leaves of `staticPositions items`
(`staticPositionOf?`), so that the positions of all the targets of a batch are not quadratic in
their number. -/
def pointerPosition? (items : List Surface.ExternalItem) (name : String) : Option Nat :=
  match (staticPositionOf? items name).bind (globalDefinitionAt? items) with
  | none => none
  | some definition =>
      match definition.type, definition.initializer with
      | .pointer _, some (.expression value) =>
          match constantWord objectSizeOf value with
          | some (.address target) => staticPositionOf? items target
          | _ => none
      | _, _ => none

/-- `pointerGroundValue?` is `shapeValue?` over `shapeTable`, at the position of the static the
pointer points to. -/
theorem pointerGroundValue?_eq_shapeValue? (items : List Surface.ExternalItem) (fuel : Nat)
    (name : String) :
    pointerGroundValue? items fuel name =
      (pointerPosition? items name).bind (shapeValue? (shapeTable items) fuel) := by
  unfold pointerGroundValue? pointerPosition?
  rw [staticPositionOf?, lookup_staticPositions, ← findGlobalDefinition?_eq_bind]
  cases findGlobalDefinition? items name with
  | none => rfl
  | some definition =>
      dsimp only
      generalize definition.type = type
      generalize definition.initializer = initializer
      cases type <;> try rfl
      rcases initializer with _ | initializer
      · rfl
      cases initializer <;> try rfl
      rename_i value
      dsimp only
      generalize constantWord objectSizeOf value = word
      rcases word with _ | (_ | target) <;> try rfl
      have read := groundValue?_eq_shapeValue? items fuel target
      rw [← lookup_staticPositions, ← staticPositionOf?] at read
      exact read

end CertiLean.EmitC.ToClight

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EmitC.KeyTrie
public import CertiLean.Program.Ground.Represents

/-!
# The statics of a program decoded once

`groundValue?` reads a ground value by following the addresses of its statics: at each static it
finds the definition by its name (`findGlobalDefinition?`, which builds the UTF-8 bytes of the names
it passes) and decodes its initializer. In the kernel each theorem that reads a value does this work
again for every static it reaches.

`shapeTable items` decodes every item of `items` once (`StaticShape`, one level of
`groundValue?`) and replaces each address of an object field by the position of its static
(`staticPosition?`, which the kernel finds in one leaf of `staticIndex items`).
`shapeValue? (shapeTable items) fuel position` follows positions only.
`groundValue?_eq_shapeValue?` proves, for all items, fuel and names, that it is the value
`groundValue?` reads: a literal of `shapeTable items`, proved once, serves every read of the same
items.
-/

@[expose] public section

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

/-- The global definition at the position that `staticPosition?` finds for a name has that name. -/
theorem globalDefinitionAt?_of_staticPosition? :
    ∀ {items : List Surface.ExternalItem} {name : String} {position : Nat},
      staticPosition? items name = some position →
        ∃ definition, globalDefinitionAt? items position = some definition ∧
          definition.name = name := by
  intro items
  induction items with
  | nil => intro name position found; cases found
  | cons item rest ih =>
    intro name position found
    cases item with
    | globalDefinition definition =>
      simp only [staticPosition?] at found
      split at found
      · rename_i bytes_eq
        cases found
        exact ⟨definition, rfl, String.toByteArray_inj.mp
          (ByteArray.ext (Array.toList_inj.mp (List.reverse_inj.mp bytes_eq)))⟩
      · obtain ⟨before, foundRest, rfl⟩ := Option.map_eq_some_iff.mp found
        exact ih foundRest
    | _ =>
      obtain ⟨before, foundRest, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ih foundRest

/-- The global definitions of `items` by the numbers of their names, each with its position, counted from `start`, in
the order of `items`. -/
noncomputable def staticEntries (start : Nat) :
    List Surface.ExternalItem → List (Nat × Nat × Surface.GlobalDefinition)
  | [] => []
  | .globalDefinition definition :: rest =>
      (Utf8.nameNumber definition.name, start, definition) :: staticEntries (start + 1) rest
  | _ :: rest => staticEntries (start + 1) rest

/-- The first entry of `staticEntries start items` for the number of `name` has the position that `staticPosition?`
finds, counted from `start`, and the definition there. -/
theorem lookup_staticEntries (start : Nat) (items : List Surface.ExternalItem) (name : String) :
    (staticEntries start items).lookup (Utf8.nameNumber name) =
      (staticPosition? items name).bind fun position =>
        (globalDefinitionAt? items position).map (start + position, ·) := by
  induction items generalizing start with
  | nil => rfl
  | cons item rest ih =>
      have later : (staticEntries (start + 1) rest).lookup (Utf8.nameNumber name) =
          ((staticPosition? rest name).map (· + 1)).bind fun position =>
            (globalDefinitionAt? (item :: rest) position).map (start + position, ·) := by
        rw [ih, Option.bind_map]
        refine congrArg _ (funext fun position => ?_)
        rw [Function.comp_apply, show start + (position + 1) = start + 1 + position by omega]
        rfl
      cases item with
      | globalDefinition definition =>
          by_cases same : definition.name = name
          · subst same
            simp only [staticEntries, List.lookup, beq_self_eq_true, staticPosition?, ↓reduceIte]
            rfl
          · have bytesDiffer : ¬ definition.name.toByteArray.data.toList.reverse =
                name.toByteArray.data.toList.reverse := fun equal =>
              same (String.toByteArray_inj.mp
                (ByteArray.ext (Array.toList_inj.mp (List.reverse_inj.mp equal))))
            have differ : (Utf8.nameNumber name == Utf8.nameNumber definition.name) = false :=
              beq_eq_false_iff_ne.mpr fun equal => same (Utf8.nameNumber_inj.mp equal).symm
            simp only [staticEntries, List.lookup, differ, staticPosition?, ite_eq_right bytesDiffer]
            exact later
      | _ =>
          simp only [staticEntries, staticPosition?]
          exact later

/-- The global definitions of `items` with their positions in one index by the numbers of their names. The depth is
`KeyTrie.depthFor` of the number of items, so that a leaf holds a few definitions at every size. The remainder modulo a
prime depends on all bytes of a name: the statics of a module share the beginnings and the ends of their names. -/
noncomputable def staticIndex (items : List Surface.ExternalItem) :
    KeyTrie Nat (Nat × Surface.GlobalDefinition) :=
  .ofList (· % 65521) (KeyTrie.depthFor items.length) (staticEntries 0 items)

/-- The first global definition named `name` with its position among `items`, found in one leaf of
`staticIndex items`. -/
noncomputable def staticOf? (items : List Surface.ExternalItem) (name : String) :
    Option (Nat × Surface.GlobalDefinition) :=
  ((staticIndex items).bucket (Utf8.nameNumber name % 65521)).lookup (Utf8.nameNumber name)

/-- `staticOf?` is the position that `staticPosition?` finds, with the definition there. -/
theorem staticOf?_eq (items : List Surface.ExternalItem) (name : String) :
    staticOf? items name = (staticPosition? items name).bind fun position =>
      (globalDefinitionAt? items position).map (position, ·) := by
  have found := lookup_staticEntries 0 items name
  simp only [Nat.zero_add] at found
  exact (KeyTrie.lookup_bucket_ofList (· % 65521) _ _ (Utf8.nameNumber name)).trans found

/-- The position of the global definition named `name`, found in one leaf of `staticIndex items`:
`staticPosition? items name` (`staticPositionOf?_eq`). -/
noncomputable def staticPositionOf? (items : List Surface.ExternalItem) (name : String) : Option Nat :=
  (staticOf? items name).map (·.1)

/-- The index gives the position that a scan of the items gives. -/
theorem staticPositionOf?_eq (items : List Surface.ExternalItem) (name : String) :
    staticPositionOf? items name = staticPosition? items name := by
  rw [staticPositionOf?, staticOf?_eq]
  cases found : staticPosition? items name with
  | none => rfl
  | some position =>
      obtain ⟨definition, there, -⟩ := globalDefinitionAt?_of_staticPosition? found
      rw [Option.bind_some, there]
      rfl

/-- The global definition named `name`, found in one leaf of `staticIndex items`: `findGlobalDefinition? items name`
(`staticDefinitionOf?_eq`). No lookup by its position is needed. -/
noncomputable def staticDefinitionOf? (items : List Surface.ExternalItem) (name : String) :
    Option Surface.GlobalDefinition :=
  (staticOf? items name).map (·.2)

/-- The index gives the definition that a scan of the items gives. -/
theorem staticDefinitionOf?_eq (items : List Surface.ExternalItem) (name : String) :
    staticDefinitionOf? items name = findGlobalDefinition? items name := by
  rw [staticDefinitionOf?, staticOf?_eq, findGlobalDefinition?_eq_bind]
  cases staticPosition? items name with
  | none => rfl
  | some position => cases there : globalDefinitionAt? items position <;> simp [there]

/-- The first global with this name. Compiled code can compare Lean strings
in place while scanning the item list. Non-globals still occupy positions. -/
def staticPositionByName? (items : List Surface.ExternalItem) (name : String) : Option Nat :=
  items.findIdx? fun
    | .globalDefinition definition => definition.name == name
    | _ => false

/-- Comparing strings preserves the reversed UTF-8 key and the position
of the first match, including when a name occurs more than once. -/
@[csimp] theorem staticPosition?_eq_byName :
    staticPosition? = staticPositionByName? := by
  funext items name
  unfold staticPositionByName?
  induction items with
  | nil => rfl
  | cons item items ih =>
    rw [List.findIdx?_cons]
    cases item with
    | globalDefinition definition =>
      have same : definition.name.toByteArray.data.toList.reverse =
          name.toByteArray.data.toList.reverse ↔ definition.name = name :=
        ⟨fun eq => String.toByteArray_inj.mp
          (ByteArray.ext (Array.toList_inj.mp (List.reverse_inj.mp eq))), by rintro rfl; rfl⟩
      simp only [staticPosition?, same, beq_iff_eq, ih]
    | _ => simp only [staticPosition?, ih]; rfl

/-- Sharing the trie benefits kernel reduction. A compiled call would
rebuild it at each lookup, so use the identical string scan there too. -/
@[csimp] theorem staticPositionOf?_eq_byName :
    staticPositionOf? = staticPositionByName? := by
  funext items name
  rw [staticPositionOf?_eq, staticPosition?_eq_byName]

/-- The definition at the position that `staticPositionByName?` finds. Compiled code runs it for
`staticDefinitionOf?`. -/
def staticDefinitionByName? (items : List Surface.ExternalItem) (name : String) :
    Option Surface.GlobalDefinition :=
  (staticPositionByName? items name).bind (globalDefinitionAt? items)

/-- Compiled code finds the same definition by a scan. -/
@[csimp] theorem staticDefinitionOf?_eq_byName :
    staticDefinitionOf? = staticDefinitionByName? := by
  funext items name
  rw [staticDefinitionOf?_eq, findGlobalDefinition?_eq_bind, staticPosition?_eq_byName]
  rfl

/-- An object field word of `items` as a `ShapeWord`: odd numbers are boxed scalars, addresses the
position of their static, looked up in one leaf of `staticIndex items`, so that decoding all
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
`staticIndex items` again for every word. -/
def ShapeWord.ofWordByScan (items : List Surface.ExternalItem) : GroundWord → ShapeWord
  | .number word => if word % 2 = 1 then .boxed (word / 2) else .invalid
  | .address name =>
      match staticPosition? items name with
      | some position => .static position
      | none => .invalid

/-- `ShapeWord.ofWord` is `ShapeWord.ofWordByScan` (`staticPositionOf?_eq`). -/
@[csimp] theorem ShapeWord.ofWord_eq_ofWordByScan :
    @ShapeWord.ofWord = @ShapeWord.ofWordByScan := by
  funext items word
  cases word <;> simp only [ShapeWord.ofWord, ShapeWord.ofWordByScan, staticPositionOf?_eq]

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
            simp only [GroundValue.ofField?, ShapeWord.ofWord, staticPositionOf?_eq, ih]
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
`pointerGroundValue?` reads it: both definitions found in their leaves of `staticIndex items`, so that
the positions of all the targets of a batch are not quadratic in their number. -/
def pointerPosition? (items : List Surface.ExternalItem) (name : String) : Option Nat :=
  match staticDefinitionOf? items name with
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
  rw [staticDefinitionOf?_eq]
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
      rw [← staticPositionOf?_eq] at read
      exact read

end CertiLean.EmitC.ToClight

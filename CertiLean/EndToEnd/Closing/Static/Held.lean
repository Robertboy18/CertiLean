/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Counted.Initial
import CertiLean.EndToEnd.Closing.Ground.Literal
import CertiLean.Contract.Closing.GroundStringTie
import CertiLean.Program.Ground.Layout
import CertiLean.Program.Ground.Shapes
import CertiLean.Tactic.Certify.Route.Tie

/-!
# A static object of the program at its block, for every kind

Lean 4.37 emits a closed term that it can lay out at compile time as a `static const` object with
the count 0: a string, a constructor (names and boxed words among them), an array, a closure or a
byte array. `ToClight.StaticShape.of?` decodes one such object. This module says which source object
a decoded static is and proves, for every program and every kind, that its block in the initial
memory represents it.

* `ToClight.ShapeWord.source`, `ToClight.StaticShape.object`: the source value of a word and the
  source object of a static, for the source addresses `address` of the statics by their positions,
  the Lean names `function` of the C functions, and, for a constructor, the numbers of its `size_t`
  fields and scalar bytes. The object is uncounted.
* `ToClight.StaticShape.Sound`: the conditions on the decoded static under which that object is one
  of the 64-bit runtime (`ToClight.StaticShape.Sound.valid`) and its words are those of the static.
* `StaticHeld codes allocation memory block object`: the block `block` holds the uncounted object
  `object` in the world `allocation`, kind by kind, in what every part of the tie of the counted
  route reads of it.
* `Program.Certificate.staticShape_held`: in the initial memory of a certified program, the block of
  a `const` static that `StaticShape.of?` decodes holds its object, in every world that maps the
  addresses of the statics it names to their blocks (`ToClight.StaticsLinked`), at every map `codes`
  that gives the function of a closure static its code pointer. Its count word is 0
  (`Program.Certificate.staticShape_count`).

Nothing here depends on how a world is made: `CertiLean.EndToEnd.Closing.Static.World` makes one of
all the statics of a program.
-/

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-! ## The source object of a decoded static -/

/-- The source value of a word of a static, for the source addresses `address` of the statics by
their positions: a boxed scalar is the tagged scalar, the address of a static is the heap address of
that static. A word that is neither has the value of `lean_box(0)`; `ShapeWord.IsField` excludes
it. -/
def ShapeWord.source (address : Nat → SourceAddress) : ShapeWord → CertiLean.Runtime.Value
  | .boxed value => .tagged value
  | .static position => .heap (address position)
  | .invalid => .tagged 0

/-- The word is an object field: a boxed scalar in the range of `lean_box`, or the address of a
static at one of the positions `positions`. -/
def ShapeWord.IsField (positions : List Nat) : ShapeWord → Prop
  | .boxed value => value < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64
  | .static position => position ∈ positions
  | .invalid => False

instance (positions : List Nat) (word : ShapeWord) : Decidable (word.IsField positions) := by
  cases word <;> unfold ShapeWord.IsField <;> infer_instance

/-- The bytes of 64-bit words, the low byte of each word first. -/
def bytesOfWords (words : List Nat) : List UInt8 :=
  words.flatMap (Memory.bytesOfNat 8)

/-- The source object of a decoded static, uncounted. `address` gives the source addresses of the
statics by their positions, `function` the Lean name of a C function, and `split` the numbers of
`size_t` fields and of scalar bytes of a constructor: its first `split.1` scalar words are the
`size_t` fields, and the bytes of the others the scalar area. -/
def StaticShape.object (address : Nat → SourceAddress) (function : String → Lean.Name)
    (split : Nat × Nat) : StaticShape → CertiLean.Runtime.HeapObject
  | .string data => .groundString data
  | .constructor tag fields words =>
      { header := { references := .uncounted, tag, other := fields.length }
        payload := .constructor (fields.map (·.source address))
          ((words.take split.1).map UInt64.ofNat)
          ((bytesOfWords (words.drop split.1)).take split.2) }
  | .array elements =>
      { header :=
          { references := .uncounted, tag := CertiLean.Runtime.SpecialTag.array.encode, other := 0 }
        payload :=
          .array elements.length elements.length (elements.map (·.source address)) }
  | .closure cName arity fixed =>
      (CertiLean.Runtime.HeapObject.initialClosure (function cName) arity
        (fixed.map (·.source address))).withReferences .uncounted
  | .byteArray bytes =>
      { header :=
          { references := .uncounted, tag := CertiLean.Runtime.SpecialTag.scalarArray.encode,
            other := 1 }
        payload := .scalarArray 1 bytes.length bytes.length (bytes.map UInt8.ofNat) }

/-- The decoded static is an object of the 64-bit runtime whose words are those of the static, when
the statics at `positions` have source addresses and a constructor has `split.1` `size_t` fields and
`split.2` scalar bytes: every field is one (`ShapeWord.IsField`), a constructor has a tag and
numbers of fields and scalar bytes in the range of `lean_alloc_ctor`, as many scalar words as its
`size_t` fields and scalar bytes need, and no bit set after the last scalar byte; a closure has
fewer fixed arguments than its arity; and an array and a byte array have a size below `2 ^ 64`. -/
def StaticShape.Sound (positions : List Nat) (split : Nat × Nat) : StaticShape → Prop
  | .string _ => True
  | .constructor tag fields words =>
      (tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag ∧
        fields.length < CertiLean.RuntimeLimits.lean64.maxCtorFields ∧
        CertiLean.RuntimeLimits.lean64.wordBytes * split.1 + split.2 <
          CertiLean.RuntimeLimits.lean64.maxCtorScalarBytes) ∧
      split.1 + (split.2 + 7) / 8 = words.length ∧ (∀ word ∈ words, word < 2 ^ 64) ∧
      wordsOfBytes (((bytesOfWords (words.drop split.1)).take split.2).map UInt8.toNat) =
        words.drop split.1 ∧
      ∀ word ∈ fields, word.IsField positions
  | .array elements =>
      CertiLean.Source.Claim.arrayDataOffset + 8 * elements.length < 2 ^ 64 ∧
        ∀ word ∈ elements, word.IsField positions
  | .closure _ arity fixed => fixed.length < arity ∧ ∀ word ∈ fixed, word.IsField positions
  | .byteArray bytes => CertiLean.Source.Claim.arrayDataOffset + bytes.length < 2 ^ 64

instance (positions : List Nat) (split : Nat × Nat) (shape : StaticShape) :
    Decidable (shape.Sound positions split) := by
  cases shape <;> unfold StaticShape.Sound <;> infer_instance

/-- The bytes of a list of words are eight for each word. -/
theorem length_bytesOfWords (words : List Nat) :
    (bytesOfWords words).length = 8 * words.length := by
  induction words with
  | nil => rfl
  | cons word rest ih =>
    simp only [bytesOfWords, List.flatMap_cons, List.length_append, List.length_cons,
      Memory.bytesOfNat_length] at ih ⊢
    omega

/-- Byte `index` of a list of words is byte `index % 8` of word `index / 8`. -/
theorem getElem?_bytesOfWords : ∀ {words : List Nat} {index : Nat} {byte : UInt8},
    (bytesOfWords words)[index]? = some byte →
      ∃ word, words[index / 8]? = some word ∧
        (Memory.bytesOfNat 8 word)[index % 8]? = some byte := by
  intro words
  induction words with
  | nil => intro index byte found; simp [bytesOfWords] at found
  | cons word rest ih =>
    intro index byte found
    rw [bytesOfWords, List.flatMap_cons] at found
    by_cases first : index < 8
    · rw [List.getElem?_append_left (by rwa [Memory.bytesOfNat_length])] at found
      refine ⟨word, ?_, by rwa [Nat.mod_eq_of_lt first]⟩
      rw [Nat.div_eq_of_lt first]
      rfl
    · rw [List.getElem?_append_right (by rw [Memory.bytesOfNat_length]; omega),
        Memory.bytesOfNat_length] at found
      obtain ⟨other, at_, byteAt⟩ := ih found
      refine ⟨other, ?_, by rwa [show index % 8 = (index - 8) % 8 by omega]⟩
      rw [show index / 8 = (index - 8) / 8 + 1 by omega, List.getElem?_cons_succ]
      exact at_

/-- The source values of object fields are object values. -/
theorem ShapeWord.source_isObject (address : Nat → SourceAddress) (words : List ShapeWord) :
    CertiLean.Runtime.allObjectValues (words.map (·.source address)) := by
  intro value member
  obtain ⟨word, -, rfl⟩ := List.mem_map.mp member
  cases word <;> trivial

/-- **The object of a sound static is valid in the 64-bit runtime**, at every address map and every
naming of the functions. -/
theorem StaticShape.Sound.valid {positions : List Nat} {split : Nat × Nat} {shape : StaticShape}
    (sound : shape.Sound positions split) (address : Nat → SourceAddress)
    (function : String → Lean.Name) :
    (shape.object address function split).Valid CertiLean.RuntimeLimits.lean64 := by
  cases shape with
  | string data => exact CertiLean.Runtime.HeapObject.groundString_valid data
  | constructor tag fields words =>
    obtain ⟨⟨tagBound, fieldsBound, scalarBound⟩, -⟩ := sound
    refine ⟨trivial, tagBound, (List.length_map _).symm, ?_, Nat.lt_of_le_of_lt ?_ scalarBound,
      ShapeWord.source_isObject address fields⟩
    · rwa [List.length_map]
    · rw [List.length_map]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (List.length_take_le _ _))
        (List.length_take_le _ _)
  | array elements =>
    exact ⟨trivial, rfl, .inl rfl, Nat.le_refl _, List.length_map _,
      ShapeWord.source_isObject address elements⟩
  | closure cName arity fixed =>
    exact CertiLean.Runtime.HeapObject.withReferences_valid _ _
      (CertiLean.Runtime.HeapObject.initialClosure_valid _ _ _
        (by rw [List.length_map]; exact sound.1) (ShapeWord.source_isObject address fixed)) trivial
  | byteArray bytes =>
    exact ⟨trivial, rfl, .inl rfl, by decide, Nat.le_refl _, by rw [List.length_map, Nat.one_mul]⟩

/-! ## The words of a static in a world of the statics -/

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

/-- The embedding maps the source address of each static at a position of `positions`, which lies
below its source frontier, to the block of the symbol of that static in `environment`. -/
def StaticsLinked (items : List Surface.ExternalItem) (positions : List Nat)
    (environment : Global.Environment) {sourceNext : SourceAddress} {targetNext : Block}
    (embedding : BlockEmbedding sourceNext targetNext) (address : Nat → SourceAddress) : Prop :=
  ∀ position ∈ positions, ∀ definition, globalDefinitionAt? items position = some definition →
    address position < sourceNext ∧
      environment.findSymbol (LP64ClightContext.sourceIdentifier definition.name) =
        some (embedding.toBlock (address position))

variable {items : List Surface.ExternalItem} {positions : List Nat}
  {environment : Global.Environment} {sourceNext : SourceAddress} {targetNext : Block}
  {embedding : BlockEmbedding sourceNext targetNext} {address : Nat → SourceAddress}

/-- A word of a static that decodes to an object field holds the source value of that field, in
every embedding of the statics. -/
theorem ShapeWord.encodes (linked : StaticsLinked items positions environment embedding address)
    {word : GroundWord} (isField : (ShapeWord.ofWord items word).IsField positions) :
    word.Encodes environment embedding ((ShapeWord.ofWord items word).source address) := by
  cases word with
  | number value =>
    simp only [ShapeWord.ofWord] at isField ⊢
    split at isField
    · rename_i odd
      simp only [odd, ↓reduceIte, ShapeWord.source, GroundWord.Encodes, GroundWord.boxed?, true_and]
      exact ite_eq_left isField
    · exact isField.elim
  | address name =>
    simp only [ShapeWord.ofWord, staticPositionOf?, lookup_staticPositions] at isField ⊢
    split at isField
    · rename_i position found
      obtain ⟨definition, at_, name_eq⟩ := globalDefinitionAt?_of_staticPosition? found
      simp only [ShapeWord.source, GroundWord.Encodes]
      exact name_eq ▸ linked position isField definition at_
    · exact isField.elim

/-- The words of a static that decode to object fields represent the source values of these fields
where they lie, in every embedding of the statics. -/
theorem ShapeWord.loads (linked : StaticsLinked items positions environment embedding address)
    {words : List GroundWord}
    (fields : ∀ word ∈ words.map (ShapeWord.ofWord items), word.IsField positions)
    {memory : Memory.State} {block : Block} {start : Int}
    (readback : ∀ (index : Nat) (bound : index < words.length),
      Global.GroundWordReadback memory environment LP64ClightContext.sourceIdentifier block
        (start + 8 * index) words[index]) :
    ∀ (index : Nat) (field : SourceValue),
      ((words.map (ShapeWord.ofWord items)).map (·.source address))[index]? = some field →
        ∃ value, EmbeddedValueRelation embedding field value ∧
          memory.load .int64 block (start + 8 * index) = some value := by
  intro index field found
  rw [List.getElem?_map, List.getElem?_map] at found
  cases wordAt : words[index]? with
  | none => simp [wordAt] at found
  | some word =>
    simp only [wordAt, Option.map_some, Option.some.injEq] at found
    subst found
    obtain ⟨below, rfl⟩ := List.getElem?_eq_some_iff.mp wordAt
    exact (ShapeWord.encodes linked
      (fields _ (List.mem_map_of_mem (List.getElem_mem below)))).load (readback index below)

/-! ## What the parser of a static gives -/

/-- The header of a static object other than a string. -/
def GroundObject.header : GroundObject → ObjectHeader
  | .constructor header _ | .closure header _ _ _ _ | .array header _ _ _
  | .byteArray header _ _ _ => header

/-- The header of every static object that `GroundObject.ofInitializer?` reads fits its fields. -/
theorem GroundObject.header_fits {sizeOf : Surface.CType → Option Nat} {type : String}
    {initializer : Surface.Initializer} {object : GroundObject}
    (read : GroundObject.ofInitializer? sizeOf type initializer = some object) :
    object.header.fits = true := by
  unfold GroundObject.ofInitializer? at read
  split at read
  · obtain ⟨header, headerRead, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨words, -, read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    exact ObjectHeader.fits_of_ofInitializer? headerRead
  · obtain ⟨header, headerRead, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨arity, -, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨fixed, -, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨objects, -, read⟩ := Option.bind_eq_some_iff.mp read
    split at read
    · cases read
      exact ObjectHeader.fits_of_ofInitializer? headerRead
    · cases read
  · obtain ⟨counts, -, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨header, headerRead, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨words, -, read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    exact ObjectHeader.fits_of_ofInitializer? headerRead
  · obtain ⟨counts, -, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨list, -, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨bytes, -, read⟩ := Option.bind_eq_some_iff.mp read
    split at read
    · obtain ⟨header, headerRead, read⟩ := Option.bind_eq_some_iff.mp read
      cases read
      exact ObjectHeader.fits_of_ofInitializer? headerRead
    · cases read
  · cases read

/-- The header word of a static object is the one of its fields: `m_other` and `m_tag` over the
carrier of `m_cs_sz`. -/
theorem ObjectHeader.carrier_eq {header : ObjectHeader} (fits : header.fits = true) :
    UInt32.ofNat header.carrier =
      setHeaderTagOther (sizeFieldCarrier (Int.ofNat header.compactSize)) header.tag
        header.other := by
  simp only [ObjectHeader.fits, Bool.and_eq_true, decide_eq_true_eq] at fits
  exact (packedConstructorHeader_eq_ofNat header.tag header.other header.compactSize fits.1.1.2
    fits.1.2).symm

/-- How `StaticShape.of?` reads the definition `definition`: for each kind the object that the
parser reads from its initializer and the conditions that it meets. -/
inductive StaticShape.Reads (items : List Surface.ExternalItem)
    (definition : Surface.GlobalDefinition) : StaticShape → Prop
  /-- A ground string. -/
  | string {initializer : Surface.Initializer} {object : StringObject}
      (type_eq : definition.type = .named "lean_string_object")
      (initializer_eq : definition.initializer = some initializer)
      (object_eq : StringObject.ofInitializer? initializer = some object)
      (ground : object.isGround = true) :
      Reads items definition (.string object.data)
  /-- A constructor. -/
  | constructor {initializer : Surface.Initializer} {header : ObjectHeader}
      {objects : List GroundWord} {scalarWords : List Nat}
      (type_eq : definition.type = .named "lean_ctor_object")
      (initializer_eq : definition.initializer = some initializer)
      (object_eq :
        GroundObject.ofInitializer? (surfaceSizeOf LP64ClightContext.sourceIdentifier)
          "lean_ctor_object" initializer = some (.constructor header objects))
      (conditions : header.referenceCount = 0 ∧ header.other ≤ objects.length)
      (scalars : (objects.drop header.other).mapM GroundWord.number? = some scalarWords) :
      Reads items definition (.constructor header.tag
        ((objects.take header.other).map (ShapeWord.ofWord items)) scalarWords)
  /-- An array. -/
  | array {initializer : Surface.Initializer} {header : ObjectHeader} {elements : List GroundWord}
      (type_eq : definition.type = .named "lean_array_object")
      (initializer_eq : definition.initializer = some initializer)
      (object_eq :
        GroundObject.ofInitializer? (surfaceSizeOf LP64ClightContext.sourceIdentifier)
          "lean_array_object" initializer =
            some (.array header elements.length elements.length elements))
      (conditions : header.referenceCount = 0 ∧ header.other = 0 ∧
        header.tag = LeanHeader.constants.arrayTag) :
      Reads items definition (.array (elements.map (ShapeWord.ofWord items)))
  /-- A closure. -/
  | closure {initializer : Surface.Initializer} {header : ObjectHeader} {function : String}
      {arity : Nat} {objects : List GroundWord}
      (type_eq : definition.type = .named "lean_closure_object")
      (initializer_eq : definition.initializer = some initializer)
      (object_eq :
        GroundObject.ofInitializer? (surfaceSizeOf LP64ClightContext.sourceIdentifier)
          "lean_closure_object" initializer =
            some (.closure header function arity objects.length objects))
      (conditions : header.referenceCount = 0 ∧ header.other = 0 ∧
        header.tag = LeanHeader.constants.closureTag ∧ arity < 2 ^ 16 ∧ objects.length < 2 ^ 16) :
      Reads items definition (.closure function arity (objects.map (ShapeWord.ofWord items)))
  /-- A byte array. -/
  | byteArray {initializer : Surface.Initializer} {header : ObjectHeader} {bytes : List Nat}
      (type_eq : definition.type = .named "lean_sarray_object")
      (initializer_eq : definition.initializer = some initializer)
      (object_eq :
        GroundObject.ofInitializer? (surfaceSizeOf LP64ClightContext.sourceIdentifier)
          "lean_sarray_object" initializer =
            some (.byteArray header bytes.length bytes.length bytes))
      (conditions : header.referenceCount = 0 ∧ header.other = 1 ∧
        header.tag = LeanHeader.constants.scalarArrayTag) :
      Reads items definition (.byteArray bytes)

/-- `StaticShape.of?` decodes only what it reads as an object of its kind. -/
theorem StaticShape.reads_of? {definition : Surface.GlobalDefinition} {shape : StaticShape}
    (read : StaticShape.of? items definition = some shape) :
    StaticShape.Reads items definition shape := by
  unfold StaticShape.of? at read
  simp only [← surfaceSizeOf_sourceIdentifier] at read
  split at read
  · cases read
  · rename_i initializer initializer_eq
    split at read
    · rename_i type_eq
      split at read
      · rename_i object object_eq
        split at read
        · rename_i ground
          cases read
          exact .string type_eq initializer_eq object_eq ground
        · cases read
      · cases read
    split at read
    · rename_i type_eq
      split at read
      · rename_i header objects object_eq
        split at read
        · rename_i conditions
          split at read
          · rename_i scalarWords scalars
            cases read
            exact .constructor type_eq initializer_eq object_eq conditions scalars
          · cases read
        · cases read
      · cases read
    split at read
    · rename_i type_eq
      split at read
      · rename_i header size capacity elements object_eq
        split at read
        · rename_i conditions
          obtain ⟨count, other, tag, rfl, rfl⟩ := conditions
          cases read
          exact .array type_eq initializer_eq object_eq ⟨count, other, tag⟩
        · cases read
      · cases read
    split at read
    · rename_i type_eq
      split at read
      · rename_i header function arity fixed objects object_eq
        split at read
        · rename_i conditions
          obtain ⟨count, other, tag, rfl, arityFits, fixedFits⟩ := conditions
          cases read
          exact .closure type_eq initializer_eq object_eq ⟨count, other, tag, arityFits, fixedFits⟩
        · cases read
      · cases read
    split at read
    · rename_i type_eq
      split at read
      · rename_i header size capacity bytes object_eq
        split at read
        · rename_i conditions
          obtain ⟨count, other, tag, rfl, rfl⟩ := conditions
          cases read
          exact .byteArray type_eq initializer_eq object_eq ⟨count, other, tag⟩
        · cases read
      · cases read
    · cases read

end CertiLean.EmitC.ToClight

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim (stringRep byteArrayRep)
open CertiLean.Tactic.Certify.ArrayCall (ArrayBlock)

/-- **The block `block` of `memory` holds the uncounted object `object` of a static**, in the world
`allocation`, when the Lean functions have the code pointers `codes`: for each kind, what the parts
of the tie of the counted route (`RouteTie`) read of an object of that kind, and the relation of the
state for a constructor.

* A string is the string object of its text (`stringRep`).
* A constructor is represented with its fields at every choice of identifiers
  (`EmbeddedConstructorBlockRelation`), and its `size_t` fields and scalar bytes lie in its scalar
  area (`ConstructorScalarRelation`).
* An array is an array object at the reading `ObjectReading.constant`, which asks no write of it,
  with slots related to its elements, and its block has the array tag.
* A closure is related to its block at `codes` (`ClosureBlockRelation`).
* A byte array has its bytes (`byteArrayRep`), and its block has the scalar array tag. -/
inductive StaticHeld (codes : Name → Value) (allocation : BlockAllocation) (memory : Memory.State)
    (block : Block) : CertiLean.Runtime.HeapObject → Prop
  /-- A string. -/
  | string (text : String) (holds : stringRep.holds memory text (.pointer block Offset.zero))
      (capacity : memory.load .int64 block 16 =
        some (.long (UInt64.ofNat (text.utf8ByteSize + 1)))) :
      StaticHeld codes allocation memory block (.groundString text)
  /-- A constructor. -/
  | constructor {tag : Nat} {fields : List CertiLean.Runtime.Value} {usizes : List UInt64}
      {bytes : List UInt8}
      (represented : ∀ ids, EmbeddedConstructorBlockRelation ids allocation.embedding
        { references := .uncounted, tag, other := fields.length } fields usizes bytes memory block)
      (scalars : ConstructorScalarRelation fields usizes bytes memory block) :
      StaticHeld codes allocation memory block
        { header := { references := .uncounted, tag, other := fields.length }
          payload := .constructor fields usizes bytes }
  /-- An array. -/
  | array {elements : List CertiLean.Runtime.Value} (values : List Value)
      (held : @ArrayBlock .constant memory block .uncounted elements.length elements.length values)
      (related : ∀ i (he : i < elements.length) (hv : i < values.length),
        allocation.ValueRelation elements[i] values[i])
      (tag : HeaderTagRelation memory block CertiLean.Runtime.SpecialTag.array.encode) :
      StaticHeld codes allocation memory block
        { header :=
            { references := .uncounted, tag := CertiLean.Runtime.SpecialTag.array.encode,
              other := 0 }
          payload := .array elements.length elements.length elements }
  /-- A closure. -/
  | closure {function : Name} {arity : Nat} {fixed : List CertiLean.Runtime.Value}
      (related : ClosureBlockRelation allocation.embedding codes
        { references := .uncounted, tag := CertiLean.Runtime.SpecialTag.closure.encode, other := 0 }
        function arity fixed memory block) :
      StaticHeld codes allocation memory block
        ((CertiLean.Runtime.HeapObject.initialClosure function arity fixed).withReferences
          .uncounted)
  /-- A byte array. -/
  | byteArray {bytes : List UInt8}
      (held : byteArrayRep.holds memory bytes (.pointer block Offset.zero))
      (tag : HeaderTagRelation memory block CertiLean.Runtime.SpecialTag.scalarArray.encode) :
      StaticHeld codes allocation memory block
        { header :=
            { references := .uncounted, tag := CertiLean.Runtime.SpecialTag.scalarArray.encode,
              other := 1 }
          payload := .scalarArray 1 bytes.length bytes.length bytes }

/-- Every static object is uncounted. -/
theorem StaticHeld.uncounted {codes : Name → Value} {allocation : BlockAllocation}
    {memory : Memory.State} {block : Block} {object : CertiLean.Runtime.HeapObject}
    (held : StaticHeld codes allocation memory block object) :
    object.header.references = .uncounted := by
  cases held <;> rfl

end CertiLean.EndToEnd

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.ToClight
open CertiLean.EndToEnd (StaticHeld)

/-- An element of the first elements of a list is one of the list, at the same index. -/
private theorem getElem?_of_take {α : Type} {values : List α} {count index : Nat} {value : α}
    (found : (values.take count)[index]? = some value) : values[index]? = some value := by
  rw [List.getElem?_take] at found
  split at found
  · exact found
  · cases found

/-- A list of the values that a property gives index by index. -/
private theorem exists_list {α : Type} {holds : Nat → α → Prop} {count : Nat}
    (exists_ : ∀ index < count, ∃ value, holds index value) :
    ∃ values : List α, values.length = count ∧
      ∀ index (bound : index < values.length), holds index values[index] := by
  refine ⟨List.ofFn fun index : Fin count => Classical.choose (exists_ index index.2),
    List.length_ofFn, fun index bound => ?_⟩
  have inside : index < count := by rwa [List.length_ofFn] at bound
  rw [List.getElem_ofFn]
  exact Classical.choose_spec (exists_ index inside)

variable
    {moduleName : Lean.Name}
    {declarationNames : Array Lean.Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtime : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certificate :
      Certificate moduleName declarationNames output
        resolved runtime LP64ClightContext.context header main)
    {memory : Memory.State}
    (initialized : initialMemory certificate.program = some memory)

include certificate initialized

/-- **A byte of a scalar word of a constructor static is read where it lies**: byte `byteIndex` of
word `index` of `m_objs`, the number `word`, at offset `8 + 8 * index + byteIndex` of the block of
the static. -/
theorem Certificate.groundConstructorObject_loadByte
    {definition : Surface.GlobalDefinition} {initializer : Surface.Initializer}
    {objectHeader : ObjectHeader} {objects : List GroundWord}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (type_eq : definition.type = .named "lean_ctor_object")
    (initializer_eq : definition.initializer = some initializer)
    (read :
      GroundObject.ofInitializer? (surfaceSizeOf LP64ClightContext.sourceIdentifier)
        "lean_ctor_object" initializer = some (.constructor objectHeader objects))
    {block : Block}
    (symbol :
      (ofProgram certificate.program).findSymbol
          (LP64ClightContext.sourceIdentifier definition.name) = some block)
    {index word : Nat} (wordAt : objects[index]? = some (.number word)) (fits : word < 2 ^ 64)
    {byteIndex : Nat} {byte : UInt8} (byteAt : (Memory.bytesOfNat 8 word)[byteIndex]? = some byte) :
    memory.load .int8Unsigned block (8 + 8 * index + byteIndex : Nat) =
      some (.int byte.toUInt32) := by
  obtain ⟨identifier, readBlock, identifier_eq, readSymbol, -, -, cells⟩ :=
    certificate.groundObject_initializersCells initialized itemMember type_eq (by decide)
      initializer_eq read
  cases identifier_eq
  cases symbol.symm.trans readSymbol
  obtain ⟨below, word_eq⟩ := List.getElem?_eq_some_iff.mp wordAt
  have split_eq : (GroundObject.constructor objectHeader objects).initializers
        LP64ClightContext.sourceIdentifier =
      (objectHeader.initializers ++
          (objects.take index).map (·.initializer LP64ClightContext.sourceIdentifier)) ++
        .int64 (UInt64.ofNat word) ::
          (objects.drop (index + 1)).map (·.initializer LP64ClightContext.sourceIdentifier) := by
    have parts : objects = objects.take index ++ .number word :: objects.drop (index + 1) := by
      rw [← word_eq, List.getElem_cons_drop, List.take_append_drop]
    simp only [GroundObject.initializers]
    conv => lhs; rw [parts]
    simp only [List.map_append, List.map_cons, GroundWord.initializer, List.append_assoc]
  have load := cells.loadByte split_eq (index := byteIndex) (byte := byte) (by
    rwa [UInt64.toNat_ofNat_of_lt' fits])
  have offset_eq : initDataListSize (objectHeader.initializers ++
      (objects.take index).map (·.initializer LP64ClightContext.sourceIdentifier)) =
        8 + 8 * (index : Int) := by
    rw [initDataListSize_append, initDataListSize_wordInitializers, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt below)]
    simp only [ObjectHeader.initializers, initDataListSize, initDataSize]
    omega
  rw [offset_eq] at load
  rw [show ((8 + 8 * index + byteIndex : Nat) : Int) = 8 + 8 * (index : Int) + byteIndex by omega]
  exact load

/-- The block of a static object of a certified program is readable from byte 0 to the end of its
initializers in the initial memory. -/
theorem Certificate.groundObject_readable
    {definition : Surface.GlobalDefinition} {type : String} {initializer : Surface.Initializer}
    {object : GroundObject}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (type_eq : definition.type = .named type) (string_ne : type ≠ "lean_string_object")
    (initializer_eq : definition.initializer = some initializer)
    (read :
      GroundObject.ofInitializer? (surfaceSizeOf LP64ClightContext.sourceIdentifier) type
        initializer = some object)
    {block : Block}
    (symbol :
      (ofProgram certificate.program).findSymbol
          (LP64ClightContext.sourceIdentifier definition.name) = some block) :
    memory.rangePermission .current block 0
      (initDataListSize (object.initializers LP64ClightContext.sourceIdentifier)) .readable =
        true := by
  obtain ⟨lowered, lowering, loweredMember⟩ := certificate.surfaceLoweredGlobal_mem itemMember
  obtain ⟨identifier_eq, globalVariable, definition_eq, initializers_eq, volatile_eq⟩ :=
    lp64ClightContext_lowerGlobalDefinition_groundObject type_eq string_ne initializer_eq read
      lowering
  have variableMember :
      (lowered.1, .variable globalVariable) ∈ certificate.clight.lowered.definitions := by
    rw [← definition_eq]
    exact loweredMember
  obtain ⟨variableBlock, variableSymbol, -, permission⟩ :=
    initialMemory_hasPermission_variable
      (Program.assemble_definitionNamesNodup _ _ _ _ _ _ certificate.assemble_eq)
      (Program.assemble_loweredDefinition_mem _ _ _ _ _ _ variableMember certificate.assemble_eq)
      initialized
  have same : LP64ClightContext.sourceIdentifier definition.name = lowered.1 :=
    Option.some.inj identifier_eq
  rw [same] at symbol
  cases symbol.symm.trans variableSymbol
  rw [← initializers_eq, Memory.State.rangePermission_eq_true_iff memory .current _ 0 _ .readable
    (initDataListSize_nonnegative globalVariable.initializers)]
  intro offset lower upper
  rw [permission offset lower upper .readable]
  unfold globalPermission
  rw [volatile_eq]
  cases globalVariable.readonly <;> rfl

omit certificate initialized in
/-- The header word of a static object of a certified program, over some carrier of `m_cs_sz`. -/
private theorem headerWord {objectHeader : ObjectHeader} (fits : objectHeader.fits = true)
    {block : Block} (load : memory.load .int32 block 4 =
      some (.int (UInt32.ofNat objectHeader.carrier))) :
    ∃ carrier, memory.load .int32 block 4 =
      some (.int (setHeaderTagOther carrier objectHeader.tag objectHeader.other)) :=
  ⟨_, load.trans (congrArg (some ∘ Value.int) (ObjectHeader.carrier_eq fits))⟩

/-- The count word of a static that `StaticShape.of?` decodes is 0 in the initial memory of its
certified program, for every kind. -/
theorem Certificate.staticShape_count
    {definition : Surface.GlobalDefinition}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    {items : List Surface.ExternalItem} {shape : StaticShape}
    (read : StaticShape.of? items definition = some shape) {block : Block}
    (symbol :
      (ofProgram certificate.program).findSymbol
          (LP64ClightContext.sourceIdentifier definition.name) = some block) :
    memory.load .int32 block 0 = some (.int 0) := by
  have first : ∀ {type : String} {initializer : Surface.Initializer} {object : GroundObject},
      definition.type = .named type → type ≠ "lean_string_object" →
        definition.initializer = some initializer →
          GroundObject.ofInitializer? (surfaceSizeOf LP64ClightContext.sourceIdentifier) type
              initializer = some object →
            object.header.referenceCount = 0 → memory.load .int32 block 0 = some (.int 0) := by
    intro type initializer object type_eq string_ne initializer_eq object_eq count
    obtain ⟨identifier, readBlock, identifier_eq, readSymbol, -, -, cells⟩ :=
      certificate.groundObject_initializersCells initialized itemMember type_eq string_ne
        initializer_eq object_eq
    cases identifier_eq
    cases symbol.symm.trans readSymbol
    obtain ⟨rest, split_eq⟩ : ∃ rest, object.initializers LP64ClightContext.sourceIdentifier =
        .int32 (UInt32.ofNat object.header.referenceCount) :: rest := by
      cases object <;> exact ⟨_, rfl⟩
    have load := cells.readback [] _ rest _ _ split_eq rfl
    rw [count] at load
    exact load
  cases StaticShape.reads_of? read with
  | string type_eq initializer_eq object_eq ground =>
    obtain ⟨identifier, readBlock, identifier_eq, readSymbol, -, bytes⟩ :=
      certificate.groundStringObject_bytesReadback initialized itemMember type_eq initializer_eq
        object_eq
    cases identifier_eq
    cases symbol.symm.trans readSymbol
    exact StringObject.countAt_of_bytesReadback ground bytes
  | constructor type_eq initializer_eq object_eq conditions =>
    exact first type_eq (by decide) initializer_eq object_eq conditions.1
  | array type_eq initializer_eq object_eq conditions =>
    exact first type_eq (by decide) initializer_eq object_eq conditions.1
  | closure type_eq initializer_eq object_eq conditions =>
    exact first type_eq (by decide) initializer_eq object_eq conditions.1
  | byteArray type_eq initializer_eq object_eq conditions =>
    exact first type_eq (by decide) initializer_eq object_eq conditions.1

/-- **The block of a `const` static of a certified program holds its object**, for every kind. In
the initial memory of an LP64 complete-program certificate, let `block` be the block of the `const`
global `definition` that `StaticShape.of?` decodes as `shape`, a sound one for the positions
`positions` and the split `split` (`StaticShape.Sound`); for a constructor let its `m_cs_sz` be the
size of its words (`sized`), as Lean 4.37 emits it. In every world `allocation` that maps the
addresses `address` of the statics at `positions` to their blocks (`linked`), and at every map
`codes` that gives the function of a closure the pointer to the block of its symbol (`coded`), the
block holds the source object of `shape` (`StaticHeld`). -/
theorem Certificate.staticShape_held
    {definition : Surface.GlobalDefinition}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (const_eq : definition.const = true) {items : List Surface.ExternalItem} {shape : StaticShape}
    (read : StaticShape.of? items definition = some shape)
    (sized : ∀ initializer objectHeader objects, definition.initializer = some initializer →
      GroundObject.ofInitializer? (surfaceSizeOf LP64ClightContext.sourceIdentifier)
        "lean_ctor_object" initializer = some (.constructor objectHeader objects) →
        objectHeader.compactSize = 8 + 8 * objects.length)
    {positions : List Nat} {split : Nat × Nat} (sound : shape.Sound positions split)
    {block : Block}
    (symbol :
      (ofProgram certificate.program).findSymbol
          (LP64ClightContext.sourceIdentifier definition.name) = some block)
    {allocation : BlockAllocation} {address : Nat → SourceAddress}
    (linked : StaticsLinked items positions (ofProgram certificate.program) allocation.embedding
      address)
    {codes : Lean.Name → Value} {function : String → Lean.Name}
    (coded : ∀ cName arity fixed target, shape = .closure cName arity fixed →
      (ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier cName) =
        some target → codes (function cName) = .pointer target Offset.zero) :
    StaticHeld codes allocation memory block (shape.object address function split) := by
  have notWritable := certificate.const_notWritable initialized itemMember const_eq rfl symbol
  have noAccess : ∀ chunk, memory.validAccess chunk block 0 .writable = false := by
    intro chunk
    cases access : memory.validAccess chunk block 0 .writable with
    | false => rfl
    | true =>
      have size : (0 : Int) < Int.ofNat (Memory.chunkSize chunk) :=
        Int.ofNat_lt.mpr (by cases chunk <;> decide)
      simp only [Memory.State.validAccess, Bool.and_eq_true] at access
      have first := (Memory.State.rangePermission_eq_true_iff memory .current block 0
        (0 + Int.ofNat (Memory.chunkSize chunk)) .writable (by omega)).mp access.1 0 (Int.le_refl 0)
        (by omega)
      rw [notWritable 0] at first
      cases first
  cases StaticShape.reads_of? read with
  | string type_eq initializer_eq object_eq ground =>
    obtain ⟨identifier, readBlock, identifier_eq, readSymbol, -, bytes⟩ :=
      certificate.groundStringObject_bytesReadback initialized itemMember type_eq initializer_eq
        object_eq
    cases identifier_eq
    cases symbol.symm.trans readSymbol
    obtain ⟨holds, cap⟩ := StringObject.stringRep_capacity ground bytes
    exact .string _ holds cap
  | @constructor initializer objectHeader objects scalarWords type_eq initializer_eq object_eq
      conditions scalars =>
    obtain ⟨-, count_eq, below, -, fields⟩ := sound
    obtain ⟨identifier, readBlock, identifier_eq, readSymbol, -, -, -, readback⟩ :=
      certificate.groundConstructorObject_readback initialized itemMember type_eq initializer_eq
        object_eq
    cases identifier_eq
    cases symbol.symm.trans readSymbol
    have dropped := mapM_number?_eq_some scalars
    have takeLength : (objects.take objectHeader.other).length = objectHeader.other := by
      rw [List.length_take, Nat.min_eq_left conditions.2]
    have dropLength : objects.length = objectHeader.other + scalarWords.length := by
      have := congrArg List.length dropped
      rw [List.length_drop, List.length_map] at this
      omega
    have scalarAt : ∀ {index word : Nat}, scalarWords[index]? = some word →
        objects[objectHeader.other + index]? = some (.number word) := by
      intro index word found
      rw [← List.getElem?_drop, dropped, List.getElem?_map, found]
      rfl
    have fieldsLength : ((((objects.take objectHeader.other).map (ShapeWord.ofWord items)).map
        (·.source address)).length) = objectHeader.other := by
      rw [List.length_map, List.length_map, takeLength]
    have usizesLength : ((scalarWords.take split.1).map UInt64.ofNat).length = split.1 := by
      rw [List.length_map, List.length_take]
      omega
    have bytesLength :
        ((bytesOfWords (scalarWords.drop split.1)).take split.2).length = split.2 := by
      rw [List.length_take, length_bytesOfWords, List.length_drop]
      omega
    have represented := certificate.groundConstructorObject_blockRelation initialized itemMember
      type_eq const_eq initializer_eq object_eq conditions
      (sized _ _ _ initializer_eq object_eq) symbol
      (fields := ((objects.take objectHeader.other).map (ShapeWord.ofWord items)).map
        (·.source address))
      (usizes := (scalarWords.take split.1).map UInt64.ofNat)
      (bytes := (bytesOfWords (scalarWords.drop split.1)).take split.2) fieldsLength
      (by
        rw [fieldsLength, usizesLength, bytesLength, dropLength, ← count_eq]
        unfold constructorBlockBytes alignObjectSize constructorAllocationBytes
          constructorScalarBytes
        simp only [Int.ofNat_eq_natCast]
        split <;> omega)
      allocation.embedding
      (ShapeWord.loads linked fields fun index bound => by
        have inside : index < objects.length := by
          rw [takeLength] at bound
          omega
        rw [List.getElem_take]
        exact readback index inside)
    have scalarArea : ConstructorScalarRelation
        (((objects.take objectHeader.other).map (ShapeWord.ofWord items)).map (·.source address))
        ((scalarWords.take split.1).map UInt64.ofNat)
        ((bytesOfWords (scalarWords.drop split.1)).take split.2) memory block := by
      constructor
      · intro index word found
        rw [List.getElem?_map] at found
        obtain ⟨number, numberAt, rfl⟩ := Option.map_eq_some_iff.mp found
        have numberAt := getElem?_of_take numberAt
        obtain ⟨inside, word_eq⟩ := List.getElem?_eq_some_iff.mp (scalarAt numberAt)
        have load := readback _ inside
        rw [word_eq] at load
        rw [fieldsLength, show Int.ofNat (8 + 8 * (objectHeader.other + index)) =
          8 + 8 * ((objectHeader.other + index : Nat) : Int) by
            rw [Int.ofNat_eq_natCast]; omega]
        exact load
      · intro index byte found
        have found := getElem?_of_take found
        obtain ⟨word, wordAt, byteAt⟩ := getElem?_bytesOfWords found
        rw [List.getElem?_drop] at wordAt
        have load := certificate.groundConstructorObject_loadByte initialized itemMember type_eq
          initializer_eq object_eq symbol (scalarAt wordAt)
          (below _ (List.mem_of_getElem? wordAt)) byteAt
        rw [fieldsLength, usizesLength]
        rw [show 8 + 8 * (objectHeader.other + (split.1 + index / 8)) + index % 8 =
          8 + 8 * (objectHeader.other + split.1) + index by omega] at load
        exact load
    have held := StaticHeld.constructor (codes := codes) (tag := objectHeader.tag)
      (fun ids => by
        rw [fieldsLength]
        exact represented ids) scalarArea
    simpa only [StaticShape.object, List.length_map] using held
  | @array initializer objectHeader elements type_eq initializer_eq object_eq conditions =>
    obtain ⟨fits, fields⟩ := sound
    obtain ⟨identifier, readBlock, identifier_eq, readSymbol, valid, -, carrier, size, capacity,
        readback⟩ :=
      certificate.groundArrayObject_readback initialized itemMember type_eq initializer_eq object_eq
    cases identifier_eq
    cases symbol.symm.trans readSymbol
    obtain ⟨word, loaded⟩ := headerWord (objectHeader := objectHeader)
      (GroundObject.header_fits object_eq) carrier
    rw [conditions.2.2, conditions.2.1] at loaded
    have loads := ShapeWord.loads linked fields readback
    obtain ⟨values, length, holds⟩ := exists_list (holds := fun index value =>
      ∀ field, ((elements.map (ShapeWord.ofWord items)).map (·.source address))[index]? =
        some field → allocation.ValueRelation field value ∧
          memory.load .int64 block (24 + 8 * index) = some value)
      (count := ((elements.map (ShapeWord.ofWord items)).map (·.source address)).length)
      fun index bound => by
        obtain ⟨value, related, load⟩ := loads index _ (List.getElem?_eq_getElem bound)
        refine ⟨value, fun field found => ?_⟩
        rw [List.getElem?_eq_getElem bound, Option.some.injEq] at found
        exact found ▸ ⟨related, load⟩
    have elementsLength :
        ((elements.map (ShapeWord.ofWord items)).map (·.source address)).length =
          elements.length := by
      rw [List.length_map, List.length_map]
    have held := StaticHeld.array (codes := codes) (allocation := allocation) (memory := memory)
      (block := block)
      (elements := (elements.map (ShapeWord.ofWord items)).map (·.source address)) values
      ⟨⟨⟨word, loaded⟩, by rw [elementsLength]; exact size, by rw [elementsLength]; exact capacity,
          Nat.le_refl _, by rw [elementsLength]; rwa [List.length_map] at fits⟩, length,
        fun index bound => by
          rw [show ((CertiLean.Source.Claim.arrayDataOffset + 8 * index : Nat) : Int) =
            24 + 8 * (index : Int) by unfold CertiLean.Source.Claim.arrayDataOffset; omega]
          exact (holds index bound _ (List.getElem?_eq_getElem (length ▸ bound))).2,
        fun counted => absurd rfl (counted trivial), nofun⟩
      (fun index bound valueBound =>
        (holds index valueBound _ (List.getElem?_eq_getElem bound)).1)
      (.ofHeaderWord valid (by decide) loaded
        (extractBitfield_setHeaderTagOther word LeanHeader.constants.arrayTag 0 (by decide)))
    simpa only [StaticShape.object, List.length_map] using held
  | @closure initializer objectHeader cName arity objects type_eq initializer_eq object_eq
      conditions =>
    obtain ⟨-, fields⟩ := sound
    obtain ⟨count, other, tag, arityFits, fixedFits⟩ := conditions
    obtain ⟨identifier, readBlock, target, identifier_eq, readSymbol, valid, references, carrier,
        targetSymbol, code, arityRead, fixedRead, readback⟩ :=
      certificate.groundClosureObject_readback initialized itemMember type_eq initializer_eq
        object_eq arityFits fixedFits
    cases identifier_eq
    cases symbol.symm.trans readSymbol
    obtain ⟨word, loaded⟩ := headerWord (objectHeader := objectHeader)
      (GroundObject.header_fits object_eq) carrier
    rw [tag, other] at loaded
    rw [count] at references
    have readable := certificate.groundObject_readable initialized itemMember type_eq (by decide)
      initializer_eq object_eq symbol
    have halfword : ∀ {number : Nat}, number < 2 ^ 16 →
        Value.int (UInt32.ofNat number) = halfwordValue number := by
      intro number fits
      refine congrArg Value.int (UInt32.toNat_inj.mp ?_)
      rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_trans fits (by decide)), UInt16.toNat_toUInt32,
        UInt16.toNat_ofNat_of_lt' fits]
    have size_eq : initDataListSize
        ((GroundObject.closure objectHeader cName arity objects.length objects).initializers
          LP64ClightContext.sourceIdentifier) = closureAllocationBytes objects.length := by
      simp only [GroundObject.initializers]
      rw [initDataListSize_append, initDataListSize_append, initDataListSize_wordInitializers]
      simp only [ObjectHeader.initializers, initDataListSize, initDataSize, closureAllocationBytes,
        closureArgumentOffset, Int.ofNat_eq_natCast]
      omega
    rw [size_eq] at readable
    exact .closure
      { validBlock := valid
        rcRead := ⟨0, references, rfl⟩
        headerWordRead := ⟨word, loaded⟩
        heapHeaderRead := fun writable => by rw [noAccess] at writable; cases writable
        functionRead := by
          rw [coded cName arity _ target rfl targetSymbol, ← Offset.ofInt_zero]
          exact code
        arityRead := arityRead.trans (congrArg some (halfword arityFits))
        fixedCountRead := by
          rw [List.length_map, List.length_map]
          exact fixedRead.trans (congrArg some (halfword fixedFits))
        fixedArgumentRead := fun index field found => by
          obtain ⟨value, related, load⟩ := ShapeWord.loads linked fields readback index field found
          refine ⟨value, related, ?_⟩
          rw [show closureArgumentOffset index = 24 + 8 * (index : Int) by
            unfold closureArgumentOffset; rw [Int.ofNat_eq_natCast]; omega]
          exact load
        storage := .persistent rfl (by
          rw [List.length_map, List.length_map, constructorBlockBytes_closure]
          exact readable) (noAccess _) }
  | @byteArray initializer objectHeader bytes type_eq initializer_eq object_eq conditions =>
    obtain ⟨identifier, readBlock, identifier_eq, readSymbol, valid, references, carrier, size,
        capacity, data⟩ :=
      certificate.groundByteArrayObject_readback initialized itemMember type_eq initializer_eq
        object_eq
    cases identifier_eq
    cases symbol.symm.trans readSymbol
    obtain ⟨count, other, tag⟩ := conditions
    obtain ⟨word, loaded⟩ := headerWord (objectHeader := objectHeader)
      (GroundObject.header_fits object_eq) carrier
    rw [tag, other] at loaded
    have small := GroundObject.ofInitializer?_byteArray_lt object_eq
    have bytes_eq : (bytes.map UInt8.ofNat).map UInt8.toNat = bytes := by
      rw [List.map_map]
      exact (List.map_congr_left fun byte member =>
        UInt8.toNat_ofNat_of_lt' (small byte member)).trans (List.map_id' bytes)
    have represents : GroundRepresents memory (ofProgram certificate.program)
        (.pointer block Offset.zero)
        (.byteArray ((bytes.map UInt8.ofNat).map UInt8.toNat)) := by
      rw [bytes_eq, ← Offset.ofInt_zero]
      rw [count] at references
      refine .byteArray block objectHeader.compactSize bytes valid references ?_ size capacity data
      rw [show objectHeader.carrier = objectHeader.compactSize + 2 ^ 16 +
          2 ^ 24 * LeanHeader.constants.scalarArrayTag by
        rw [ObjectHeader.carrier, other, tag, Nat.mul_one]] at carrier
      exact carrier
    have held := StaticHeld.byteArray (codes := codes) (allocation := allocation)
      (represents.byteArrayRep_holds (by rw [List.length_map]; exact sound))
      (.ofHeaderWord valid (by decide) loaded
        (extractBitfield_setHeaderTagOther word LeanHeader.constants.scalarArrayTag 1 (by decide)))
    simpa only [StaticShape.object, List.length_map] using held

end CertiLean.EmitC.Program

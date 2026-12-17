/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.Ground
import CertiLean.Simulation.Concrete.Body.GroundPersistent
import CertiLean.Simulation.Concrete.Main.DecRef

/-!
# Constructor statics: their source objects at the initial memory

Lean 4.35 emits a ground constructor closed term such as `(3, 4)` as a
`static const lean_ctor_object` value static whose words are its fields, and a pointer global
that holds its address. `Certificate.persistentConstructor?_headerRelation` gives the header of
such a static in the initial memory. This module states that the block of such a static
represents, in every block embedding, every constructor object whose fields its words encode
(boxed scalars, and addresses of other statics), and reads the source object of a static whose
fields are all boxed scalars:

* `ToClight.GroundWord.boxed?`: the payload `n` of the boxed scalar word `2 * n + 1`;
* `ToClight.GroundWord.Encodes environment embedding value word`: the word `word` holds the object
  field `value` in the block embedding `embedding`: a tagged scalar as its boxed word, a heap
  address below the source frontier as the address of a global whose block the embedding maps the
  address to;
* `Program.Certificate.persistentConstructor?_blockRelation`: in the initial memory of an LP64
  complete-program certificate, the block of a static that `persistentConstructor?` reads with a
  tag at most `RuntimeLimits.lean64.maxCtorTag` and one object field per word is valid; the
  uncounted constructor object with its tag and `m_other` and any object fields `fields`, one per
  word, is valid in the 64-bit runtime when every field is an object value, and the block
  represents it (`EmbeddedConstructorBlockRelation`) in every block embedding in which each word
  encodes its field (`GroundWord.Encodes`);
* `ToClight.flatConstructor? items name`: the source object `ToClight.flatObject` of a static that
  `persistentConstructor?` accepts, whose words are all object fields that are boxed scalars, with
  a tag at most `RuntimeLimits.lean64.maxCtorTag`: the uncounted constructor object with the tag
  and `m_other` of its header and the tagged object fields, with no `size_t` field and no scalar
  byte (`ToClight.flatConstructor?_eq_flatObject`);
* `ToClight.constructorObject? items value name`: the source object of a static that
  `persistentConstructor?` accepts with a tag at most `RuntimeLimits.lean64.maxCtorTag` and one
  object field per word, with the values `value` of its words as fields
  (`ToClight.constructorObject?_eq_some`);
* `ToClight.flatConstructorStatics items names`: the kernel check that the pointer global of each
  name holds the address of a global that `flatConstructor?` reads
  (`ToClight.exists_of_flatConstructorStatics`);
* `Program.Certificate.flatConstructor?_blockRelation`: in the initial memory of an LP64
  complete-program certificate, the block of a static that `flatConstructor?` reads is valid, the
  object is uncounted and valid in the 64-bit runtime, and the block represents it in every block
  embedding (`EmbeddedConstructorBlockRelation`), in persistent storage (the case of
  `persistentConstructor?_blockRelation` whose fields are the boxed scalars of the words);
* `Global.getElem?_of_mapM_eq_some`: an element of the result of a `mapM` in `Option` is the image
  of the element at its index.
-/

namespace CertiLean.CompCert.V318.Concrete.Global

/-- A list that `mapM` maps in `Option` has at each index an element that the function maps to the
element of the result at that index. -/
theorem getElem?_of_mapM_eq_some {α β : Type} {f : α → Option β} :
    ∀ {inputs : List α} {outputs : List β}, inputs.mapM f = some outputs →
      ∀ (index : Nat) (output : β), outputs[index]? = some output →
        ∃ input, inputs[index]? = some input ∧ f input = some output
  | [], outputs, mapped, index, output, lookup => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at mapped
      subst mapped
      simp at lookup
  | input :: inputs, outputs, mapped, index, output, lookup => by
      rw [List.mapM_cons] at mapped
      cases head_eq : f input with
      | none => simp [head_eq] at mapped
      | some head =>
          cases tail_eq : inputs.mapM f with
          | none => simp [head_eq, tail_eq] at mapped
          | some tail =>
              simp only [head_eq, tail_eq, Option.bind_some, pure,
                Option.some.injEq, bind] at mapped
              subst mapped
              cases index with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup ⊢
                  exact ⟨input, rfl, lookup ▸ head_eq⟩
              | succ index =>
                  simp only [List.getElem?_cons_succ] at lookup ⊢
                  exact getElem?_of_mapM_eq_some tail_eq index output lookup

end CertiLean.CompCert.V318.Concrete.Global

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318

/-- The payload `n` of the word `2 * n + 1` of a boxed scalar, for `n` below the bound of the
small naturals of the 64-bit runtime; none for an even number and for an address. -/
def GroundWord.boxed? : GroundWord → Option Nat
  | .number word =>
      if word % 2 = 1 ∧ word / 2 < CertiLean.Runtime.smallNatBound
          CertiLean.RuntimeLimits.lean64 then
        some (word / 2)
      else
        none
  | .address _ => none

/-- The source object of a persistent constructor static with the header `header` whose words are
the boxed object fields `payloads`: the uncounted header with the tag and `m_other` of `header`,
the tagged object fields `payloads`, and no `size_t` field and no scalar byte. -/
def flatObject (header : ObjectHeader) (payloads : List Nat) : CertiLean.Runtime.HeapObject where
  header := { references := .uncounted, tag := header.tag, other := header.other }
  payload := .constructor (payloads.map .tagged) [] []

/-- The source object of the constructor static `name` among the items `items`, when
`persistentConstructor?` accepts it, every word is an object field (`m_other` is the number of
words) that is a boxed scalar (`GroundWord.boxed?`) and the tag is at most
`RuntimeLimits.lean64.maxCtorTag`: `flatObject` of its header and the payloads of its fields. -/
def flatConstructor? (items : List Surface.ExternalItem) (name : String) :
    Option CertiLean.Runtime.HeapObject :=
  match persistentConstructor? items name with
  | none => none
  | some (header, objects) =>
      match objects.mapM GroundWord.boxed? with
      | none => none
      | some payloads =>
          if header.tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag ∧
              header.other = objects.length then
            some (flatObject header payloads)
          else
            none

/-- Every source object that `flatConstructor?` reads is `flatObject` of some header and payloads:
an uncounted constructor object with tagged object fields, no `size_t` field and no scalar byte. -/
theorem flatConstructor?_eq_flatObject {items : List Surface.ExternalItem} {name : String}
    {object : CertiLean.Runtime.HeapObject} (read : flatConstructor? items name = some object) :
    ∃ header payloads, object = flatObject header payloads := by
  unfold flatConstructor? at read
  split at read
  · cases read
  · split at read
    · cases read
    · split at read
      · exact ⟨_, _, (Option.some.inj read).symm⟩
      · cases read

/-- The source object of the constructor static `name` among the items `items` whose words have
the source values `value`, when `persistentConstructor?` accepts it, every word is an object field
(`m_other` is the number of words) and the tag is at most `RuntimeLimits.lean64.maxCtorTag`: the
uncounted constructor object with the tag and `m_other` of its header, the values of its words as
object fields, and no `size_t` field and no scalar byte. -/
def constructorObject? (items : List Surface.ExternalItem)
    (value : GroundWord → CertiLean.Runtime.Value) (name : String) :
    Option CertiLean.Runtime.HeapObject :=
  match persistentConstructor? items name with
  | none => none
  | some (header, words) =>
      if header.tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag ∧
          header.other = words.length then
        some { header := { references := .uncounted, tag := header.tag, other := header.other }
               payload := .constructor (words.map value) [] [] }
      else
        none

/-- `constructorObject?` reads the object `object` exactly when `persistentConstructor?` reads a
header and words with a tag at most `RuntimeLimits.lean64.maxCtorTag` and one object field per
word, and `object` is the uncounted constructor object of that header with the values of the words
as object fields. -/
theorem constructorObject?_eq_some {items : List Surface.ExternalItem}
    {value : GroundWord → CertiLean.Runtime.Value} {name : String}
    {object : CertiLean.Runtime.HeapObject} :
    constructorObject? items value name = some object ↔
      ∃ header words, persistentConstructor? items name = some (header, words) ∧
        (header.tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag ∧
          header.other = words.length) ∧
        object = { header := { references := .uncounted, tag := header.tag, other := header.other }
                   payload := .constructor (words.map value) [] [] } := by
  unfold constructorObject?
  constructor
  · intro read
    cases persistent : persistentConstructor? items name with
    | none => simp [persistent] at read
    | some pair =>
      obtain ⟨header, words⟩ := pair
      simp only [persistent] at read
      by_cases bounds : header.tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag ∧
          header.other = words.length
      · rw [ite_eq_left bounds, Option.some.injEq] at read
        exact ⟨header, words, rfl, bounds, read.symm⟩
      · rw [ite_eq_right bounds] at read
        cases read
  · rintro ⟨header, words, persistent, bounds, rfl⟩
    simp only [persistent]
    exact ite_eq_left bounds

/-- The check of the constructor statics of the ground statics `names` (each name with the C name
of its pointer global) among the items `items`: the pointer global of each holds the address of a
global (`pointerTarget?`) that `flatConstructor?` reads as a source object. -/
def flatConstructorStatics (items : List Surface.ExternalItem) (names : List (Lean.Name × String)) :
    Bool :=
  names.all fun entry =>
    match pointerTarget? items entry.2 with
    | some target => (flatConstructor? items target).isSome
    | none => false

/-- `flatConstructorStatics` is sound: the pointer global of each name holds the address of a
global that `flatConstructor?` reads as a source object. -/
theorem exists_of_flatConstructorStatics {items : List Surface.ExternalItem}
    {names : List (Lean.Name × String)} (checked : flatConstructorStatics items names = true) :
    ∀ entry ∈ names, ∃ target object,
      pointerTarget? items entry.2 = some target ∧ flatConstructor? items target = some object := by
  intro entry member
  simp only [flatConstructorStatics, List.all_eq_true] at checked
  have read := checked entry member
  split at read
  · rename_i target found
    obtain ⟨object, object_eq⟩ := Option.isSome_iff_exists.mp read
    exact ⟨target, object, found, object_eq⟩
  · cases read

/-- The word `word` of a constructor static holds the object field `value` in the block embedding
`embedding`, for the symbols of `environment`: the tagged scalar `n` is the boxed scalar word of
payload `n` (`GroundWord.boxed?`), and the heap address `a` is the address of a global whose LP64
Clight identifier names the block that `embedding` maps `a` to, with `a` below the source frontier
of `embedding`. No other pair of a value and a word matches. -/
def GroundWord.Encodes (environment : CertiLean.CompCert.V318.Concrete.Global.Environment)
    {sourceNext : CertiLean.CompCert.V318.Concrete.Runtime.SourceAddress}
    {targetNext : CertiLean.CompCert.V318.Concrete.Block}
    (embedding : CertiLean.CompCert.V318.Concrete.Runtime.BlockEmbedding sourceNext targetNext) :
    CertiLean.Runtime.Value → GroundWord → Prop
  | .tagged payload, word => word.boxed? = some payload
  | .heap location, .address global =>
      location < sourceNext ∧
        environment.findSymbol (LP64ClightContext.sourceIdentifier global) =
          some (embedding.toBlock location)
  | _, _ => False

end CertiLean.EmitC.ToClight

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/--
**A constructor static of the initial memory represents every object whose fields its words
encode.** In the initial memory of an LP64 complete-program certificate, the block of a
constructor static that `persistentConstructor?` reads with the header `objectHeader` and the
words `words`, with a tag at most `RuntimeLimits.lean64.maxCtorTag` and `m_other` the number of
words, is valid. For any object fields `fields`, one per word, the uncounted constructor object
with the tag and `m_other` of `objectHeader`, the object fields `fields`, no `size_t` field and no
scalar byte is valid in the 64-bit runtime when every field is an object value, and the block
represents it (`EmbeddedConstructorBlockRelation`) in every block embedding in which each word
encodes the field at its index (`ToClight.GroundWord.Encodes`): the tag at bit 24 of the header
word, each field at offset `8 + 8 * i`, and the header relation of
`Certificate.persistentConstructor?_headerRelation` in persistent storage.
-/
theorem Certificate.persistentConstructor?_blockRelation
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
    {name : String} {objectHeader : ToClight.ObjectHeader} {words : List ToClight.GroundWord}
    (read : ToClight.persistentConstructor? certificate.surfaceUnit.items name =
      some (objectHeader, words))
    (bounds : objectHeader.tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag ∧
      objectHeader.other = words.length) :
    ∃ block,
      (ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier name) =
          some block ∧
        memory.validBlock block ∧
        ∀ fields : List SourceValue, fields.length = words.length →
          (CertiLean.Runtime.allObjectValues fields →
            CertiLean.Runtime.HeapObject.Valid CertiLean.RuntimeLimits.lean64
              { header := { references := .uncounted, tag := objectHeader.tag,
                            other := objectHeader.other }
                payload := .constructor fields [] [] }) ∧
          ∀ {sourceNext : SourceAddress} {targetNext : Block}
            (embedding : BlockEmbedding sourceNext targetNext),
            (∀ (index : Nat) (field : SourceValue) (word : ToClight.GroundWord),
              fields[index]? = some field → words[index]? = some word →
              ToClight.GroundWord.Encodes (ofProgram certificate.program) embedding field word) →
            ∀ ids : ProjectionHeaderClight.Identifiers,
              EmbeddedConstructorBlockRelation ids embedding
                { references := .uncounted, tag := objectHeader.tag, other := objectHeader.other }
                fields [] [] memory block := by
  obtain ⟨definition, initializer, member, name_eq, type_eq, const_eq, initializer_eq,
    object_eq, conditions, compactSize_eq⟩ := ToClight.persistentConstructor?_eq_some read
  subst name_eq
  obtain ⟨identifier, block, identifier_eq, symbol, valid, headerRelation⟩ :=
    certificate.groundConstructorObject_headerRelation initialized member type_eq const_eq
      initializer_eq object_eq conditions compactSize_eq
  obtain ⟨readIdentifier, readBlock, readIdentifier_eq, readSymbol, -, -, -, readback⟩ :=
    certificate.groundConstructorObject_readback initialized member type_eq initializer_eq
      object_eq
  rw [identifier_eq, Option.some.injEq] at readIdentifier_eq
  subst readIdentifier_eq
  rw [symbol, Option.some.injEq] at readSymbol
  subst readSymbol
  cases identifier_eq
  have fits := ToClight.GroundObject.constructor_fits object_eq
  simp only [ToClight.ObjectHeader.fits, Bool.and_eq_true, decide_eq_true_eq] at fits
  obtain ⟨⟨⟨-, -⟩, otherFits⟩, tagFits⟩ := fits
  refine ⟨block, symbol, valid, fun fields length_eq => ⟨fun objects => ?_, ?_⟩⟩
  · refine ⟨trivial, bounds.1, bounds.2.trans length_eq.symm, ?_, ?_, objects⟩
    · rw [length_eq, ← bounds.2]
      exact Nat.lt_of_lt_of_le otherFits (by decide)
    · simp only [List.length_nil]
      decide
  · intro sourceNext targetNext embedding encodes ids
    have wordAt : ∀ index field, fields[index]? = some field →
        ∃ word, words[index]? = some word ∧ index < objectHeader.other ∧
          ToClight.GroundWord.Encodes (ofProgram certificate.program) embedding field word := by
      intro index field fieldAt
      have below : index < words.length := length_eq ▸ (List.getElem?_eq_some_iff.mp fieldAt).1
      exact ⟨words[index], List.getElem?_eq_getElem below, bounds.2 ▸ below,
        encodes index field _ fieldAt (List.getElem?_eq_getElem below)⟩
    have relation :
        ConstructorHeaderRelation
          { references := .uncounted, tag := objectHeader.tag, other := objectHeader.other }
          fields.length ([] : List UInt64).length ([] : List UInt8).length memory block := by
      have scalarCount : 8 * (words.length - objectHeader.other) = 0 := by
        rw [bounds.2, Nat.sub_self]
      rw [scalarCount] at headerRelation
      simpa only [length_eq, ← bounds.2, List.length_nil] using headerRelation
    exact {
      layout := {
        validBlock := valid
        tagFits := Nat.lt_of_lt_of_le tagFits (by decide)
        tagRead := DecRefRuntimeLayer.tagRead_of_headerLoad relation.headerWordRead tagFits
        objectFieldRead := by
          intro index sourceValue fieldAt
          obtain ⟨word, wordAt, indexBelow, encoded⟩ := wordAt index sourceValue fieldAt
          obtain ⟨wordBelow, wordEq⟩ := List.getElem?_eq_some_iff.mp wordAt
          have back := readback index wordBelow
          rw [wordEq] at back
          have indexFit : index < 256 := by omega
          cases sourceValue with
          | tagged payload =>
            cases word with
            | address target =>
              simp [ToClight.GroundWord.Encodes, ToClight.GroundWord.boxed?] at encoded
            | number value =>
              simp only [ToClight.GroundWord.Encodes, ToClight.GroundWord.boxed?] at encoded
              by_cases shape : value % 2 = 1 ∧ value / 2 <
                  CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64
              · rw [ite_eq_left shape, Option.some.injEq] at encoded
                subst encoded
                refine ⟨.long (taggedWord (value / 2)), .tagged _ shape.2, ?_⟩
                unfold Memory.dereference
                simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
                  ObjectHeaderIdentifiers.objectPointerType, accessMode]
                rw [constructorObjectFieldOffset_intOfNat index indexFit]
                have value_eq : 2 * (value / 2) + 1 = value := by omega
                simp only [GroundWordReadback] at back
                simp only [taggedWord, value_eq]
                exact back
              · rw [ite_eq_right shape] at encoded
                cases encoded
          | heap address =>
            cases word with
            | number value => exact encoded.elim
            | address target =>
              obtain ⟨-, targetSymbol⟩ := encoded
              obtain ⟨targetBlock, readSymbol, load⟩ := back
              rw [targetSymbol, Option.some.injEq] at readSymbol
              subst readSymbol
              refine ⟨.pointer (embedding.toBlock address) Offset.zero, .heap address, ?_⟩
              unfold Memory.dereference
              simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
                ObjectHeaderIdentifiers.objectPointerType, accessMode]
              rw [constructorObjectFieldOffset_intOfNat index indexFit]
              rw [Offset.ofInt_zero] at load
              exact load
          | scalar scalar => exact encoded.elim }
      objectFieldsAllocated := by
        intro index sourceValue fieldAt
        obtain ⟨word, -, -, encoded⟩ := wordAt index sourceValue fieldAt
        cases sourceValue with
        | tagged payload => trivial
        | heap address =>
          cases word with
          | number value => exact encoded.elim
          | address target => exact encoded.1
        | scalar scalar => trivial
      headerRead := relation }

/--
**A flat constructor static of the initial memory is the persistent constructor object of its
source object.** In the initial memory of an LP64 complete-program certificate, the block of a
constructor static that `flatConstructor?` reads as the source object `object` is valid, `object`
is uncounted and valid in the 64-bit runtime, and the block represents `object` in every block
embedding (`EmbeddedConstructorBlockRelation`): the tag at bit 24 of the header word, each boxed
object field at offset `8 + 8 * i` (a tagged value, which no embedding moves), and the header
relation of `Certificate.persistentConstructor?_headerRelation` in persistent storage. This is
`Certificate.persistentConstructor?_blockRelation` with the boxed scalars of the words as fields.
-/
theorem Certificate.flatConstructor?_blockRelation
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
    {name : String} {object : CertiLean.Runtime.HeapObject}
    (read : ToClight.flatConstructor? certificate.surfaceUnit.items name = some object) :
    ∃ block,
      (ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier name) =
          some block ∧
        memory.validBlock block ∧
        object.header.references = .uncounted ∧
        object.Valid CertiLean.RuntimeLimits.lean64 ∧
        ∀ objectFields usizeFields scalarBytes,
          object.payload = .constructor objectFields usizeFields scalarBytes →
          ∀ (ids : ProjectionHeaderClight.Identifiers) {sourceNext : SourceAddress}
            {targetNext : Block} (embedding : BlockEmbedding sourceNext targetNext),
            EmbeddedConstructorBlockRelation ids embedding object.header objectFields
              usizeFields scalarBytes memory block := by
  unfold ToClight.flatConstructor? at read
  cases persistent : ToClight.persistentConstructor? certificate.surfaceUnit.items name with
  | none => simp [persistent] at read
  | some pair =>
    obtain ⟨objectHeader, objects⟩ := pair
    simp only [persistent] at read
    cases boxed : objects.mapM ToClight.GroundWord.boxed? with
    | none => simp [boxed] at read
    | some payloads =>
      simp only [boxed] at read
      by_cases bounds : objectHeader.tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag ∧
          objectHeader.other = objects.length
      · rw [ite_eq_left bounds, Option.some.injEq] at read
        subst read
        obtain ⟨block, symbol, valid, relation⟩ :=
          certificate.persistentConstructor?_blockRelation initialized persistent bounds
        have length_eq :
            (payloads.map CertiLean.Runtime.Value.tagged).length = objects.length := by
          rw [List.length_map, length_of_mapM_eq_some boxed]
        obtain ⟨objectValid, embedded⟩ := relation _ length_eq
        refine ⟨block, symbol, valid, rfl, objectValid ?_, ?_⟩
        · intro value member
          obtain ⟨payload, -, rfl⟩ := List.mem_map.mp member
          trivial
        · intro objectFields usizeFields scalarBytes payload ids sourceNext targetNext embedding
          simp only [ToClight.flatObject, CertiLean.Runtime.Payload.constructor.injEq] at payload
          obtain ⟨rfl, rfl, rfl⟩ := payload
          refine embedded embedding (fun index field word fieldAt wordAt => ?_) ids
          rw [List.getElem?_map] at fieldAt
          cases payloadAt : payloads[index]? with
          | none => simp [payloadAt] at fieldAt
          | some payload =>
            simp only [payloadAt, Option.map_some, Option.some.injEq] at fieldAt
            subst fieldAt
            obtain ⟨boxedWord, boxedAt, boxed_eq⟩ :=
              getElem?_of_mapM_eq_some boxed index payload payloadAt
            rw [wordAt, Option.some.injEq] at boxedAt
            subst boxedAt
            exact boxed_eq
      · rw [ite_eq_right bounds] at read
        cases read

end CertiLean.EmitC.Program

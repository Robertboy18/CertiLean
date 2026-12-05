/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import LeanCodegen.Simulation.Concrete.Body.Ground
import LeanCodegen.Simulation.Concrete.Body.GroundPersistent
import LeanCodegen.Simulation.Concrete.Main.DecRef

/-!
# Flat constructor statics: their source objects at the initial memory

Lean 4.35 emits a simple ground constructor closed term such as `(3, 4)` as a
`static const lean_ctor_object` value static whose words are its fields, and a pointer global
that holds its address. `Certificate.persistentConstructor?_headerRelation` gives the header of
such a static in the initial memory. This module reads the source object of a static whose fields
are all boxed scalars and states that its block represents it in every block embedding:

* `ToClight.GroundWord.boxed?`: the payload `n` of the boxed scalar word `2 * n + 1`;
* `ToClight.flatConstructor? items name`: the source object `ToClight.flatObject` of a static that
  `persistentConstructor?` accepts, whose words are all object fields that are boxed scalars, with
  a tag at most `RuntimeLimits.lean64.maxCtorTag`: the uncounted constructor object with the tag
  and `m_other` of its header and the tagged object fields, with no `size_t` field and no scalar
  byte (`ToClight.flatConstructor?_eq_flatObject`);
* `ToClight.flatConstructorStatics items names`: the kernel check that the pointer global of each
  name holds the address of a global that `flatConstructor?` reads
  (`ToClight.exists_of_flatConstructorStatics`);
* `Program.Certificate.flatConstructor?_blockRelation`: in the initial memory of an LP64
  complete-program certificate, the block of a static that `flatConstructor?` reads is valid, the
  object is uncounted and valid in the 64-bit runtime, and the block represents it in every block
  embedding (`EmbeddedConstructorBlockRelation`), in persistent storage;
* `Global.getElem?_of_mapM_eq_some`: an element of the result of a `mapM` in `Option` is the image
  of the element at its index.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Global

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

end LeanCodegen.CompCert.V318.Concrete.Global

namespace LeanCodegen.EmitC.ToClight

open LeanCodegen.CompCert.V318

/-- The payload `n` of the word `2 * n + 1` of a boxed scalar, for `n` below the bound of the
small naturals of the 64-bit runtime; none for an even number and for an address. -/
def GroundWord.boxed? : GroundWord → Option Nat
  | .number word =>
      if word % 2 = 1 ∧ word / 2 < LeanCodegen.Runtime.smallNatBound
          LeanCodegen.RuntimeLimits.lean64 then
        some (word / 2)
      else
        none
  | .address _ => none

/-- The source object of a persistent constructor static with the header `header` whose words are
the boxed object fields `payloads`: the uncounted header with the tag and `m_other` of `header`,
the tagged object fields `payloads`, and no `size_t` field and no scalar byte. -/
def flatObject (header : ObjectHeader) (payloads : List Nat) : LeanCodegen.Runtime.HeapObject where
  header := { references := .uncounted, tag := header.tag, other := header.other }
  payload := .constructor (payloads.map .tagged) [] []

/-- The source object of the constructor static `name` among the items `items`, when
`persistentConstructor?` accepts it, every word is an object field (`m_other` is the number of
words) that is a boxed scalar (`GroundWord.boxed?`) and the tag is at most
`RuntimeLimits.lean64.maxCtorTag`: `flatObject` of its header and the payloads of its fields. -/
def flatConstructor? (items : List Surface.ExternalItem) (name : String) :
    Option LeanCodegen.Runtime.HeapObject :=
  match persistentConstructor? items name with
  | none => none
  | some (header, objects) =>
      match objects.mapM GroundWord.boxed? with
      | none => none
      | some payloads =>
          if header.tag ≤ LeanCodegen.RuntimeLimits.lean64.maxCtorTag ∧
              header.other = objects.length then
            some (flatObject header payloads)
          else
            none

/-- Every source object that `flatConstructor?` reads is `flatObject` of some header and payloads:
an uncounted constructor object with tagged object fields, no `size_t` field and no scalar byte. -/
theorem flatConstructor?_eq_flatObject {items : List Surface.ExternalItem} {name : String}
    {object : LeanCodegen.Runtime.HeapObject} (read : flatConstructor? items name = some object) :
    ∃ header payloads, object = flatObject header payloads := by
  unfold flatConstructor? at read
  split at read
  · cases read
  · split at read
    · cases read
    · split at read
      · exact ⟨_, _, (Option.some.inj read).symm⟩
      · cases read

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

end LeanCodegen.EmitC.ToClight

namespace LeanCodegen.EmitC.Program

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Global
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

/--
**A flat constructor static of the initial memory is the persistent constructor object of its
source object.** In the initial memory of an LP64 complete-program certificate, the block of a
constructor static that `flatConstructor?` reads as the source object `object` is valid, `object`
is uncounted and valid in the 64-bit runtime, and the block represents `object` in every block
embedding (`EmbeddedConstructorBlockRelation`): the tag at bit 24 of the header word, each boxed
object field at offset `8 + 8 * i` (a tagged value, which no embedding moves), and the header
relation of `Certificate.persistentConstructor?_headerRelation` in persistent storage.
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
    {name : String} {object : LeanCodegen.Runtime.HeapObject}
    (read : ToClight.flatConstructor? certificate.surfaceUnit.items name = some object) :
    ∃ block,
      (ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier name) =
          some block ∧
        memory.validBlock block ∧
        object.header.references = .uncounted ∧
        object.Valid LeanCodegen.RuntimeLimits.lean64 ∧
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
      by_cases bounds : objectHeader.tag ≤ LeanCodegen.RuntimeLimits.lean64.maxCtorTag ∧
          objectHeader.other = objects.length
      · rw [ite_eq_left bounds, Option.some.injEq] at read
        subst read
        obtain ⟨definition, initializer, member, name_eq, type_eq, const_eq, initializer_eq,
          object_eq, conditions, compactSize_eq⟩ :=
          ToClight.persistentConstructor?_eq_some persistent
        subst name_eq
        obtain ⟨identifier, block, identifier_eq, symbol, valid, headerRelation⟩ :=
          certificate.groundConstructorObject_headerRelation initialized member type_eq const_eq
            initializer_eq object_eq conditions compactSize_eq
        obtain ⟨readIdentifier, readBlock, readIdentifier_eq, readSymbol, -, -, -, words⟩ :=
          certificate.groundConstructorObject_readback initialized member type_eq initializer_eq
            object_eq
        rw [identifier_eq, Option.some.injEq] at readIdentifier_eq
        subst readIdentifier_eq
        rw [symbol, Option.some.injEq] at readSymbol
        subst readSymbol
        cases identifier_eq
        have length_eq : payloads.length = objectHeader.other := by
          rw [length_of_mapM_eq_some boxed, bounds.2]
        have fits := ToClight.GroundObject.constructor_fits object_eq
        simp only [ToClight.ObjectHeader.fits, Bool.and_eq_true, decide_eq_true_eq] at fits
        obtain ⟨⟨⟨-, -⟩, otherFits⟩, tagFits⟩ := fits
        refine ⟨block, symbol, valid, rfl, ?_, ?_⟩
        · refine ⟨trivial, bounds.1, ?_, ?_, ?_, ?_⟩
          · simp [ToClight.flatObject, length_eq]
          · simp only [List.length_map, length_eq]
            exact Nat.lt_of_lt_of_le otherFits (by decide)
          · simp only [List.length_nil]
            decide
          · intro value member
            obtain ⟨payload, -, rfl⟩ := List.mem_map.mp member
            trivial
        · intro objectFields usizeFields scalarBytes payload ids sourceNext targetNext embedding
          simp only [ToClight.flatObject, LeanCodegen.Runtime.Payload.constructor.injEq] at payload
          obtain ⟨rfl, rfl, rfl⟩ := payload
          have relation :
              ConstructorHeaderRelation
                { references := .uncounted, tag := objectHeader.tag, other := objectHeader.other }
                (payloads.map LeanCodegen.Runtime.Value.tagged).length ([] : List UInt64).length
                ([] : List UInt8).length memory block := by
            have scalarCount : 8 * (objects.length - objectHeader.other) = 0 := by
              rw [bounds.2, Nat.sub_self]
            rw [scalarCount] at headerRelation
            simpa only [List.length_map, length_eq, List.length_nil] using headerRelation
          exact {
            layout := {
              validBlock := valid
              tagFits := Nat.lt_of_lt_of_le tagFits (by decide)
              tagRead := DecRefRuntimeLayer.tagRead_of_headerLoad relation.headerWordRead tagFits
              objectFieldRead := by
                intro index sourceValue field
                rw [List.getElem?_map] at field
                cases payloadAt : payloads[index]? with
                | none => simp [payloadAt] at field
                | some payload =>
                  simp only [payloadAt, Option.map_some, Option.some.injEq] at field
                  subst field
                  obtain ⟨word, wordAt, boxedWord⟩ :=
                    getElem?_of_mapM_eq_some boxed index payload payloadAt
                  have indexBelow : index < objectHeader.other := by
                    have := (List.getElem?_eq_some_iff.mp payloadAt).1
                    omega
                  obtain ⟨wordBelow, wordEq⟩ := List.getElem?_eq_some_iff.mp wordAt
                  have readback := words index wordBelow
                  rw [wordEq] at readback
                  cases word with
                  | address target => simp [ToClight.GroundWord.boxed?] at boxedWord
                  | number value =>
                    simp only [ToClight.GroundWord.boxed?] at boxedWord
                    by_cases shape : value % 2 = 1 ∧ value / 2 <
                        LeanCodegen.Runtime.smallNatBound LeanCodegen.RuntimeLimits.lean64
                    · rw [ite_eq_left shape, Option.some.injEq] at boxedWord
                      subst boxedWord
                      refine ⟨.long (taggedWord (value / 2)), .tagged _ shape.2, ?_⟩
                      have indexFit : index < 256 := by omega
                      unfold Memory.dereference
                      simp only [Memory.dereferenceLocation, Memory.State.loadPointer_eq,
                        ProjectionHeaderClight.objectPointerType, accessMode]
                      rw [constructorObjectFieldOffset_intOfNat index indexFit]
                      have value_eq : 2 * (value / 2) + 1 = value := by omega
                      simp only [GroundWordReadback] at readback
                      simp only [taggedWord, value_eq]
                      exact readback
                    · rw [ite_eq_right shape] at boxedWord
                      cases boxedWord }
            objectFieldsAllocated := by
              intro index sourceValue field
              rw [List.getElem?_map] at field
              cases payloadAt : payloads[index]? with
              | none => simp [payloadAt] at field
              | some payload =>
                simp only [payloadAt, Option.map_some, Option.some.injEq] at field
                subst field
                trivial
            headerRead := relation }
      · rw [ite_eq_right bounds] at read
        cases read

end LeanCodegen.EmitC.Program

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.ArrayGroundValues

/-!
# The kernel's check of string and constructor statics

A body of the array route may read ground statics of two kinds: strings, which
`Closing.Input.groundStringCheck` checks, and closed constructor objects, which
`Closing.Input.constructorStaticCheck` checks. A constructor static may name other statics of the
table: its fields are boxed scalars or the addresses of closed terms. The check here asks each
static to pass one of the two checks; a constructor static must also have no string value, so that
the two cases do not overlap.

* `constructorWordValue items names address word`: the source value of a word of a constructor
  static when the statics of the table `names` are at the source addresses `address`: a boxed
  scalar, or the address of a static whose pointer global points to the global of the word.
* `StaticField.isWord items names field word`: the word holds the field of the constructor static
  of the declaration: the boxed scalar of a scalar field, and the address of the global that the
  pointer global of the static named by a closed-term field points to.
* `Closing.Input.constructorStaticCheck`, `Closing.Input.of_constructorStaticCheck`: the kernel's
  check of one constructor static against the table, and its soundness.
* `Closing.Input.groundValueCheck`: the check of the whole table.
* `Closing.Input.of_groundValueCheck`: it is sound: each static passes the string check on its
  one-entry table, or has no string value and passes the constructor check against the table.
* `Closing.Input.groundValueInitialWorld`: a table of names that passes `groundReadCheck` and the
  check has the world `GroundValueInitialWorld` at the program's initial memory.
* `Closing.Input.groundValueInitialRuns_of_refines`: a body of the array route at such a table
  whose claim `ArrayGroundCallRefines` holds at every source address runs from the initial memory
  and the initial source state of that world (`ArrayGroundValueInitialRuns`).

## Scope

Every program, every table of statics and every list of strings.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- The source value of the word `word` of a constructor static when the ground statics `names`
(each name with the C name of its pointer global) among the items `items` are at the source
addresses `address`: the boxed scalar of the payload of a word that `GroundWord.boxed?` reads (and
of the payload zero for another number), and the address of the first static of `names` whose
pointer global points to the global of an address word (`pointerTarget?`; the address zero when
there is none). -/
def constructorWordValue (items : List Surface.ExternalItem) (names : List (Name × String))
    (address : Name → SourceAddress) : ToClight.GroundWord → CertiLean.Runtime.Value
  | .number value => .tagged ((ToClight.GroundWord.number value).boxed?.getD 0)
  | .address global =>
      .heap (match names.find? fun entry => ToClight.pointerTarget? items entry.2 == some global with
        | some entry => address entry.1
        | none => 0)

/-- Whether the word `word` of a constructor static holds the field `field` of its constructor
static, for the ground statics `names` (each name with the C name of its pointer global) among the
items `items`: the word of a boxed scalar is the boxed scalar word of its payload
(`GroundWord.boxed?`), and the word of the address of the closed term `name` is the address of the
global that the pointer global of a static of `names` named `name` points to (`pointerTarget?`). -/
def StaticField.isWord (items : List Surface.ExternalItem) (names : List (Name × String)) :
    StaticField → ToClight.GroundWord → Bool
  | .scalar payload, word => word.boxed? == some payload
  | .static name, .address global =>
      names.any fun entry =>
        decide (entry.1 = name) && ToClight.pointerTarget? items entry.2 == some global
  | .static _, .number _ => false

namespace Closing.Input

variable {input : Input}

/-- The kernel's check of the constructor static `entry` (a name with the C name of its pointer
global) of `input` against the ground statics `names`: the pointer global points to a global
(`pointerTarget?`, among the items of the translation unit of `input.programCertificate`) that
`persistentConstructor?` reads with a tag at most `RuntimeLimits.lean64.maxCtorTag` and one object
field per word, and some recorded declaration of the name is a constructor static
(`constructorStatic?`) of that tag with one field per word, each held by the word at its index
(`StaticField.isWord`). -/
noncomputable def constructorStaticCheck (input : Input) (names : List (Name × String))
    (entry : Name × String) : Bool :=
  match (ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2).bind
      (ToClight.persistentConstructor? input.programCertificate.surfaceUnit.items) with
  | some (header, words) =>
      decide (header.tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag) &&
        decide (header.other = words.length) &&
        input.recording.internalized.declarations.toList.any fun static =>
          decide (static.name = entry.1) &&
            match constructorStatic? static with
            | some (tag, fields) =>
                decide (tag = header.tag) && decide (fields.length = words.length) &&
                  (fields.zip words).all fun pair =>
                    pair.1.isWord input.programCertificate.surfaceUnit.items names pair.2
            | none => false
  | none => false

/-- `constructorStaticCheck` is sound: the pointer global of the static points to a global that
`persistentConstructor?` reads with a tag at most `RuntimeLimits.lean64.maxCtorTag` and one object
field per word, and some recorded declaration of the name is a constructor static of that tag with
one field per word, each held by the word at its index (`StaticField.isWord`). -/
theorem of_constructorStaticCheck {names : List (Name × String)} {entry : Name × String}
    (checked : input.constructorStaticCheck names entry = true) :
    ∃ target header words,
      ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 = some target ∧
      ToClight.persistentConstructor? input.programCertificate.surfaceUnit.items target =
        some (header, words) ∧
      (header.tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag ∧
        header.other = words.length) ∧
      ∃ static ∈ input.recording.internalized.declarations.toList, static.name = entry.1 ∧
        ∃ fields, constructorStatic? static = some (header.tag, fields) ∧
          fields.length = words.length ∧
          ∀ (index : Nat) (field : StaticField) (word : ToClight.GroundWord),
            fields[index]? = some field → words[index]? = some word →
            field.isWord input.programCertificate.surfaceUnit.items names word = true := by
  unfold constructorStaticCheck at checked
  cases found : (ToClight.pointerTarget? input.programCertificate.surfaceUnit.items
      entry.2).bind (ToClight.persistentConstructor? input.programCertificate.surfaceUnit.items) with
  | none => simp [found] at checked
  | some pair =>
    obtain ⟨header, words⟩ := pair
    simp only [found, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at checked
    obtain ⟨target, pointer, read⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨bounds, static, staticMember, staticName, matched⟩ := checked
    refine ⟨target, header, words, pointer, read, bounds, static, staticMember, staticName, ?_⟩
    cases static_eq : constructorStatic? static with
    | none => simp [static_eq] at matched
    | some pair =>
      obtain ⟨tag, fields⟩ := pair
      simp only [static_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at matched
      obtain ⟨⟨rfl, lengthEq⟩, pairs⟩ := matched
      refine ⟨fields, rfl, lengthEq, fun index field word fieldAt wordAt => ?_⟩
      exact pairs (field, word)
        (List.mem_iff_getElem?.mpr ⟨index, List.getElem?_zip_eq_some.mpr ⟨fieldAt, wordAt⟩⟩)

/-- The kernel's check that each ground static of `names` (each name with the C name of its
pointer global) of `input` is a string static with a string of `strings` (`groundStringCheck` on
the one-entry table of that static), or a constructor static whose pointer global has no string
value (`pointerGroundValue?` with fuel 1) and that passes `constructorStaticCheck` against the
table `names`. The second case excludes string values so that each static has one object: the
string object, or the constructor object. -/
noncomputable def groundValueCheck (input : Input) (names : List (Name × String))
    (strings : List (Name × String)) : Bool :=
  names.all fun entry =>
    input.groundStringCheck [entry] strings ||
      ((match ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1
            entry.2 with
          | some (.string _) => false
          | _ => true) &&
        input.constructorStaticCheck names entry)

/-- `groundValueCheck` is sound: each static of `names` passes the string check
`groundStringCheck` on its one-entry table, or its pointer global has no string value and it passes
the constructor check `constructorStaticCheck` against the table `names`. -/
theorem of_groundValueCheck {names strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true) :
    ∀ entry ∈ names, input.groundStringCheck [entry] strings = true ∨
      ((∀ data, ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1
          entry.2 ≠ some (.string data)) ∧
        input.constructorStaticCheck names entry = true) := by
  intro entry member
  simp only [groundValueCheck, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true] at checked
  rcases checked entry member with string | ⟨guard, constructor⟩
  · exact Or.inl string
  · refine Or.inr ⟨fun data value => ?_, constructor⟩
    rw [value] at guard
    cases guard

/--
**A table of ground statics that passes `groundReadCheck` and `groundValueCheck` has a world of
string and constructor objects at the initial memory of the program.**

For the table `pointers` of the names `names` with their LP64 Clight identifiers, the initial
memory `memory` of the program exists and, at some source addresses `address`, world `allocation`
and objects `objects`, `GroundValueInitialWorld` holds. The object of a name is the ground string
object of the string its pointer global reads, and otherwise the constructor object that
`ToClight.constructorObject?` reads from the global its pointer global points to, with the source
values `constructorWordValue` of its words: boxed scalars, and the addresses of the statics of the
table whose pointer globals point to the globals its address words name. Names at one address have
one object, since their pointer globals point to one global.
-/
theorem groundValueInitialWorld {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (checked : input.groundValueCheck names strings = true) :
    ∃ memory, Global.initialMemory input.program.input = some memory ∧
      ∃ address allocation objects, GroundValueInitialWorld input.program
        input.recording.internalized.declarations.toList pointers strings memory address
        allocation objects := by
  classical
  obtain ⟨distinct, reads⟩ := of_groundReadCheck read
  have kinds := of_groundValueCheck checked
  subst table
  obtain ⟨memory, initialized⟩ := input.initialMemory_exists
  obtain ⟨address, allocation, placed, valid, avoids, frontier, onto⟩ :=
    GroundStatics.placed_avoids_initialMemory input.programCertificate initialized distinct
      reads
  have target := findSymbol_pointerTarget initialized placed reads
  have below : ∀ entry ∈ names, address entry.1 < allocation.sourceNext := by
    intro entry member
    obtain ⟨-, -, -, allocated, -⟩ := placed _ (List.mem_map_of_mem
      (f := fun entry : Name × String => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
      member)
    exact allocated
  -- A word that holds a field of a constructor static has the source value of that field and
  -- encodes it in the world: the address of a closed term is that of the first static whose
  -- pointer global points to the same global, whose block is the same, so the address is too.
  have fieldWord : ∀ (field : StaticField) (word : ToClight.GroundWord),
      field.isWord input.programCertificate.surfaceUnit.items names word = true →
        constructorWordValue input.programCertificate.surfaceUnit.items names address word =
            field.value address ∧
          ToClight.GroundWord.Encodes (Global.ofProgram input.programCertificate.program)
            allocation.embedding (field.value address) word := by
    intro field word isWord
    cases field with
    | scalar payload =>
      have boxed : word.boxed? = some payload := by
        simpa [StaticField.isWord] using isWord
      cases word with
      | address global => simp [ToClight.GroundWord.boxed?] at boxed
      | number value =>
        refine ⟨?_, boxed⟩
        simp only [constructorWordValue, boxed, Option.getD_some, StaticField.value]
    | static name =>
      cases word with
      | number value => simp [StaticField.isWord] at isWord
      | address global =>
        simp only [StaticField.isWord, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at isWord
        obtain ⟨entry, member, rfl, pointer⟩ := isWord
        obtain ⟨cTarget, cPointer, symbol⟩ := target entry member
        have targetEq : cTarget = global := Option.some.inj (cPointer.symm.trans pointer)
        rw [targetEq] at symbol
        cases found : names.find? (fun other =>
            ToClight.pointerTarget? input.programCertificate.surfaceUnit.items other.2 ==
              some global) with
        | none =>
          have missing := List.find?_eq_none.mp found entry member
          simp [pointer] at missing
        | some first =>
          have firstMember := List.mem_of_find?_eq_some found
          have firstPointer := List.find?_some found
          simp only [beq_iff_eq] at firstPointer
          obtain ⟨firstTarget, firstCPointer, firstSymbol⟩ := target first firstMember
          have firstEq : firstTarget = global :=
            Option.some.inj (firstCPointer.symm.trans firstPointer)
          rw [firstEq, symbol, Option.some.injEq] at firstSymbol
          have same := allocation.embedding.injective_below (below entry member)
            (below first firstMember) firstSymbol
          refine ⟨?_, below entry member, symbol⟩
          simp only [constructorWordValue, found, StaticField.value, same]
  -- The object of a static: its ground string when its pointer global has a string value, else
  -- the source object `constructorObject?` reads from the global it points to.
  let objectOf : Name × String → CertiLean.Runtime.HeapObject := fun entry =>
    match ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1 entry.2 with
    | some (.string data) => CertiLean.Runtime.HeapObject.groundString data
    | _ => ((ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2).bind
        (ToClight.constructorObject? input.programCertificate.surfaceUnit.items
          (constructorWordValue input.programCertificate.surfaceUnit.items names address))).getD
          (CertiLean.Runtime.HeapObject.groundString "")
  -- Two names at one address have pointer globals that point to one global (the `same` step of
  -- groundStringInitialWorld), so they have one object.
  have sameTarget : ∀ entry ∈ names, ∀ other ∈ names, address entry.1 = address other.1 →
      ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 =
        ToClight.pointerTarget? input.programCertificate.surfaceUnit.items other.2 := by
    intro entry member other otherMember sameAddress
    obtain ⟨cTarget, pointer, symbol⟩ := target entry member
    obtain ⟨otherTarget, otherPointer, otherSymbol⟩ := target other otherMember
    rw [sameAddress] at symbol
    cases LP64ClightContext.sourceIdentifier_injective
      ((Global.ofProgram_symbolsDistinct _).injective _ _ _ symbol otherSymbol)
    rw [pointer, otherPointer]
  have sameObject : ∀ entry ∈ names, ∀ other ∈ names, address entry.1 = address other.1 →
      objectOf entry = objectOf other := by
    intro entry member other otherMember sameAddress
    simp only [objectOf, ToClight.pointerGroundValue?_eq_bind,
      sameTarget entry member other otherMember sameAddress]
  let objectAt : SourceAddress → CertiLean.Runtime.HeapObject := fun location =>
    if exists_ : ∃ entry ∈ names, address entry.1 = location then
      objectOf (Classical.choose exists_)
    else CertiLean.Runtime.HeapObject.groundString ""
  have objectAt_eq : ∀ entry ∈ names, objectAt (address entry.1) = objectOf entry := by
    intro entry member
    have exists_ : ∃ other ∈ names, address other.1 = address entry.1 := ⟨entry, member, rfl⟩
    obtain ⟨chosenMember, chosenAddress⟩ := Classical.choose_spec exists_
    simp only [objectAt, dite_eq_left exists_]
    exact sameObject _ chosenMember _ member chosenAddress
  -- The object of a constructor static is its constructor object (the guard of
  -- `of_groundValueCheck` excludes a string value).
  have constructorObject : ∀ entry ∈ names,
      (∀ data, ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items 1 entry.2 ≠
        some (.string data)) →
      ∀ {cTarget object},
        ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 = some cTarget →
        ToClight.constructorObject? input.programCertificate.surfaceUnit.items
            (constructorWordValue input.programCertificate.surfaceUnit.items names address)
            cTarget = some object →
        objectOf entry = object := by
    intro entry member notString cTarget object pointer read
    simp only [objectOf]
    simp only [pointer, Option.bind_some, read, Option.getD_some]
  have objectValid : ∀ entry,
      (objectOf entry).Valid CertiLean.RuntimeLimits.lean64 := by
    intro entry
    simp only [objectOf]
    split
    · exact CertiLean.Runtime.HeapObject.groundString_valid _
    · cases bound : (ToClight.pointerTarget? input.programCertificate.surfaceUnit.items
          entry.2).bind (ToClight.constructorObject? input.programCertificate.surfaceUnit.items
            (constructorWordValue input.programCertificate.surfaceUnit.items names address)) with
      | none => exact CertiLean.Runtime.HeapObject.groundString_valid _
      | some object =>
          obtain ⟨cTarget, -, read⟩ := Option.bind_eq_some_iff.mp bound
          obtain ⟨header, words, persistent, bounds, rfl⟩ :=
            ToClight.constructorObject?_eq_some.mp read
          obtain ⟨block, -, -, relation⟩ :=
            input.programCertificate.persistentConstructor?_blockRelation initialized persistent
              bounds
          refine (relation (words.map (constructorWordValue
            input.programCertificate.surfaceUnit.items names address)) (by rw [List.length_map])).1
            ?_
          intro value member
          obtain ⟨word, -, rfl⟩ := List.mem_map.mp member
          cases word <;> trivial
  have objectCases : ∀ entry, (∃ data, objectOf entry = CertiLean.Runtime.HeapObject.groundString data) ∨
      ∃ cTarget, ToClight.pointerTarget? input.programCertificate.surfaceUnit.items entry.2 = some cTarget ∧
        ToClight.constructorObject? input.programCertificate.surfaceUnit.items
            (constructorWordValue input.programCertificate.surfaceUnit.items names address)
            cTarget = some (objectOf entry) := by
    intro entry
    simp only [objectOf]
    split
    · exact Or.inl ⟨_, rfl⟩
    · cases bound : (ToClight.pointerTarget? input.programCertificate.surfaceUnit.items
          entry.2).bind (ToClight.constructorObject? input.programCertificate.surfaceUnit.items
            (constructorWordValue input.programCertificate.surfaceUnit.items names address)) with
      | none => exact Or.inl ⟨_, rfl⟩
      | some object =>
          obtain ⟨cTarget, pointer, read⟩ := Option.bind_eq_some_iff.mp bound
          exact Or.inr ⟨cTarget, pointer, read⟩
  refine ⟨memory, initialized, address, allocation, objectAt, placed, valid, avoids, frontier,
    AllocationStateRelation.ofInitialObjects avoids frontier (fun location _ => ?_)
      (fun location _ => ?_), fun entry member => ?_, onto⟩
  · by_cases exists_ : ∃ entry ∈ names, address entry.1 = location
    · simp only [objectAt, dite_eq_left exists_]
      exact objectValid _
    · simp only [objectAt, dite_eq_right exists_]
      exact CertiLean.Runtime.HeapObject.groundString_valid _
  · intro objectFields usizeFields scalarBytes payload
    by_cases exists_ : ∃ entry ∈ names, address entry.1 = location
    · obtain ⟨chosenMember, chosenAddress⟩ := Classical.choose_spec exists_
      have objectAt_location : objectAt location = objectOf (Classical.choose exists_) := by
        simp only [objectAt, dite_eq_left exists_]
      rw [objectAt_location] at payload ⊢
      rcases objectCases (Classical.choose exists_) with ⟨data, string⟩ |
          ⟨cTarget, pointer, object_eq⟩
      · rw [string] at payload
        simp [CertiLean.Runtime.HeapObject.groundString,
          CertiLean.Runtime.HeapObject.initialString,
          CertiLean.Runtime.HeapObject.withReferences] at payload
      · rcases kinds _ chosenMember with stringChecked | ⟨-, nested⟩
        · -- A static that passes the string check has a string value, so a string object.
          obtain ⟨string, -, value, -⟩ :=
            of_groundStringCheck stringChecked _ (List.mem_singleton.mpr rfl)
          have stringObject : objectOf (Classical.choose exists_) =
              CertiLean.Runtime.HeapObject.groundString string := by
            simp only [objectOf, value]
          rw [stringObject] at payload
          simp [CertiLean.Runtime.HeapObject.groundString,
            CertiLean.Runtime.HeapObject.initialString,
            CertiLean.Runtime.HeapObject.withReferences] at payload
        · obtain ⟨symbolTarget, symbolPointer, symbol⟩ := target _ chosenMember
          rw [pointer, Option.some.injEq] at symbolPointer
          subst symbolPointer
          rw [chosenAddress] at symbol
          obtain ⟨checkTarget, header, words, checkPointer, persistent, bounds, -, -, -, fields,
            -, lengthEq, pairs⟩ := of_constructorStaticCheck nested
          rw [pointer, Option.some.injEq] at checkPointer
          subst checkPointer
          obtain ⟨readHeader, readWords, readPersistent, -, object_is⟩ :=
            ToClight.constructorObject?_eq_some.mp object_eq
          rw [persistent, Option.some.injEq, Prod.mk.injEq] at readPersistent
          obtain ⟨rfl, rfl⟩ := readPersistent
          obtain ⟨block, blockSymbol, -, relation⟩ :=
            input.programCertificate.persistentConstructor?_blockRelation initialized persistent
              bounds
          rw [symbol, Option.some.injEq] at blockSymbol
          subst blockSymbol
          rw [object_is] at payload ⊢
          simp only [CertiLean.Runtime.Payload.constructor.injEq] at payload
          obtain ⟨rfl, rfl, rfl⟩ := payload
          refine (relation (words.map (constructorWordValue
            input.programCertificate.surfaceUnit.items names address)) (by rw [List.length_map])).2
            allocation.embedding (fun index field word fieldAt wordAt => ?_) _
          rw [List.getElem?_map, wordAt, Option.map_some, Option.some.injEq] at fieldAt
          subst fieldAt
          have fieldBelow : index < fields.length := by
            have := (List.getElem?_eq_some_iff.mp wordAt).1
            omega
          obtain ⟨value_eq, encodes⟩ := fieldWord _ word
            (pairs index _ word (List.getElem?_eq_getElem fieldBelow) wordAt)
          rw [value_eq]
          exact encodes
    · simp only [objectAt, dite_eq_right exists_] at payload
      simp [CertiLean.Runtime.HeapObject.groundString,
        CertiLean.Runtime.HeapObject.initialString,
        CertiLean.Runtime.HeapObject.withReferences] at payload
  · obtain ⟨source, sourceMember, rfl⟩ := List.mem_map.mp member
    rcases kinds source sourceMember with stringChecked | ⟨notString, nested⟩
    · obtain ⟨string, stringMember, value, ⟨static, staticMember, staticName, literal⟩,
        constTarget, definition, constPointer, found, const_eq⟩ :=
        of_groundStringCheck stringChecked source (List.mem_singleton.mpr rfl)
      obtain ⟨placedBlock, placedSymbol, -, -, placedLoad⟩ := placed _ member
      obtain ⟨block, word, symbol, load, represents⟩ :=
        input.programCertificate.pointerGroundValue?_represents initialized (fun _ item => item)
          value
      cases symbol.symm.trans placedSymbol
      cases load.symm.trans placedLoad
      dsimp only at represents ⊢
      refine Or.inl ⟨string, stringMember, ⟨static, staticMember, staticName, literal⟩, ?_, ?_⟩
      · rw [objectAt_eq source sourceMember]
        simp only [objectOf, value]
      · cases represents with
        | string _ object valid ground bytes =>
            obtain ⟨cTarget, pointer, targetSymbol⟩ := target source sourceMember
            obtain ⟨itemMember, name_eq⟩ := ToClight.findGlobalDefinition?_eq_some found
            obtain ⟨identifier, constBlock, identifier_eq, constSymbol, -, notWritable⟩ :=
              input.programCertificate.hasPermission_writable_of_const initialized itemMember const_eq
            have sameTarget : constTarget = cTarget := Option.some.inj (constPointer.symm.trans pointer)
            have sameIdentifier : identifier = LP64ClightContext.sourceIdentifier cTarget := by
              rw [← sameTarget, ← name_eq]
              exact (Option.some.inj identifier_eq).symm
            rw [sameIdentifier, targetSymbol] at constSymbol
            rw [← Option.some.inj constSymbol] at notWritable
            refine ⟨object, ground, rfl, valid, bytes,
              fun runtime preserves initialState finalState traces memory_eq steps => ?_⟩
            refine Global.BytesReadback.of_steps preserves steps ?_ ?_ ?_
            · rw [memory_eq]
              exact bytes
            · rw [memory_eq]
              exact valid
            · rw [memory_eq]
              exact notWritable
    · obtain ⟨cTarget, header, words, pointer, persistent, bounds, static, staticMember,
        staticName, fields, static_eq, lengthEq, pairs⟩ := of_constructorStaticCheck nested
      refine Or.inr ⟨static, staticMember, staticName, header.tag, fields, static_eq, ?_⟩
      have mapEq : words.map (constructorWordValue input.programCertificate.surfaceUnit.items
          names address) = fields.map (StaticField.value address) := by
        apply List.ext_getElem?
        intro index
        rw [List.getElem?_map, List.getElem?_map]
        cases wordAt : words[index]? with
        | none =>
          have fieldNone : fields[index]? = none := by
            rw [List.getElem?_eq_none_iff] at wordAt ⊢
            omega
          rw [fieldNone]
          rfl
        | some word =>
          have fieldBelow : index < fields.length := by
            have := (List.getElem?_eq_some_iff.mp wordAt).1
            omega
          rw [List.getElem?_eq_getElem fieldBelow, Option.map_some, Option.map_some]
          exact congrArg some (fieldWord _ word
            (pairs index _ word (List.getElem?_eq_getElem fieldBelow) wordAt)).1
      dsimp only
      rw [objectAt_eq source sourceMember,
        constructorObject source sourceMember notString pointer
          (ToClight.constructorObject?_eq_some.mpr ⟨header, words, persistent, bounds, rfl⟩),
        mapEq]
      unfold constructorStaticObject
      rw [bounds.2, ← lengthEq]

/-- **The run from the initial memory at string and constructor statics.**
For the table `pointers` of the names `names` with their LP64 Clight identifiers, whose pointer
globals pass `groundReadCheck` and whose statics pass `groundValueCheck` with the strings
`strings`, a body whose claim `ArrayGroundCallRefines` holds at every source address of the
statics runs from the initial memory of the program and the initial source state of the world
`groundValueInitialWorld` (`ArrayGroundValueInitialRuns`). -/
theorem groundValueInitialRuns_of_refines {pointers : List (Name × Clight.Ident)}
    {names : List (Name × String)}
    (table : pointers = names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2))
    (read : input.groundReadCheck names = true) {strings : List (Name × String)}
    (values : input.groundValueCheck names strings = true)
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : ∀ address, ArrayGroundCallRefines input.program ⟨pointers, address⟩ function
      declaration code) :
    ArrayGroundValueInitialRuns input.program input.recording.internalized.declarations.toList
      pointers strings function declaration code := by
  obtain ⟨memory, initialized, address, allocation, objects, world⟩ :=
    groundValueInitialWorld table read values
  exact ArrayGroundCallRefines.arrayGroundValueInitialRuns initialized world (refines address)

end Closing.Input

end CertiLean.EndToEnd

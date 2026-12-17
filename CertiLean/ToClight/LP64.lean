/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Header.OnceCell
import CertiLean.ToClight.Ground

/-!
# Concrete LP64 Clight lowering context

This module packages the deterministic source and temporary identifier maps
used by complete generated-C checks on the pinned LP64 target. The named types
are the once cell and the `lean.h` object structures of `ToClight.Objects`,
whose sizes are those of their CompCert layouts. The explicit
global-initializer callback covers the generated module-initialization flags,
the ground strings (`ToClight.groundInitializer?`) and the other ground static
objects and pointers to them (`ToClight.objectInitializer?`); unsupported named
types and other explicit initializer forms are rejected by checked lowering.
-/

namespace CertiLean.EmitC.LP64ClightContext

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- Append the low `count` bits of `value` to the binary digits of `identifier`, least significant bit first. -/
def appendIdentifierBits :
    Nat → Nat → Clight.Positive → Clight.Positive
  | 0, _, identifier =>
      identifier
  | count + 1, value, identifier =>
      appendIdentifierBits count (value / 2) <|
        if value % 2 == 0 then
          .bit0 identifier
        else
          .bit1 identifier

/-- `appendIdentifierBits` of `first + second` bits is `first` bits of `value`, then `second` bits of the rest. -/
theorem appendIdentifierBits_add (first second : Nat) :
    ∀ (value : Nat) (identifier : Clight.Positive),
      appendIdentifierBits (first + second) value identifier =
        appendIdentifierBits second (value / 2 ^ first) (appendIdentifierBits first value identifier) := by
  induction first with
  | zero => intro value identifier; simp [appendIdentifierBits]
  | succ first inductionHypothesis =>
      intro value identifier
      rw [Nat.add_right_comm, appendIdentifierBits, inductionHypothesis, appendIdentifierBits,
        Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- Append the lowest bit of `value` to `identifier`. -/
def appendBit (value : Nat) (identifier : Clight.Positive) : Clight.Positive :=
  if value % 2 == 0 then .bit0 identifier else .bit1 identifier

/-- The 21 bits of a code below `128` appended without recursion: its 7 bits, then 14 zero bits. A kernel evaluation
of it takes fewer steps than one of `appendIdentifierBits 21`. -/
def appendAscii (value : Nat) (identifier : Clight.Positive) : Clight.Positive :=
  .bit0 <| .bit0 <| .bit0 <| .bit0 <| .bit0 <| .bit0 <| .bit0 <| .bit0 <| .bit0 <| .bit0 <| .bit0 <| .bit0 <| .bit0 <|
    .bit0 <| appendBit (value / 64) <| appendBit (value / 32) <| appendBit (value / 16) <| appendBit (value / 8) <|
      appendBit (value / 4) <| appendBit (value / 2) <| appendBit value identifier

/-- Below `128`, `appendAscii` appends the same 21 bits as `appendIdentifierBits`. -/
theorem appendAscii_eq (value : Nat) (identifier : Clight.Positive) (small : value < 128) :
    appendAscii value identifier = appendIdentifierBits 21 value identifier := by
  rw [show (21 : Nat) = 7 + 14 from rfl, appendIdentifierBits_add, Nat.div_eq_of_lt small]
  simp only [appendIdentifierBits, appendAscii, appendBit, Nat.div_div_eq_div_mul]
  rfl

/-- Append the 21-bit code `code` to `identifier`: by `appendAscii` below `128`, else by `appendIdentifierBits`. -/
def appendCode (identifier : Clight.Positive) (code : Nat) : Clight.Positive :=
  if code < 128 then appendAscii code identifier else appendIdentifierBits 21 code identifier

/-- `appendCode` appends the 21 bits of `code`. -/
theorem appendCode_eq (identifier : Clight.Positive) (code : Nat) :
    appendCode identifier code = appendIdentifierBits 21 code identifier := by
  unfold appendCode
  split
  · exact appendAscii_eq code identifier ‹_›
  · rfl

/-- Append the 21-bit code point of `character` to `identifier` (`appendIdentifierCharacter_eq`). -/
def appendIdentifierCharacter
    (identifier : Clight.Positive)
    (character : Char) : Clight.Positive :=
  appendCode identifier character.toNat

/-- `appendIdentifierCharacter` appends the 21 bits of the code point. -/
theorem appendIdentifierCharacter_eq (identifier : Clight.Positive) (character : Char) :
    appendIdentifierCharacter identifier character = appendIdentifierBits 21 character.toNat identifier :=
  appendCode_eq identifier character.toNat

/-- The LP64 Clight identifier of a source name: `bit0` of the 21-bit codes of its characters appended to `1` in
order (`appendCode`). The codes are decoded from the UTF-8 bytes of the name by the structural `Utf8.codes`
(`sourceIdentifier_eq_foldl` states the same with `String.toList`, whose decoder is well-founded). -/
def sourceIdentifier (name : String) : Clight.Positive :=
  .bit0 <| (Utf8.codes (Utf8.bytes name)).foldl appendCode .one

/-- `sourceIdentifier` appends the characters of the name with `appendIdentifierCharacter`. -/
theorem sourceIdentifier_eq_foldl (name : String) :
    sourceIdentifier name = .bit0 (name.toList.foldl appendIdentifierCharacter .one) := by
  rw [sourceIdentifier, Utf8.codes_bytes, List.foldl_map]
  rfl

/-- The LP64 Clight identifier of fresh temporary number `index`: `bit1` of `positiveAdvance .one index`. -/
def freshIdentifier (index : Nat) : Clight.Positive :=
  .bit1 <|
    FrontendHelpers.positiveAdvance .one index

/-- Source-name identifiers and compiler-generated identifiers are disjoint. -/
theorem sourceIdentifier_ne_freshIdentifier
    (name : String)
    (index : Nat) :
    sourceIdentifier name ≠ freshIdentifier index := by
  simp [sourceIdentifier, freshIdentifier]

section LawfulBEqFirst

/- `simp` closes `x == x` with `BEq.rfl`, whose `ReflBEq` instance for a decidable equality Lean finds through
`EquivBEq.toReflBEq` and `Std.LawfulBEqOrd.equivBEq` first, and so names `Std.TransCmp`, `Std.LawfulOrderOrd` and
four more Std order classes. The local instances below find it through `LawfulBEq.toReflBEq` and the decidable
equality's `instLawfulBEq` instead. -/
attribute [local instance high] LawfulBEq.toReflBEq instLawfulBEq instEquivBEqOfLawfulBEq

/-- For values below `2 ^ count`, equal results of `appendIdentifierBits count` have equal values and equal starting
identifiers. -/
theorem appendIdentifierBits_injective
    (count : Nat)
    {leftValue rightValue : Nat}
    {leftIdentifier rightIdentifier : Clight.Positive}
    (leftBound : leftValue < 2 ^ count)
    (rightBound : rightValue < 2 ^ count)
    (equality :
      appendIdentifierBits count leftValue leftIdentifier =
        appendIdentifierBits count rightValue rightIdentifier) :
    leftValue = rightValue ∧
      leftIdentifier = rightIdentifier := by
  induction count generalizing leftValue rightValue
      leftIdentifier rightIdentifier with
  | zero =>
      simp only [Nat.pow_zero] at leftBound rightBound
      have leftValue_eq : leftValue = 0 := by omega
      have rightValue_eq : rightValue = 0 := by omega
      subst leftValue
      subst rightValue
      exact ⟨rfl, equality⟩
  | succ count inductionHypothesis =>
      have leftQuotientBound :
          leftValue / 2 < 2 ^ count := by
        rw [Nat.pow_succ] at leftBound
        omega
      have rightQuotientBound :
          rightValue / 2 < 2 ^ count := by
        rw [Nat.pow_succ] at rightBound
        omega
      simp only [appendIdentifierBits] at equality
      have recursiveEquality :=
        inductionHypothesis leftQuotientBound rightQuotientBound equality
      rcases recursiveEquality with
        ⟨quotientsEqual, wrappedIdentifiersEqual⟩
      by_cases leftEven : leftValue % 2 = 0
      · by_cases rightEven : rightValue % 2 = 0
        · simp [leftEven, rightEven] at wrappedIdentifiersEqual
          exact
            ⟨by omega, wrappedIdentifiersEqual⟩
        · simp [leftEven, rightEven] at wrappedIdentifiersEqual
      · by_cases rightEven : rightValue % 2 = 0
        · simp [leftEven, rightEven] at wrappedIdentifiersEqual
        · simp [leftEven, rightEven] at wrappedIdentifiersEqual
          exact
            ⟨by omega, wrappedIdentifiersEqual⟩

end LawfulBEqFirst

/-- Every character's code point is below `2 ^ 21`. -/
theorem characterValue_lt (character : Char) :
    character.toNat < 2 ^ 21 := by
  have valid := character.valid
  simp only [UInt32.isValidChar, Nat.isValidChar, Char.toNat_val] at valid
  omega

/-- Equal results of `appendIdentifierCharacter` have equal characters and equal starting identifiers. -/
theorem appendIdentifierCharacter_injective
    {leftCharacter rightCharacter : Char}
    {leftIdentifier rightIdentifier : Clight.Positive}
    (equality :
      appendIdentifierCharacter leftIdentifier leftCharacter =
        appendIdentifierCharacter rightIdentifier rightCharacter) :
    leftCharacter = rightCharacter ∧
      leftIdentifier = rightIdentifier := by
  rw [appendIdentifierCharacter_eq, appendIdentifierCharacter_eq] at equality
  have encoded :=
    appendIdentifierBits_injective 21
      (characterValue_lt leftCharacter)
      (characterValue_lt rightCharacter)
      equality
  exact
    ⟨Char.toNat_inj.mp encoded.1, encoded.2⟩

/-- Appending at least one bit never yields the identifier `1`. -/
theorem appendIdentifierBits_succ_ne_one
    (count value : Nat)
    (identifier : Clight.Positive) :
    appendIdentifierBits (count + 1) value identifier ≠ .one := by
  induction count generalizing value identifier with
  | zero =>
      simp only [appendIdentifierBits]
      split <;> simp
  | succ count inductionHypothesis =>
      simpa [Nat.succ_eq_add_one, appendIdentifierBits] using
        inductionHypothesis (value / 2) <|
          if value % 2 == 0 then
            .bit0 identifier
          else
            .bit1 identifier

/-- Encode a character list as an identifier: the 21-bit codes of its characters appended to `1` from the last character
to the first. -/
def encodeIdentifierCharacters : List Char → Clight.Positive
  | [] =>
      .one
  | character :: characters =>
      appendIdentifierCharacter
        (encodeIdentifierCharacters characters) character

/-- `encodeIdentifierCharacters` is the right fold of `appendIdentifierCharacter` starting from `1`. -/
theorem encodeIdentifierCharacters_eq_foldr
    (characters : List Char) :
    encodeIdentifierCharacters characters =
      characters.foldr
        (fun character identifier =>
          appendIdentifierCharacter identifier character)
        .one := by
  induction characters with
  | nil =>
      rfl
  | cons character characters inductionHypothesis =>
      simp only [encodeIdentifierCharacters, List.foldr_cons,
        inductionHypothesis]

/-- The left fold of `appendIdentifierCharacter` from `1` over `characters` is `encodeIdentifierCharacters` of the
reversed list. -/
theorem foldl_appendIdentifierCharacter_eq_encode_reverse
    (characters : List Char) :
    characters.foldl appendIdentifierCharacter .one =
      encodeIdentifierCharacters characters.reverse := by
  rw [List.foldl_eq_foldr_reverse]
  exact
    (encodeIdentifierCharacters_eq_foldr characters.reverse).symm

/-- `encodeIdentifierCharacters` is injective. -/
theorem encodeIdentifierCharacters_injective :
    Function.Injective encodeIdentifierCharacters := by
  intro left right equality
  induction left generalizing right with
  | nil =>
      cases right with
      | nil =>
          rfl
      | cons character characters =>
          simp only [encodeIdentifierCharacters, appendIdentifierCharacter_eq] at equality
          exact False.elim <|
            appendIdentifierBits_succ_ne_one 20 character.toNat
              (encodeIdentifierCharacters characters) equality.symm
  | cons leftCharacter leftCharacters inductionHypothesis =>
      cases right with
      | nil =>
          simp only [encodeIdentifierCharacters, appendIdentifierCharacter_eq] at equality
          exact False.elim <|
            appendIdentifierBits_succ_ne_one 20 leftCharacter.toNat
              (encodeIdentifierCharacters leftCharacters) equality
      | cons rightCharacter rightCharacters =>
          simp only [encodeIdentifierCharacters] at equality
          have decoded :=
            appendIdentifierCharacter_injective equality
          cases decoded.1
          have tailsEqual :=
            inductionHypothesis decoded.2
          cases tailsEqual
          rfl

/-- `sourceIdentifier` is injective. -/
theorem sourceIdentifier_injective :
    Function.Injective sourceIdentifier := by
  intro left right equality
  rw [sourceIdentifier_eq_foldl, sourceIdentifier_eq_foldl] at equality
  injection equality with payloadEquality
  have encodedReversesEqual :
      encodeIdentifierCharacters left.toList.reverse =
        encodeIdentifierCharacters right.toList.reverse := by
    rw [← foldl_appendIdentifierCharacter_eq_encode_reverse]
    rw [← foldl_appendIdentifierCharacter_eq_encode_reverse]
    exact payloadEquality
  have reversesEqual :=
    encodeIdentifierCharacters_injective encodedReversesEqual
  exact
    String.toList_injective <|
      List.reverse_inj.mp reversesEqual

/-- The once-cell identifiers of the LP64 context: the source identifiers of the once-cell type, state and lock
names. -/
def onceCellIdentifiers : OnceCellClight.Identifiers where
  composite := sourceIdentifier OnceCellClight.typeName
  state := sourceIdentifier OnceCellClight.stateName
  lock := sourceIdentifier OnceCellClight.lockName

/-- `freshIdentifier` is injective. -/
theorem freshIdentifier_injective :
    Function.Injective freshIdentifier := by
  intro left right equality
  injection equality with equality
  exact
    FrontendHelpers.positiveAdvance_injective .one equality

section ByteComparisons

attribute [local instance high] Utf8.decEq

set_option backward.match.sparseCases false in
/-- The concrete LP64 Clight lowering context: `sourceIdentifier` and `freshIdentifier` as identifier maps, the once
cell and `lean.h` object structures as named types, LP64 sizes, and the generated global initializers. The names are
compared by their UTF-8 bytes (`Utf8.decEq`) and the matches are compiled to plain `casesOn` (no sparse case
auxiliaries). -/
def context : ToClight.Context where
  target := .lp64
  targetValid := by
    simp [Surface.TargetModel.Valid, Surface.TargetModel.lp64,
      Surface.IntegerModel.Valid, Surface.IntegerModel.lp64]
  identifier := fun name =>
    some (sourceIdentifier name)
  freshIdentifier := fun index =>
    some (freshIdentifier index)
  namedType := fun name =>
    if name == OnceCellClight.typeName then
      some (OnceCellClight.type onceCellIdentifiers)
    else if name == "lean_string_object" then
      some (.struct (sourceIdentifier "lean_string_object") Clight.noAttr)
    -- Clight types carry no `const`: `const lean_object` is the structure `lean_object`.
    else if name == "lean_object" || name == "const lean_object" then
      some (.struct (sourceIdentifier "lean_object") Clight.noAttr)
    else if ToClight.Objects.typeNames.contains name then
      some (.struct (sourceIdentifier name) Clight.noAttr)
    else
      none
  leanObjectType :=
    .struct (sourceIdentifier "lean_object") Clight.noAttr
  sizeOf := fun type =>
    match type with
    | .int .i8 _ _ => some 1
    | .int .i16 _ _ => some 2
    | .int .i32 _ _ => some 4
    | .int .ibool _ _ => some 1
    | .long _ _ => some 8
    | .float .f32 _ => some 4
    | .float .f64 _ => some 8
    | .pointer _ _ => some 8
    | .struct identifier _ =>
        if identifier == onceCellIdentifiers.composite then
          some 8
        else
          ToClight.Objects.compositeSize? sourceIdentifier identifier
    | _ => none
  globalInitializer := fun definition =>
    match OnceCellClight.lowerGlobalInitializer definition with
    | some initializers =>
        some initializers
    | none =>
        match definition.type with
        | .bool => some [.int8 0]
        | _ =>
            match ToClight.groundInitializer? definition with
            | some initializers => some initializers
            | none => ToClight.objectInitializer? sourceIdentifier definition

end ByteComparisons

/-- `context.globalInitializer` as the match it is written with, compiled the default way. `context` compiles its
matches to plain `casesOn`, so a proof that restates the initializer as this match rewrites with this equation
instead of `change`. -/
theorem globalInitializer_eq (definition : Surface.GlobalDefinition) :
    context.globalInitializer definition =
      match OnceCellClight.lowerGlobalInitializer definition with
      | some onceCellInitializers => some onceCellInitializers
      | none =>
          match definition.type with
          | .bool => some [.int8 0]
          | _ =>
              match ToClight.groundInitializer? definition with
              | some groundInitializers => some groundInitializers
              | none => ToClight.objectInitializer? sourceIdentifier definition := by
  simp only [context]
  cases OnceCellClight.lowerGlobalInitializer definition with
  | some onceCellInitializers => rfl
  | none =>
      cases definition.type <;> (try rfl) <;>
        cases ToClight.groundInitializer? definition <;> rfl

/--
The concrete source-name encoder resolves every string and never aliases two
different names.
-/
theorem sourceIdentifiersInjective :
    context.SourceIdentifiersInjective := by
  intro left right identifier leftResolved rightResolved
  injection leftResolved with leftIdentifier
  injection rightResolved with rightIdentifier
  exact sourceIdentifier_injective (leftIdentifier.trans rightIdentifier.symm)

/-- The concrete identifier map resolves the pinned once-cell atoms exactly. -/
@[simp]
theorem onceCellIdentifiers_eq :
    OnceCellClight.identifiers context =
      .ok onceCellIdentifiers := by
  rfl

/--
The concrete LP64 context supplies the exact generated identifier requested at
every temporary-allocation index.
-/
def freshIdentifierSupply :
    ToClight.FreshIdentifierSupply context where
  identifier := freshIdentifier
  identifierResolution := by
    intro index
    rfl
  identifierInjective := freshIdentifier_injective

/--
With the LP64 identifiers, CompCert's layout functions accept the object composites of
`ToClight.Objects` and give them the sizes of `lean.h` on x86-64, in the order of
`ToClight.Objects.typeNames`: 8 (`lean_object`), 8 (`lean_ctor_object`), 24 (`lean_array_object`),
24 (`lean_sarray_object`), 32 (`lean_string_object`), 24 (`lean_closure_object`),
16 (`lean_ref_object`), 24 (`lean_thunk_object`), 32 (`lean_task_imp`) and 24 (`lean_task_object`).
-/
theorem objectCompositeSizes :
    ToClight.Objects.typeNames.map
        (fun name => ToClight.Objects.compositeSize? sourceIdentifier (sourceIdentifier name)) =
      [some 8, some 8, some 24, some 24, some 32, some 24, some 16, some 24, some 32, some 24] := by
  decide +kernel

/--
With the LP64 identifiers, the byte offsets that CompCert's `field_offset` gives the members of
the object composites of `ToClight.Objects`: the header at 0, the flexible arrays at the end of
their structures, and in particular the closure members `m_fun`, `m_arity`, `m_num_fixed` and
`m_objs` at 8, 16, 18 and 24.
-/
theorem objectMemberOffsets :
    [("lean_object", "m_rc"), ("lean_ctor_object", "m_header"), ("lean_ctor_object", "m_objs"),
      ("lean_array_object", "m_size"), ("lean_array_object", "m_capacity"),
      ("lean_array_object", "m_data"), ("lean_sarray_object", "m_size"),
      ("lean_sarray_object", "m_capacity"), ("lean_sarray_object", "m_data"),
      ("lean_string_object", "m_size"), ("lean_string_object", "m_capacity"),
      ("lean_string_object", "m_length"), ("lean_string_object", "m_data"),
      ("lean_closure_object", "m_fun"), ("lean_closure_object", "m_arity"),
      ("lean_closure_object", "m_num_fixed"), ("lean_closure_object", "m_objs"),
      ("lean_ref_object", "m_value"), ("lean_thunk_object", "m_value"),
      ("lean_thunk_object", "m_closure"), ("lean_task_imp", "m_closure"),
      ("lean_task_imp", "m_head_dep"), ("lean_task_imp", "m_next_dep"),
      ("lean_task_imp", "m_prio"), ("lean_task_imp", "m_canceled"),
      ("lean_task_imp", "m_keep_alive"), ("lean_task_imp", "m_deleted"),
      ("lean_task_object", "m_value"), ("lean_task_object", "m_imp")].map
        (fun (name, member) => ToClight.Objects.memberOffset? sourceIdentifier name member) =
      [some 0, some 0, some 8, some 8, some 16, some 24, some 8, some 16, some 24, some 8, some 16,
        some 24, some 32, some 8, some 16, some 18, some 24, some 8, some 8, some 16, some 0,
        some 8, some 16, some 24, some 28, some 29, some 30, some 8, some 16] := by
  decide +kernel

end CertiLean.EmitC.LP64ClightContext

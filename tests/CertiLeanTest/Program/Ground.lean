/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Evaluation
import CertiLean.Program.Ground.Represents
import CertiLean.Simulation.Concrete.Body.GroundConstructor
import CertiLean.Simulation.Concrete.Body.GroundPersistent
import CertiLean.Tactic.Certify.Record
import CertiLean.Tactic.Kernel

/-!
# Ground constants in the initial memory of recorded programs

Four simple ground declarations of Lean 4.35, recorded together: a structure constant
`origin`, a list of enumeration values `colors`, a string `greeting` and a nested constructor
`nested`. `check_bridge` checks that the transparent emitter prints the C of Lean's `EmitC` for
them. `kernel_eval` evaluates the pipeline on the recording, with the LP64 inline-closure header.

For each constant `x`, the kernel checks that `pointerGroundValue?` reads, from the pointer
`l_x` of the certified translation unit, the value of the Lean term `x` in Lean's object layout
(`ToGround`, the hypothesis `read` of `Certificate.pointerGroundValue?_represents`), and
`initialMemory_represents` instantiates the theorem: the certified program has an initial
memory, and in it the block of `l_x` holds a word that represents the value of `x`
(`GroundRepresents`).

`initialMemory_constructor_headerRelation` instantiates
`Certificate.persistentConstructor?_headerRelation` on the constructor statics
`l_origin___closed__0_value` and `l_nested___closed__2_value` (the kernel checks
`ToClight.persistentConstructor?` on them): in the initial memory their blocks are persistent
constructor objects, with the header relations of `⟨.uncounted, 0, 2⟩` (two object fields) and
`⟨.uncounted, 1, 1⟩` (one object field), and no scalar byte.

`initialMemory_origin_blockRelation` instantiates `Certificate.flatConstructor?_blockRelation` on
the static of `origin` (the kernel checks `ToClight.flatConstructor?` on it,
`origin_flatConstructor`): in the initial memory its block represents, in every block embedding,
the uncounted constructor object with tag 0 and the tagged object fields 3 and 4
(`EmbeddedConstructorBlockRelation`). `ToClight.flatConstructor?` reads no object from the static
of the `some` cell of `nested`, whose field is an address (`nested_flatConstructor`).

Under `lake build`, Lean 4.35 prefixes the C names of the package's declarations with
`lp_certiLean_`, so `l_x` of `x` is `lp_certiLean_CertiLeanTest_Program_Ground_x` here.
-/

namespace CertiLeanTest.Program.Ground

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EndToEnd
open CertiLean.EmitC
open CertiLean.EmitC.ToClight (GroundValue pointerGroundValue?)

/-- A point with two natural-number coordinates. -/
structure Point where
  x : Nat
  y : Nat

/-- An enumeration. -/
inductive Color where
  | red
  | green
  | blue

/-- A structure constant. -/
def origin : Point := ⟨3, 4⟩

/-- A list of enumeration values. -/
def colors : List Color := [.red, .green, .blue]

/-- A string constant. -/
def greeting : String := "hello"

/-- A nested constructor: an option of a pair of a number and a string. -/
def nested : Option (Nat × String) := some (5, "five")

certilean_record origin colors greeting nested
check_bridge origin.certified.record

/--
The value of a Lean term in the object layout of Lean 4.35, for the types of these tests: a
natural number below `2 ^ 63` is boxed, an enumeration value is boxed as its constructor index
inside an object field, a string is a string object, and a value of a structure or inductive
type is a constructor with the index of its constructor and its fields.
-/
class ToGround (α : Type) where
  /-- The value of `value` in the object layout. -/
  toGround : α → GroundValue

open ToGround

instance : ToGround Nat := ⟨.boxed⟩

instance : ToGround String := ⟨.string⟩

instance : ToGround Color :=
  ⟨fun | .red => .boxed 0 | .green => .boxed 1 | .blue => .boxed 2⟩

instance : ToGround Point := ⟨fun point => .constructor 0 [toGround point.x, toGround point.y] []⟩

instance {α β : Type} [ToGround α] [ToGround β] : ToGround (α × β) :=
  ⟨fun pair => .constructor 0 [toGround pair.1, toGround pair.2] []⟩

instance {α : Type} [ToGround α] : ToGround (Option α) :=
  ⟨fun | none => .boxed 0 | some value => .constructor 1 [toGround value] []⟩

instance {α : Type} [ToGround α] : ToGround (List α) :=
  ⟨fun values => values.foldr (fun value rest => .constructor 1 [toGround value, rest] [])
    (.boxed 0)⟩

kernel_eval evaluation : Evaluation := evaluate Config.lp64InlineClosure origin.certified.record

/-- The stage facts of `evaluation`. -/
theorem valid : evaluation.Valid Config.lp64InlineClosure origin.certified.record :=
  evaluate_valid evaluation_eq

kernel_eval sections : Clight.GeneratedSections :=
  Clight.build origin.certified.record.moduleName origin.certified.record.emitEnvironment
    origin.certified.record.localDeclarations

/-- The remaining checks of `evaluation`. -/
theorem checks : evaluation.Checks Config.lp64InlineClosureFacts origin.certified.record where
  render_eq := valid.render_eq_of_build sections_eq <| by
    simp only [sections, Clight.GeneratedSections.render,
      InitializationClight.Program.render, InitializationClight.Section.render,
      InitializationClight.importedDeclarationText, InitializationClight.renderStatements,
      InitializationClight.Statement.render, Surface.Expr.render,
      Surface.IntegerSuffix.render, List.map_cons, List.map_nil]
    decide +kernel
  own := by decide +kernel
  disjoint := by decide +kernel

/-- The complete-program certificate of the recording. -/
noncomputable def certificate :=
  valid.programCertificate Config.lp64InlineClosureFacts checks

/-- The pointer global of `origin` reads as the point `⟨3, 4⟩`. -/
theorem origin_read :
    pointerGroundValue? certificate.surfaceUnit.items 8
        "lp_certiLean_CertiLeanTest_Program_Ground_origin" = some (toGround origin) := by
  kernel_rfl

/-- The pointer global of `colors` reads as the list `[.red, .green, .blue]`. -/
theorem colors_read :
    pointerGroundValue? certificate.surfaceUnit.items 8
        "lp_certiLean_CertiLeanTest_Program_Ground_colors" = some (toGround colors) := by
  kernel_rfl

/-- The pointer global of `greeting` reads as the string `"hello"`. -/
theorem greeting_read :
    pointerGroundValue? certificate.surfaceUnit.items 8
        "lp_certiLean_CertiLeanTest_Program_Ground_greeting" = some (toGround greeting) := by
  kernel_rfl

/-- The pointer global of `nested` reads as `some (5, "five")`. -/
theorem nested_read :
    pointerGroundValue? certificate.surfaceUnit.items 8
        "lp_certiLean_CertiLeanTest_Program_Ground_nested" = some (toGround nested) := by
  kernel_rfl

/--
The certified program has an initial memory, and in it the block of the pointer global of each
of the four constants holds, readable at offset 0, a word that represents the value of the Lean
term.
-/
theorem initialMemory_represents :
    ∃ memory, initialMemory certificate.program = some memory ∧
      (∃ block word,
        (ofProgram certificate.program).findSymbol
            (LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_Ground_origin") =
          some block ∧
        memory.load .int64 block 0 = some word ∧ GroundRepresents memory (ofProgram certificate.program)
          word (toGround origin)) ∧
      (∃ block word,
        (ofProgram certificate.program).findSymbol
            (LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_Ground_colors") =
          some block ∧
        memory.load .int64 block 0 = some word ∧ GroundRepresents memory (ofProgram certificate.program)
          word (toGround colors)) ∧
      (∃ block word,
        (ofProgram certificate.program).findSymbol
            (LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_Ground_greeting") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
          GroundRepresents memory (ofProgram certificate.program) word (toGround greeting)) ∧
      (∃ block word,
        (ofProgram certificate.program).findSymbol
            (LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_Ground_nested") =
          some block ∧
        memory.load .int64 block 0 = some word ∧
          GroundRepresents memory (ofProgram certificate.program) word (toGround nested)) := by
  obtain ⟨memory, initialized⟩ :=
    certificate.lp64_initialMemory_exists [] Config.lp64InlineClosureFacts.header_eq
  exact ⟨memory, initialized,
    certificate.pointerGroundValue?_represents initialized (fun _ member => member)
      origin_read,
    certificate.pointerGroundValue?_represents initialized (fun _ member => member)
      colors_read,
    certificate.pointerGroundValue?_represents initialized (fun _ member => member)
      greeting_read,
    certificate.pointerGroundValue?_represents initialized (fun _ member => member)
      nested_read⟩

/--
The constructor static of `origin` passes the persistent-constructor check: `m_rc = 0`,
`m_cs_sz = 24`, two object fields, tag 0, and the boxed numbers 3 and 4 as its words.
-/
theorem origin_persistentConstructor :
    ToClight.persistentConstructor? certificate.surfaceUnit.items
        "lp_certiLean_CertiLeanTest_Program_Ground_origin___closed__0_value" =
      some (⟨0, 24, 2, 0⟩, [.number 7, .number 9]) := by
  kernel_rfl

/--
The outer constructor static of `nested` (the `some` cell) passes the persistent-constructor
check: `m_rc = 0`, `m_cs_sz = 16`, one object field, tag 1, and the address of the static of the
pair as its word.
-/
theorem nested_persistentConstructor :
    ToClight.persistentConstructor? certificate.surfaceUnit.items
        "lp_certiLean_CertiLeanTest_Program_Ground_nested___closed__2_value" =
      some (⟨0, 16, 1, 1⟩,
        [.address "lp_certiLean_CertiLeanTest_Program_Ground_nested___closed__1_value"]) := by
  kernel_rfl

/--
In the initial memory of the certified program, the blocks of the constructor statics of `origin`
and of the `some` cell of `nested` are persistent constructor objects: they satisfy the header
relations of `⟨.uncounted, 0, 2⟩` with two object fields and of `⟨.uncounted, 1, 1⟩` with one
object field, with no `size_t` field and no scalar byte.
-/
theorem initialMemory_constructor_headerRelation :
    ∃ memory, initialMemory certificate.program = some memory ∧
      (∃ block,
        (ofProgram certificate.program).findSymbol
            (LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_Ground_origin___closed__0_value") =
          some block ∧
        memory.validBlock block ∧
        Runtime.ConstructorHeaderRelation { references := .uncounted, tag := 0, other := 2 }
          2 0 0 memory block) ∧
      (∃ block,
        (ofProgram certificate.program).findSymbol
            (LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_Ground_nested___closed__2_value") =
          some block ∧
        memory.validBlock block ∧
        Runtime.ConstructorHeaderRelation { references := .uncounted, tag := 1, other := 1 }
          1 0 0 memory block) := by
  obtain ⟨memory, initialized⟩ :=
    certificate.lp64_initialMemory_exists [] Config.lp64InlineClosureFacts.header_eq
  exact ⟨memory, initialized,
    certificate.persistentConstructor?_headerRelation initialized origin_persistentConstructor,
    certificate.persistentConstructor?_headerRelation initialized nested_persistentConstructor⟩

/--
The constructor static of `origin` is a flat constructor static: its source object is the
uncounted constructor object with tag 0 and the tagged object fields 3 and 4.
-/
theorem origin_flatConstructor :
    ToClight.flatConstructor? certificate.surfaceUnit.items
        "lp_certiLean_CertiLeanTest_Program_Ground_origin___closed__0_value" =
      some (ToClight.flatObject ⟨0, 24, 2, 0⟩ [3, 4]) := by
  kernel_rfl

/--
The outer constructor static of `nested` is no flat constructor static: its field is the address
of the static of the pair, not a boxed scalar.
-/
theorem nested_flatConstructor :
    ToClight.flatConstructor? certificate.surfaceUnit.items
        "lp_certiLean_CertiLeanTest_Program_Ground_nested___closed__2_value" = none := by
  kernel_rfl

/--
In the initial memory of the certified program, the block of the constructor static of `origin`
represents, in every block embedding, the uncounted constructor object with tag 0 and the tagged
object fields 3 and 4, with no `size_t` field and no scalar byte.
-/
theorem initialMemory_origin_blockRelation :
    ∃ memory, initialMemory certificate.program = some memory ∧
      ∃ block,
        (ofProgram certificate.program).findSymbol
            (LP64ClightContext.sourceIdentifier
              "lp_certiLean_CertiLeanTest_Program_Ground_origin___closed__0_value") =
          some block ∧
        ∀ (ids : ProjectionHeaderClight.Identifiers) {sourceNext : Runtime.SourceAddress}
          {targetNext : Block} (embedding : Runtime.BlockEmbedding sourceNext targetNext),
          Runtime.EmbeddedConstructorBlockRelation ids embedding
            { references := .uncounted, tag := 0, other := 2 } [.tagged 3, .tagged 4] [] []
            memory block := by
  obtain ⟨memory, initialized⟩ :=
    certificate.lp64_initialMemory_exists [] Config.lp64InlineClosureFacts.header_eq
  obtain ⟨block, symbol, -, -, -, relation⟩ :=
    certificate.flatConstructor?_blockRelation initialized origin_flatConstructor
  exact ⟨memory, initialized, block, symbol,
    fun ids _ _ embedding => relation _ _ _ rfl ids embedding⟩

end CertiLeanTest.Program.Ground

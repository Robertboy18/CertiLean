/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Header.ExternalCallTotal
import LeanCodegen.Runtime.Header.Inline.CallSiteString

/-!
# NON-VACUITY of the call of `lean_mk_string_unchecked` as an owned-call step

* `literalFunction_callsReturnOwned`: the body
  `t = lean_mk_string_unchecked(s, 2, 2); return t;` returns the pointer
  `.pointer literal.nextBlock 0` at `StringModelRuntimeLayer.extend base` (`CallsReturnOwned`, at
  every base interface, frame and owned set) from the state whose memory `literal` holds the
  generated literal `"hi"` at the pointer in `s`: `CallsReturnOwned.stringLiteral` with the
  arguments `[s, 2, 2]`, and the state after the call holds a fresh string `"hi"`
  (`stringRep.Fresh`) at the pointer in `t`.
* `literalFunction_callsReturnOwned_some`: from every memory, the literal memory of
  `exists_literalStringArgumentMemory` is such a memory, so the premises of
  `CallsReturnOwned.stringLiteral` hold of a state.
-/

namespace LeanCodegenTest.Header.StringLiteralCall

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.ClightSemantics
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.Runtime.Header.Inline
open LeanCodegen.Source.Claim

/-- The temporaries of `literal`: the literal pointer `s` and the string `t`. -/
abbrev sourceTemp : Clight.Ident := .one
@[inherit_doc sourceTemp] abbrev stringTemp : Clight.Ident := .bit0 .one
/-- The global definitions: `lean_mk_string_unchecked` and `literal`. -/
abbrev mkStringId : Clight.Ident := .bit1 .one
@[inherit_doc mkStringId] abbrev literalId : Clight.Ident := .bit0 (.bit0 .one)

/-- The `char *` type of the literal pointer. -/
abbrev charPointerType : Clight.CType :=
  RuntimeHeaderClight.charPointerType LP64ClightContext.context
/-- The `size_t` type of the two size arguments. -/
abbrev sizeType : Clight.CType := InitializationHeaderClight.sizeType LP64ClightContext.context
/-- The parameter types of `lean_mk_string_unchecked`: `char *`, `size_t`, `size_t`. -/
abbrev stringParameters : List Clight.CType := [charPointerType, sizeType, sizeType]

/-- `lean_object *literal() { t = lean_mk_string_unchecked(s, 2, 2); return t; }`, with the
literal pointer `s` a temporary. -/
def literalFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := [(sourceTemp, charPointerType), (stringTemp, ExternalCallTotal.objectType)]
  body := .sequence
    (.call (some stringTemp)
      (.variable mkStringId (.function stringParameters ExternalCallTotal.objectType
        Clight.defaultCallingConvention))
      [.tempVariable sourceTemp charPointerType, .constLong 2 sizeType, .constLong 2 sizeType])
    (.return (some (.tempVariable stringTemp ExternalCallTotal.objectType)))

/-- The program of `literal` and the header declaration of `lean_mk_string_unchecked`. -/
def literalInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(mkStringId, .function (.external
        (LiteralCallExecution.stringExternal LP64ClightContext.context) stringParameters
        ExternalCallTotal.objectType Clight.defaultCallingConvention)),
      (literalId, .function (.internal literalFunction))]
  publicNames := []
  main := literalId

/-- The checked program of `literalInput`. -/
def literalProgram : CheckedProgram where
  input := literalInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- **The satisfiability instance of `CallsReturnOwned.stringLiteral`.** When `literal` holds the
generated literal `"hi"` at `.pointer block 0` and `s` holds that pointer, the body of `literal`
returns `.pointer literal.nextBlock 0` at `StringModelRuntimeLayer.extend base`, at every frame
`locals` and every owned set: the call of `lean_mk_string_unchecked` on `[s, 2, 2]` is the step
`CallsReturnOwned.stringLiteral`, whose next state holds a fresh string `"hi"` at the pointer in
`t`, and `return t` returns it. -/
theorem literalFunction_callsReturnOwned (base : Runtime.Interface)
    (locals : LocalEnvironment (clightModel literalProgram (StringModelRuntimeLayer.extend base)))
    (owned : Block → Prop) {literal : Memory.State} {block : Block}
    (argumentMemory : LiteralStringArgumentMemory literal (.pointer block Offset.zero) "hi")
    (var : Clight.Ident → Clight.CType →
      Option (clightModel literalProgram (StringModelRuntimeLayer.extend base)).Value)
    (temps : TempEnvironment (clightModel literalProgram (StringModelRuntimeLayer.extend base))) :
    CallsReturnOwned literalProgram (StringModelRuntimeLayer.extend base) literalFunction locals
      owned literalFunction.body []
      (fun memory var' temps' => memory = literal ∧ var' = var ∧
        temps' = temps.set sourceTemp (.pointer block Offset.zero))
      (.pointer literal.nextBlock Offset.zero) := by
  have byteCount : "hi".utf8ByteSize = 2 := by decide
  have characterCount : "hi".length = 2 := by decide
  exact .sequence (CallsReturnOwned.stringLiteral
    (S' := fun memory var' temps' => var' = var ∧
      temps' = (temps.set sourceTemp (.pointer block Offset.zero)).set stringTemp
        (.pointer literal.nextBlock Offset.zero) ∧
      stringRep.Fresh literal memory "hi" (.pointer literal.nextBlock Offset.zero))
    ⟨by decide, .head _, by decide⟩
    (fun _ _ _ hS => by
      obtain ⟨rfl, rfl, rfl⟩ := hS
      exact ⟨block, .long 2, .long 2, "hi", rfl, argumentMemory,
        ⟨by rw [byteCount]; rfl, by rw [characterCount]; rfl⟩, by decide,
        fun _ _ _ fresh => ⟨rfl, rfl, fresh⟩⟩)
    (.next (.tail fun _ _ _ hS => by obtain ⟨rfl, rfl, -⟩ := hS; rfl)))

/-- **The premises of `CallsReturnOwned.stringLiteral` hold of a state.** From every memory, the
literal memory of `exists_literalStringArgumentMemory` holds `"hi"` at
`.pointer memory.nextBlock 0`, and the body of `literal` returns the fresh string from the state
of that memory with `s` holding the pointer. -/
theorem literalFunction_callsReturnOwned_some (base : Runtime.Interface)
    (locals : LocalEnvironment (clightModel literalProgram (StringModelRuntimeLayer.extend base)))
    (owned : Block → Prop) (memory : Memory.State)
    (var : Clight.Ident → Clight.CType →
      Option (clightModel literalProgram (StringModelRuntimeLayer.extend base)).Value)
    (temps : TempEnvironment (clightModel literalProgram (StringModelRuntimeLayer.extend base))) :
    ∃ literal, LiteralStringArgumentMemory literal (.pointer memory.nextBlock Offset.zero) "hi" ∧
      CallsReturnOwned literalProgram (StringModelRuntimeLayer.extend base) literalFunction locals
        owned literalFunction.body []
        (fun memory' var' temps' => memory' = literal ∧ var' = var ∧
          temps' = temps.set sourceTemp (.pointer memory.nextBlock Offset.zero))
        (.pointer literal.nextBlock Offset.zero) :=
  let ⟨literal, argumentMemory, _⟩ := exists_literalStringArgumentMemory memory "hi"
  ⟨literal, argumentMemory,
    literalFunction_callsReturnOwned base locals owned argumentMemory var temps⟩

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms literalFunction_callsReturnOwned literalFunction_callsReturnOwned_some
  CallsReturnOwned.stringLiteral StringRuntimeLayer.Call.objectAllocationMemory

end LeanCodegenTest.Header.StringLiteralCall

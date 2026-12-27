/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Ground.Constructor

/-!
# Array statics in the initial memory of a certified program

Lean 4.37 prints a simple ground declaration `x` whose value is an array literal (the
`Array.mkEmpty` and `Array.push` chain of `SimpleGroundExpr.array`) as a static
`lean_array_object` `l_x_value`: the header `{m_rc, m_cs_sz, m_other, m_tag}`, `m_size`,
`m_capacity` and the words of `m_data`, each the address `&l_y_value` of another static or a boxed
scalar. `ToClight` lowers it to `Init_int32` of `m_rc`, `Init_int32` of the carrier of the bit
fields, `Init_int64` of `m_size` and of `m_capacity` and `Init_int64` or `Init_addrof` for each
word of `m_data` (`GroundObject.initializers`): the initializers of a constructor object whose
words are `m_size`, `m_capacity` and then the elements (`GroundObject.array_initializers`).

This module proves, for every program and every static: in the initial memory of an LP64
complete-program certificate, the block of a `lean_array_object` global that
`GroundObject.ofInitializer?` reads as an array object holds `m_rc` at offset 0, the carrier of
`m_cs_sz`, `m_other` and `m_tag` at offset 4, `m_size` at 8, `m_capacity` at 16 and element `i`
of `m_data` at offset `24 + 8 * i`, readable as a 64-bit integer for a number and as the pointer
to offset 0 of the block of the named static for an address
(`Certificate.groundArrayObject_readback`).
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

open CertiLean.CompCert.V318

/-- The initializers of an array object are those of a constructor object with the same header
whose words are `m_size`, `m_capacity` and the elements. -/
theorem GroundObject.array_initializers (identifier : String → Clight.Ident)
    (header : ObjectHeader) (size capacity : Nat) (elements : List GroundWord) :
    (GroundObject.array header size capacity elements).initializers identifier =
      (GroundObject.constructor header (.number size :: .number capacity :: elements)).initializers
        identifier :=
  rfl

end CertiLean.EmitC.ToClight

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/--
The array statics of Lean 4.37 in the initial memory of an LP64 complete-program certificate:
every `lean_array_object` global of the translation unit whose initializer
`GroundObject.ofInitializer?` reads as the header `header`, `m_size = size`,
`m_capacity = capacity` and the words `elements` of `m_data` has a valid block in the initial
memory of the certified program, named by the identifier of its name, that holds, readable,
`m_rc` as a 32-bit integer at offset 0, the carrier of `m_cs_sz`, `m_other` and `m_tag` as a
32-bit integer at offset 4, `m_size` and `m_capacity` as 64-bit integers at offsets 8 and 16, and
word `i` of `m_data` as a 64-bit word at offset `24 + 8 * i`: the integer of a number (a boxed
scalar) and the pointer to offset 0 of the block of the named static for an address.
-/
theorem Certificate.groundArrayObject_readback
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
    {definition : Surface.GlobalDefinition} {initializer : Surface.Initializer}
    {objectHeader : ToClight.ObjectHeader} {size capacity : Nat}
    {elements : List ToClight.GroundWord}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (type_eq : definition.type = .named "lean_array_object")
    (initializer_eq : definition.initializer = some initializer)
    (read :
      ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) "lean_array_object"
          initializer =
        some (.array objectHeader size capacity elements)) :
    ∃ identifier block,
      LP64ClightContext.context.identifier definition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.validBlock block ∧
        memory.load .int32 block 0 = some (.int (UInt32.ofNat objectHeader.referenceCount)) ∧
        memory.load .int32 block 4 = some (.int (UInt32.ofNat objectHeader.carrier)) ∧
        memory.load .int64 block 8 = some (.long (UInt64.ofNat size)) ∧
        memory.load .int64 block 16 = some (.long (UInt64.ofNat capacity)) ∧
        ∀ index (bound : index < elements.length),
          GroundWordReadback memory (ofProgram certificate.program)
            LP64ClightContext.sourceIdentifier block (24 + 8 * index) elements[index] := by
  obtain ⟨identifier, block, identifier_eq, symbol, valid, addresses, readback⟩ :=
    certificate.groundObject_initializersReadback initialized itemMember type_eq (by decide)
      initializer_eq read
  rw [ToClight.GroundObject.array_initializers] at addresses readback
  obtain ⟨referenceCount, carrier, words⟩ := readback.constructor addresses
  have size_eq := words 0 (by simp)
  have capacity_eq := words 1 (by simp)
  rw [show (8 : Int) + 8 * ((0 : Nat) : Int) = 8 by omega] at size_eq
  rw [show (8 : Int) + 8 * ((1 : Nat) : Int) = 16 by omega] at capacity_eq
  refine ⟨identifier, block, identifier_eq, symbol, valid, referenceCount, carrier, size_eq,
    capacity_eq, fun index bound => ?_⟩
  have word := words (index + 2) (by simp; omega)
  rw [show (8 : Int) + 8 * ((index + 2 : Nat) : Int) = 24 + 8 * (index : Int) by omega] at word
  simpa using word

end CertiLean.EmitC.Program

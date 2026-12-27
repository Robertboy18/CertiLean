/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Ground.Constructor

/-!
# Closure statics in the initial memory of a certified program

Lean 4.37 prints a simple ground declaration `x` whose value is a partial application `f a₁ … aₙ`
(`SimpleGroundExpr.pap`) as a static `lean_closure_object` `l_x_value`: the header
`{m_rc, m_cs_sz, m_other, m_tag}`, the code pointer `m_fun = (void*)f`, `m_arity`, the number of
parameters of the impure signature of `f`, `m_num_fixed = n` and the words of `m_objs`, each the
address `&l_y_value` of another static or a boxed scalar. `ToClight` lowers it to `Init_int32` of
`m_rc`, `Init_int32` of the carrier of the bit fields, `Init_addrof` of `f`, `Init_int16` of
`m_arity` and of `m_num_fixed`, 4 bytes of `Init_space` and `Init_int64` or `Init_addrof` for each
word of `m_objs` (`GroundObject.initializers`).

This module proves, for every program and every static: in the initial memory of an LP64
complete-program certificate, the block of a `lean_closure_object` global that
`GroundObject.ofInitializer?` reads as a closure object, with `m_arity` and `m_num_fixed` below
`2 ^ 16`, holds `m_rc` at offset 0, the carrier of `m_cs_sz`, `m_other` and `m_tag` at offset 4,
the pointer to offset 0 of the block of `f` at offset 8, `m_arity` and `m_num_fixed` as unsigned
16-bit integers at offsets 16 and 18, and word `i` of `m_objs` at offset `24 + 8 * i`, readable as
a 64-bit integer for a number and as the pointer to offset 0 of the block of the named static for
an address (`Certificate.groundClosureObject_readback`).
-/

@[expose] public section

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/-- A number below `2 ^ 16` is its own zero extension from 16 bits. -/
private theorem cast_i16_unsigned_ofNat {value : Nat} (fits : value < 2 ^ 16) :
    Word32.cast .i16 .unsigned (UInt32.ofNat value) = UInt32.ofNat value := by
  simp only [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]
  omega

/--
The closure statics of Lean 4.37 in the initial memory of an LP64 complete-program certificate:
every `lean_closure_object` global of the translation unit whose initializer
`GroundObject.ofInitializer?` reads as the header `header`, the code pointer of `function`,
`m_arity = arity`, `m_num_fixed = fixed`, both below `2 ^ 16`, and the words `objects` of `m_objs`
has a valid block in the initial memory of the certified program, named by the identifier of its
name, that holds, readable, `m_rc` as a 32-bit integer at offset 0, the carrier of `m_cs_sz`,
`m_other` and `m_tag` as a 32-bit integer at offset 4, the pointer to offset 0 of the block of
`function` as a 64-bit word at offset 8, `m_arity` and `m_num_fixed` as unsigned 16-bit integers
at offsets 16 and 18, and word `i` of `m_objs` as a 64-bit word at offset `24 + 8 * i`: the
integer of a number (a boxed scalar) and the pointer to offset 0 of the block of the named static
for an address.
-/
theorem Certificate.groundClosureObject_readback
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
    {objectHeader : ToClight.ObjectHeader} {function : String} {arity fixed : Nat}
    {objects : List ToClight.GroundWord}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (type_eq : definition.type = .named "lean_closure_object")
    (initializer_eq : definition.initializer = some initializer)
    (read :
      ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) "lean_closure_object"
          initializer =
        some (.closure objectHeader function arity fixed objects))
    (arityFits : arity < 2 ^ 16) (fixedFits : fixed < 2 ^ 16) :
    ∃ identifier block target,
      LP64ClightContext.context.identifier definition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.validBlock block ∧
        memory.load .int32 block 0 = some (.int (UInt32.ofNat objectHeader.referenceCount)) ∧
        memory.load .int32 block 4 = some (.int (UInt32.ofNat objectHeader.carrier)) ∧
        (ofProgram certificate.program).findSymbol
            (LP64ClightContext.sourceIdentifier function) = some target ∧
        memory.load .int64 block 8 = some (.pointer target (Offset.ofInt 0)) ∧
        memory.load .int16Unsigned block 16 = some (.int (UInt32.ofNat arity)) ∧
        memory.load .int16Unsigned block 18 = some (.int (UInt32.ofNat fixed)) ∧
        ∀ index (bound : index < objects.length),
          GroundWordReadback memory (ofProgram certificate.program)
            LP64ClightContext.sourceIdentifier block (24 + 8 * index) objects[index] := by
  obtain ⟨identifier, block, identifier_eq, symbol, valid, addresses, readback⟩ :=
    certificate.groundObject_initializersReadback initialized itemMember type_eq (by decide)
      initializer_eq read
  have initializers_eq :
      (ToClight.GroundObject.closure objectHeader function arity fixed objects).initializers
          LP64ClightContext.sourceIdentifier =
        [.int32 (UInt32.ofNat objectHeader.referenceCount),
          .int32 (UInt32.ofNat objectHeader.carrier),
          .addressOf (LP64ClightContext.sourceIdentifier function) 0,
          .int16 (UInt32.ofNat arity), .int16 (UInt32.ofNat fixed), .space 4] ++
          objects.map (·.initializer LP64ClightContext.sourceIdentifier) :=
    rfl
  rw [initializers_eq] at addresses readback
  obtain ⟨target, targetSymbol⟩ :=
    addresses (.addressOf (LP64ClightContext.sourceIdentifier function) 0) (by simp) _ 0 rfl
  refine ⟨identifier, block, target, identifier_eq, symbol, valid,
    readback [] _ _ .int32 _ rfl rfl, readback [.int32 _] _ _ .int32 _ rfl rfl, targetSymbol,
    readback [.int32 _, .int32 _] _ _ .int64 _ rfl (by simp [initDataLoad, targetSymbol]),
    readback [.int32 _, .int32 _, .addressOf _ 0] _ _ .int16Unsigned _ rfl
      (by simp [initDataLoad, cast_i16_unsigned_ofNat arityFits]),
    readback [.int32 _, .int32 _, .addressOf _ 0, .int16 _] _ _ .int16Unsigned _ rfl
      (by simp [initDataLoad, cast_i16_unsigned_ofNat fixedFits]),
    fun index bound => ?_⟩
  have word := InitializersReadback.words readback addresses index bound
  rwa [show initDataListSize
      [.int32 (UInt32.ofNat objectHeader.referenceCount),
        .int32 (UInt32.ofNat objectHeader.carrier),
        .addressOf (LP64ClightContext.sourceIdentifier function) 0,
        .int16 (UInt32.ofNat arity), .int16 (UInt32.ofNat fixed), .space 4] = 24 by
    simp [initDataListSize, initDataSize]; omega] at word

end CertiLean.EmitC.Program

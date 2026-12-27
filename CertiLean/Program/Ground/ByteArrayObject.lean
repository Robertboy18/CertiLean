/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Ground.Constructor

/-!
# Byte array statics in the initial memory of a certified program

Lean 4.37 prints a simple ground declaration `x` whose value is a byte array literal (the
`ByteArray.mk` of an `Array.mkEmpty` and `Array.push` chain of `UInt8` literals,
`SimpleGroundExpr.byteArray`) as a static `lean_sarray_object` `l_x_value`: the header
`{m_rc, m_cs_sz, m_other, m_tag}`, `m_size`, `m_capacity` and the bytes of `m_data`. `ToClight`
lowers it to `Init_int32` of `m_rc`, `Init_int32` of the carrier of the bit fields, `Init_int64`
of `m_size` and of `m_capacity`, `Init_int8` of each byte of `m_data` and the tail padding to a
multiple of 8 (`GroundObject.initializers`).

This module proves, for every program and every static: in the initial memory of an LP64
complete-program certificate, the block of a `lean_sarray_object` global that
`GroundObject.ofInitializer?` reads as a byte array holds `m_rc` at offset 0, the carrier of
`m_cs_sz`, `m_other` and `m_tag` at offset 4, `m_size` at 8, `m_capacity` at 16 and byte `i` of
`m_data` at offset `24 + i`, readable as an unsigned 8-bit integer
(`Certificate.groundByteArrayObject_readback`). The reader takes only bytes below 256
(`GroundObject.ofInitializer?_byteArray_lt`), so each `Init_int8` reads back as its byte.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

/-- The bytes of a byte array that `GroundObject.ofInitializer?` reads are below 256. -/
theorem GroundObject.ofInitializer?_byteArray_lt {sizeOf : Surface.CType → Option Nat}
    {initializer : Surface.Initializer} {header : ObjectHeader} {size capacity : Nat}
    {bytes : List Nat}
    (read : GroundObject.ofInitializer? sizeOf "lean_sarray_object" initializer =
      some (.byteArray header size capacity bytes)) :
    ∀ byte ∈ bytes, byte < 256 := by
  unfold GroundObject.ofInitializer? at read
  split at read
  case h_4 =>
    rename_i headerInitializer sizeInitializer capacityInitializer bytesInitializer _ _
    rcases countsRead : arrayCounts? sizeOf sizeInitializer capacityInitializer with
      _ | ⟨countSize, countCapacity⟩
    · simp [countsRead] at read
    rcases itemsRead : listItems? bytesInitializer with _ | items
    · simp [countsRead, itemsRead] at read
    rcases numbersRead : items.mapM (expressionNumber? sizeOf) with _ | numbers
    · simp [countsRead, itemsRead, numbersRead] at read
    simp [countsRead, itemsRead, numbersRead] at read
    obtain ⟨below, read⟩ := read
    rcases headerRead : ObjectHeader.ofInitializer? sizeOf headerInitializer with _ | readHeader
    · simp [headerRead] at read
    simp [headerRead] at read
    obtain ⟨-, -, -, rfl⟩ := read
    exact below
  all_goals simp_all

/-- The initializers of the bytes of a byte array have one byte each. -/
theorem initDataListSize_byteInitializers (bytes : List Nat) :
    CompCert.V318.Concrete.Global.initDataListSize
        (bytes.map fun byte => .int8 (UInt32.ofNat byte)) = bytes.length := by
  induction bytes with
  | nil => rfl
  | cons byte bytes inductionHypothesis =>
      simp only [List.map_cons, CompCert.V318.Concrete.Global.initDataListSize,
        inductionHypothesis, List.length_cons, CompCert.V318.Concrete.Global.initDataSize]
      omega

end CertiLean.EmitC.ToClight

namespace CertiLean.EmitC.Program

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.EmitC

/--
The byte array statics of Lean 4.37 in the initial memory of an LP64 complete-program
certificate: every `lean_sarray_object` global of the translation unit whose initializer
`GroundObject.ofInitializer?` reads as the header `header`, `m_size = size`,
`m_capacity = capacity` and the bytes `bytes` of `m_data` has a valid block in the initial
memory of the certified program, named by the identifier of its name, that holds, readable,
`m_rc` as a 32-bit integer at offset 0, the carrier of `m_cs_sz`, `m_other` and `m_tag` as a
32-bit integer at offset 4, `m_size` and `m_capacity` as 64-bit integers at offsets 8 and 16, and
byte `i` of `m_data` as an unsigned 8-bit integer at offset `24 + i`.
-/
theorem Certificate.groundByteArrayObject_readback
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
    {objectHeader : ToClight.ObjectHeader} {size capacity : Nat} {bytes : List Nat}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (type_eq : definition.type = .named "lean_sarray_object")
    (initializer_eq : definition.initializer = some initializer)
    (read :
      ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) "lean_sarray_object"
          initializer =
        some (.byteArray objectHeader size capacity bytes)) :
    ∃ identifier block,
      LP64ClightContext.context.identifier definition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.validBlock block ∧
        memory.load .int32 block 0 = some (.int (UInt32.ofNat objectHeader.referenceCount)) ∧
        memory.load .int32 block 4 = some (.int (UInt32.ofNat objectHeader.carrier)) ∧
        memory.load .int64 block 8 = some (.long (UInt64.ofNat size)) ∧
        memory.load .int64 block 16 = some (.long (UInt64.ofNat capacity)) ∧
        ∀ index (bound : index < bytes.length),
          memory.load .int8Unsigned block (24 + (index : Int)) =
            some (.int (UInt32.ofNat bytes[index])) := by
  obtain ⟨identifier, block, identifier_eq, symbol, valid, -, readback⟩ :=
    certificate.groundObject_initializersReadback initialized itemMember type_eq (by decide)
      initializer_eq read
  have below := ToClight.GroundObject.ofInitializer?_byteArray_lt read
  let byteInitializer : Nat → Clight.InitData := fun byte => .int8 (UInt32.ofNat byte)
  let counts : List Clight.InitData :=
    [.int32 (UInt32.ofNat objectHeader.referenceCount),
      .int32 (UInt32.ofNat objectHeader.carrier), .int64 (UInt64.ofNat size),
      .int64 (UInt64.ofNat capacity)]
  have initializers_eq :
      (ToClight.GroundObject.byteArray objectHeader size capacity bytes).initializers
          LP64ClightContext.sourceIdentifier =
        counts ++ (bytes.map byteInitializer ++ ToClight.tailPadding bytes.length) := by
    simp [counts, byteInitializer, ToClight.GroundObject.initializers,
      ToClight.ObjectHeader.initializers, ToClight.ObjectHeader.carrier]
  rw [initializers_eq] at readback
  refine ⟨identifier, block, identifier_eq, symbol, valid, readback [] _ _ .int32 _ rfl rfl,
    readback [.int32 (UInt32.ofNat objectHeader.referenceCount)] _ _ .int32 _ rfl rfl,
    readback [.int32 (UInt32.ofNat objectHeader.referenceCount),
      .int32 (UInt32.ofNat objectHeader.carrier)] _ _ .int64 _ rfl rfl,
    readback [.int32 (UInt32.ofNat objectHeader.referenceCount),
      .int32 (UInt32.ofNat objectHeader.carrier), .int64 (UInt64.ofNat size)] _ _ .int64 _ rfl
      rfl, fun index bound => ?_⟩
  have split :
      counts ++ (bytes.map byteInitializer ++ ToClight.tailPadding bytes.length) =
        (counts ++ (bytes.take index).map byteInitializer) ++
          byteInitializer bytes[index] ::
            ((bytes.drop (index + 1)).map byteInitializer ++
              ToClight.tailPadding bytes.length) := by
    have decomposition : bytes.map byteInitializer =
        (bytes.take index).map byteInitializer ++
          byteInitializer bytes[index] :: (bytes.drop (index + 1)).map byteInitializer := by
      conv => lhs; rw [← List.take_append_drop index bytes, List.drop_eq_getElem_cons bound]
      simp only [List.map_append, List.map_cons]
    rw [decomposition]
    simp only [List.append_assoc, List.cons_append]
  have fits : Word32.cast .i8 .unsigned (UInt32.ofNat bytes[index]) =
      UInt32.ofNat bytes[index] := by
    have small := below _ (List.getElem_mem bound)
    simp only [Word32.cast, Word32.ofBits, FixedWidth.zeroExtend]
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
    omega
  have load := readback _ _ _ .int8Unsigned (.int (UInt32.ofNat bytes[index])) split
    (by simp [byteInitializer, initDataLoad, fits])
  rwa [initDataListSize_append, ToClight.initDataListSize_byteInitializers, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt bound),
    show initDataListSize counts = 24 by simp [counts, initDataListSize, initDataSize]] at load

end CertiLean.EmitC.Program

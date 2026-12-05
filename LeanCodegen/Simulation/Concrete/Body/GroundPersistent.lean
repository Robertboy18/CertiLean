/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Program.Ground.Represents
import LeanCodegen.Simulation.Concrete.Body.GroundInitialHeap

/-!
# Persistent constructor statics at the initial memory

Lean 4.35 emits a closed constructor term as `static const lean_ctor_object x_value =
{.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*n + s, .m_other = n,
.m_tag = t}, .m_objs = {...}}` (`EmitC.lean`, `mkCtorHeader`, with the scalar area `s` padded to a
multiple of 8). CompCert's `Genv.init_mem` places it in a block whose permission it drops to
`globalPermission`, readable for a `const` global. This file shows that such a block satisfies
the constructor header relation `ConstructorHeaderRelation` of an uncounted object in its
`persistent` storage mode: readable bytes and a read-only `m_rc` word.

## Main statements

* `Global.hasPermission_allocateGlobal_variable`: allocating a global variable leaves the bytes
  of its initializers with the permission `globalPermission`.
* `Global.initialMemory_hasPermission_variable`: so does the initial memory.
* `Global.initialMemory_readonly_variable`: the block of a read-only, non-volatile global of the
  initial memory is readable on its initializers and not writable at offset 0.
* `packedConstructorHeader_eq_ofNat`: the packed header word is the carrier
  `m_cs_sz + 2 ^ 16 * m_other + 2 ^ 24 * m_tag` when the fields fit.
* `ToClight.persistentConstructor?`: the check of such a static, the facts it checks
  (`ToClight.persistentConstructor?_eq_some`), and
  `Program.Certificate.persistentConstructor?_headerRelation`, its soundness.
* `Program.Certificate.groundConstructorObject_headerRelation`: the block of a `const`
  `lean_ctor_object` static with `m_rc = 0` and `m_cs_sz` the size of the object satisfies, in
  the initial memory of the certified program, the header relation of the uncounted header
  `⟨.uncounted, m_tag, m_other⟩`, with `m_other` object fields, no `size_t` fields and the
  remaining words as scalar bytes, in persistent storage.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Global

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Memory

/-- **Allocating a global variable leaves the bytes of its initializers with the permission
`globalPermission`**: `allocateGlobal` ends with `dropPermission` to it on the whole block. -/
theorem hasPermission_allocateGlobal_variable {environment : Environment}
    {memory allocated : State} {identifier : Clight.Ident}
    {globalVariable : Clight.GlobVar Clight.CType}
    (allocatedEq :
      allocateGlobal environment memory (identifier, .variable globalVariable) = some allocated)
    {offset : Int} (lower : 0 ≤ offset)
    (upper : offset < initDataListSize globalVariable.initializers) (requested : Permission) :
    allocated.hasPermission .current memory.nextBlock offset requested =
      (globalPermission globalVariable).implies requested := by
  simp only [allocateGlobal] at allocatedEq
  generalize pairEq : memory.allocate 0 (initDataListSize globalVariable.initializers) =
    pair at allocatedEq
  obtain ⟨fresh, freshBlock⟩ := pair
  have blockEq : freshBlock = memory.nextBlock := by
    simp only [State.allocate, Prod.mk.injEq] at pairEq
    exact pairEq.2.symm
  simp only at allocatedEq
  split at allocatedEq
  · contradiction
  split at allocatedEq
  · contradiction
  rw [hasPermission_dropPermission allocatedEq, blockEq]
  exact ite_eq_left_iff.mpr fun outside => absurd ⟨rfl, lower, upper⟩ outside

/-- **The initial memory leaves the bytes of each global variable with the permission
`globalPermission`**, in a program with uniquely named definitions: the later globals preserve the
block (`allocateGlobals_mem_allocateGlobal`). -/
theorem initialMemory_hasPermission_variable {program : Clight.ProgramInput} {memory : State}
    {identifier : Clight.Ident} {globalVariable : Clight.GlobVar Clight.CType}
    (namesNodup : (program.definitions.map Prod.fst).Nodup)
    (member : (identifier, .variable globalVariable) ∈ program.definitions)
    (initial : initialMemory program = some memory) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧ memory.validBlock block ∧
        ∀ offset, 0 ≤ offset → offset < initDataListSize globalVariable.initializers →
          ∀ requested, memory.hasPermission .current block offset requested =
            (globalPermission globalVariable).implies requested := by
  obtain ⟨before, after, allocation, symbol, valid, preservation⟩ :=
    allocateGlobals_mem_allocateGlobal
      (ofProgram program) (empty program.publicNames)
      Memory.empty memory program.definitions identifier
      (.variable globalVariable) rfl namesNodup member
      (by simpa only [initialMemory] using initial)
  have agreement := preservation.agrees before.nextBlock valid
  refine ⟨before.nextBlock, by simpa only [ofProgram, ofDefinitions] using symbol,
    preservation.validBlock valid, ?_⟩
  intro offset lower upper requested
  rw [← agreement.hasPermission .current offset requested]
  exact hasPermission_allocateGlobal_variable allocation lower upper requested

/-- **A read-only global of the initial memory is readable and not writable**: in a program with
uniquely named definitions, the block of a read-only, non-volatile global variable is readable on
the bytes of its initializers, and no chunk at offset 0 of it is writable when it has a byte. -/
theorem initialMemory_readonly_variable {program : Clight.ProgramInput} {memory : State}
    {identifier : Clight.Ident} {globalVariable : Clight.GlobVar Clight.CType}
    (readonly_eq : globalVariable.readonly = true)
    (volatile_eq : globalVariable.volatile = false)
    (namesNodup : (program.definitions.map Prod.fst).Nodup)
    (member : (identifier, .variable globalVariable) ∈ program.definitions)
    (initial : initialMemory program = some memory) :
    ∃ block,
      (ofProgram program).findSymbol identifier = some block ∧ memory.validBlock block ∧
        memory.rangePermission .current block 0 (initDataListSize globalVariable.initializers)
            .readable = true ∧
        (0 < initDataListSize globalVariable.initializers →
          ∀ chunk, memory.validAccess chunk block 0 .writable = false) := by
  have permission_eq : globalPermission globalVariable = .readable := by
    simp only [globalPermission, readonly_eq, volatile_eq]
    rfl
  obtain ⟨block, symbol, valid, permission⟩ :=
    initialMemory_hasPermission_variable namesNodup member initial
  refine ⟨block, symbol, valid, ?_, ?_⟩
  · have nonnegative : (0 : Int) ≤ initDataListSize globalVariable.initializers := by
      exact initDataListSize_nonnegative globalVariable.initializers
    rw [State.rangePermission_eq_true_iff memory .current block 0 _ .readable nonnegative]
    intro offset lower upper
    rw [permission offset lower upper .readable, permission_eq]
    rfl
  · intro positive chunk
    cases access : memory.validAccess chunk block 0 .writable with
    | false => rfl
    | true =>
        have size : (0 : Int) < Int.ofNat (chunkSize chunk) :=
          Int.ofNat_lt.mpr (by cases chunk <;> decide)
        simp only [State.validAccess, Bool.and_eq_true] at access
        have first := (State.rangePermission_eq_true_iff memory .current block 0
          (0 + Int.ofNat (chunkSize chunk)) .writable (by omega)).mp access.1 0 (Int.le_refl 0)
          (by omega)
        rw [permission 0 (Int.le_refl 0) positive .writable, permission_eq] at first
        cases first

end LeanCodegen.CompCert.V318.Concrete.Global

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete

/-- **The packed constructor header is the carrier of its fields**: with `m_cs_sz = blockBytes`
below `2 ^ 16` and `m_other = other` below `2 ^ 8`, the word that `lean_set_st_header` leaves at
offset 4 is `blockBytes + 2 ^ 16 * other + 2 ^ 24 * tag` (the tag byte keeps the low 8 bits of
`tag`, as `UInt32.ofNat` does). -/
theorem packedConstructorHeader_eq_ofNat (tag other blockBytes : Nat)
    (sizeFits : blockBytes < 2 ^ 16) (otherFits : other < 2 ^ 8) :
    packedConstructorHeader tag other (Int.ofNat blockBytes) =
      UInt32.ofNat (blockBytes + 2 ^ 16 * other + 2 ^ 24 * tag) := by
  have split_eq : blockBytes + 2 ^ 16 * other + 2 ^ 24 * tag =
      2 ^ 16 * (2 ^ 8 * tag + other) + blockBytes := by omega
  apply UInt32.toBitVec_inj.mp
  simp only [packedConstructorHeader, setHeaderTagOther, sizeFieldCarrier,
    Memory.insertBitfield, UInt32.toBitVec_ofBitVec, FixedWidth.zeroExtend,
    FixedWidth.bitOr, FixedWidth.shiftLeft, FixedWidth.bitAnd, FixedWidth.bitNot,
    UInt32.toBitVec_ofNat']
  rw [split_eq]
  ext index indexFits
  have word : (BitVec.ofNat 32 (2 ^ 16 * (2 ^ 8 * tag + other) + blockBytes))[index] =
      (2 ^ 16 * (2 ^ 8 * tag + other) + blockBytes).testBit index := by
    rw [← BitVec.getLsbD_eq_getElem indexFits, BitVec.getLsbD_ofNat]
    simp only [indexFits, decide_true, Bool.true_and]
  rw [word, Nat.testBit_two_pow_mul_add _ sizeFits, Nat.testBit_two_pow_mul_add _ otherFits]
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, BitVec.getElem_zero, BitVec.getElem_setWidth,
    Bool.false_and, Bool.or_false, show Int.toNat 24 = 24 from rfl,
    show Int.toNat 16 = 16 from rfl, show Int.toNat 8 = 8 from rfl, show Int.toNat 0 = 0 from rfl,
    Nat.sub_zero, Int.ofNat_eq_natCast, Int.toNat_natCast]
  by_cases low : index < 16
  · have below : index < 24 := by omega
    simp [low, below, indexFits]
  · by_cases middle : index < 24
    · have otherIndex : index - 16 < 8 := by omega
      have shifted : index - 16 < 32 := by omega
      simp [low, middle, otherIndex, shifted]
    · have otherIndex : ¬ index - 16 < 8 := by omega
      have tagIndex : index - 24 < 8 := by omega
      have shifted : index - 24 < 32 := by omega
      rw [show index - 16 - 8 = index - 24 by omega]
      simp [low, middle, otherIndex, tagIndex, shifted]

/-- The block size of a constructor with `objectFields` object fields among `words` words of
`m_objs`, the rest scalar words, is `8 + 8 * words`: a multiple of 8, so `lean_align` keeps it. -/
theorem constructorBlockBytes_words {objectFields words : Nat} (fieldsLe : objectFields ≤ words) :
    constructorBlockBytes objectFields 0 (8 * (words - objectFields)) =
      Int.ofNat (8 + 8 * words) := by
  unfold constructorBlockBytes alignObjectSize constructorAllocationBytes constructorScalarBytes
  simp only [Int.ofNat_eq_natCast]
  split <;> omega

end LeanCodegen.CompCert.V318.Concrete.Runtime

namespace LeanCodegen.EmitC.ToClight

open LeanCodegen.CompCert.V318

/-- A lowered global definition has the identifier of the definition's name and is a global
variable that is read-only exactly when the definition is `const`. -/
theorem lowerGlobalDefinition_readonly {context : Context} {definition : Surface.GlobalDefinition}
    {lowered : Clight.Ident × Clight.GlobDef}
    (lowering : lowerGlobalDefinition context definition = .ok lowered) :
    context.identifier definition.name = some lowered.1 ∧
      ∃ globalVariable, lowered.2 = .variable globalVariable ∧
        globalVariable.readonly = definition.const := by
  have bind_ok : ∀ {α β : Type} {first : Result α} {next : α → Result β} {result : β},
      first >>= next = .ok result → ∃ value, next value = .ok result := by
    intro α β first next result bound
    cases first with
    | error error => cases bound
    | ok value => exact ⟨value, bound⟩
  unfold lowerGlobalDefinition at lowering
  cases identifierLookup : context.identifier definition.name with
  | none =>
      simp only [identifierLookup] at lowering
      cases lowering
  | some identifier =>
      simp only [identifierLookup] at lowering
      obtain ⟨type, typed⟩ := bind_ok lowering
      have final : ∀ {initializers : Result (List Clight.InitData)},
          (initializers >>= fun initializers => pure (identifier, .variable
            { info := type, initializers := initializers, readonly := definition.const,
              volatile := false })) = .ok lowered →
          some identifier = some lowered.1 ∧ ∃ globalVariable,
            lowered.2 = .variable globalVariable ∧ globalVariable.readonly = definition.const := by
        intro initializers bound
        obtain ⟨_, initialized⟩ := bind_ok bound
        injection initialized with lowered_eq
        subst lowered_eq
        exact ⟨rfl, _, rfl, rfl⟩
      repeat' split at typed
      all_goals exact final typed

/-- The header that `ObjectHeader.ofInitializer?` reads fits its fields (`ObjectHeader.fits`). -/
theorem ObjectHeader.fits_of_ofInitializer? {sizeOf : Surface.CType → Option Nat}
    {initializer : Surface.Initializer} {header : ObjectHeader}
    (read : ObjectHeader.ofInitializer? sizeOf initializer = some header) :
    header.fits = true := by
  unfold ObjectHeader.ofInitializer? at read
  split at read
  · rename_i referenceCount compactSize other tag
    cases referenceCountRead : expressionNumber? sizeOf referenceCount <;>
      cases compactSizeRead : expressionNumber? sizeOf compactSize <;>
      cases otherRead : expressionNumber? sizeOf other <;>
      cases tagRead : expressionNumber? sizeOf tag <;>
      simp only [referenceCountRead, compactSizeRead, otherRead, tagRead, Option.bind_none, Option.bind_some, bind, reduceCtorEq] at read
    split at read
    · cases read
      assumption
    · cases read
  · cases read

/-- The header of a constructor static that `GroundObject.ofInitializer?` reads fits its fields. -/
theorem GroundObject.constructor_fits {sizeOf : Surface.CType → Option Nat}
    {initializer : Surface.Initializer} {header : ObjectHeader} {objects : List GroundWord}
    (read : GroundObject.ofInitializer? sizeOf "lean_ctor_object" initializer =
      some (.constructor header objects)) :
    header.fits = true := by
  unfold GroundObject.ofInitializer? at read
  split at read
  · rename_i headerInitializer objectsInitializer _ _
    cases headerRead : ObjectHeader.ofInitializer? sizeOf headerInitializer with
    | none => simp [headerRead] at read
    | some readHeader =>
        cases wordsRead : listWords? sizeOf objectsInitializer with
        | none => simp [headerRead, wordsRead] at read
        | some words =>
            simp only [headerRead, wordsRead, Option.bind_some, bind,
              Option.some.injEq, GroundObject.constructor.injEq] at read
            obtain ⟨rfl, -⟩ := read
            exact ObjectHeader.fits_of_ofInitializer? headerRead
  all_goals simp_all


/--
The header and the words of `m_objs` of the constructor static `name` among the items `items`,
when it is a persistent constructor object as Lean 4.35 emits one: a `const` `lean_ctor_object`
whose initializer `GroundObject.ofInitializer?` reads with `m_rc = 0`, `m_other` at most the
number of words and `m_cs_sz = 8 + 8 * words`.
-/
def persistentConstructor? (items : List Surface.ExternalItem) (name : String) :
    Option (ObjectHeader × List GroundWord) :=
  match findGlobalDefinition? items name with
  | none => none
  | some definition =>
      match definition.initializer with
      | none => none
      | some initializer =>
          if definition.type = .named "lean_ctor_object" ∧ definition.const = true then
            match GroundObject.ofInitializer? (surfaceSizeOf LP64ClightContext.sourceIdentifier)
                "lean_ctor_object" initializer with
            | some (.constructor header objects) =>
                if header.referenceCount = 0 ∧ header.other ≤ objects.length ∧
                    header.compactSize = 8 + 8 * objects.length then
                  some (header, objects)
                else
                  none
            | _ => none
          else
            none

/-- The facts that `persistentConstructor?` checks: the global definition of the name among the
items, a `const` `lean_ctor_object` with an initializer that `GroundObject.ofInitializer?` reads
as the header and the words, `m_rc = 0`, `m_other` at most the number of words and `m_cs_sz`
the size `8 + 8 * words` of the object. -/
theorem persistentConstructor?_eq_some {items : List Surface.ExternalItem} {name : String}
    {header : ObjectHeader} {objects : List GroundWord}
    (read : persistentConstructor? items name = some (header, objects)) :
    ∃ (definition : Surface.GlobalDefinition) (initializer : Surface.Initializer),
      .globalDefinition definition ∈ items ∧ definition.name = name ∧
        definition.type = .named "lean_ctor_object" ∧ definition.const = true ∧
        definition.initializer = some initializer ∧
        GroundObject.ofInitializer? (surfaceSizeOf LP64ClightContext.sourceIdentifier)
            "lean_ctor_object" initializer = some (.constructor header objects) ∧
        (header.referenceCount = 0 ∧ header.other ≤ objects.length) ∧
        header.compactSize = 8 + 8 * objects.length := by
  unfold persistentConstructor? at read
  cases found : findGlobalDefinition? items name with
  | none => simp [found] at read
  | some definition =>
      obtain ⟨member, name_eq⟩ := findGlobalDefinition?_eq_some found
      simp only [found] at read
      cases initializer_eq : definition.initializer with
      | none => simp [initializer_eq] at read
      | some initializer =>
          simp only [initializer_eq] at read
          by_cases shape : definition.type = .named "lean_ctor_object" ∧ definition.const = true
          · rw [ite_eq_left shape] at read
            cases object_eq : GroundObject.ofInitializer?
                (surfaceSizeOf LP64ClightContext.sourceIdentifier) "lean_ctor_object"
                initializer with
            | none => simp [object_eq] at read
            | some object =>
                cases object with
                | closure => simp [object_eq] at read
                | array => simp [object_eq] at read
                | byteArray => simp [object_eq] at read
                | constructor readHeader readObjects =>
                    simp only [object_eq] at read
                    by_cases conditions : readHeader.referenceCount = 0 ∧
                        readHeader.other ≤ readObjects.length ∧
                        readHeader.compactSize = 8 + 8 * readObjects.length
                    · rw [ite_eq_left conditions, Option.some.injEq, Prod.mk.injEq] at read
                      obtain ⟨rfl, rfl⟩ := read
                      exact ⟨definition, initializer, member, name_eq, shape.1, shape.2,
                        initializer_eq, object_eq, ⟨conditions.1, conditions.2.1⟩, conditions.2.2⟩
                    · rw [ite_eq_right conditions] at read
                      cases read
          · rw [ite_eq_right shape] at read
            cases read

end LeanCodegen.EmitC.ToClight

namespace LeanCodegen.EmitC.Program

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Global
open LeanCodegen.EmitC

/--
**A constructor static of the initial memory is a persistent constructor object.** In the
initial memory of an LP64 complete-program certificate, the block of a `const` `lean_ctor_object`
global of the translation unit, whose initializer `GroundObject.ofInitializer?` reads as a header
with `m_rc = 0`, `m_other` at most the number of words of `m_objs` and `m_cs_sz` the size
`8 + 8 * words` of the object (what Lean 4.35's `mkCtorHeader` writes), satisfies the constructor
header relation with:

* the header `⟨.uncounted, m_tag, m_other⟩` (`m_rc = 0` encodes `uncounted`);
* `m_other` object fields, no `size_t` field, and the other words of `m_objs` as
  `8 * (words - m_other)` scalar bytes, a block size of `8 + 8 * words`;
* the storage `persistent`: the object's bytes are readable and its `m_rc` word is not
  writable, since `Genv.init_mem` drops the permission of a read-only global to readable.
-/
theorem Certificate.groundConstructorObject_headerRelation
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
    {objectHeader : ToClight.ObjectHeader} {objects : List ToClight.GroundWord}
    (itemMember : .globalDefinition definition ∈ certificate.surfaceUnit.items)
    (type_eq : definition.type = .named "lean_ctor_object")
    (const_eq : definition.const = true)
    (initializer_eq : definition.initializer = some initializer)
    (read :
      ToClight.GroundObject.ofInitializer?
          (ToClight.surfaceSizeOf LP64ClightContext.sourceIdentifier) "lean_ctor_object"
          initializer =
        some (.constructor objectHeader objects))
    (conditions : objectHeader.referenceCount = 0 ∧ objectHeader.other ≤ objects.length)
    (compactSize_eq : objectHeader.compactSize = 8 + 8 * objects.length) :
    ∃ identifier block,
      LP64ClightContext.context.identifier definition.name = some identifier ∧
        (ofProgram certificate.program).findSymbol identifier = some block ∧
        memory.validBlock block ∧
        LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation
          { references := .uncounted, tag := objectHeader.tag, other := objectHeader.other }
          objectHeader.other 0 (8 * (objects.length - objectHeader.other)) memory block := by
  obtain ⟨identifier, block, identifier_eq, symbol, valid, referenceCount, carrier, -⟩ :=
    certificate.groundConstructorObject_readback initialized itemMember type_eq initializer_eq
      read
  obtain ⟨lowered, lowering, loweredMember⟩ := certificate.surfaceLoweredGlobal_mem itemMember
  obtain ⟨loweredIdentifier_eq, globalVariable, definition_eq, initializers_eq, volatile_eq⟩ :=
    lp64ClightContext_lowerGlobalDefinition_groundObject type_eq (by decide) initializer_eq read
      lowering
  obtain ⟨-, readVariable, readDefinition_eq, readonly_eq⟩ :=
    ToClight.lowerGlobalDefinition_readonly lowering
  rw [definition_eq] at readDefinition_eq
  cases readDefinition_eq
  have variableMember :
      (lowered.1, .variable globalVariable) ∈ certificate.clight.lowered.definitions := by
    rw [← definition_eq]
    exact loweredMember
  obtain ⟨readBlock, readSymbol, -, readable, readOnly⟩ :=
    initialMemory_readonly_variable (readonly_eq.trans const_eq) volatile_eq
      (Program.assemble_definitionNamesNodup _ _ _ _ _ _ certificate.assemble_eq)
      (Program.assemble_loweredDefinition_mem _ _ _ _ _ _ variableMember
        certificate.assemble_eq)
      initialized
  rw [loweredIdentifier_eq] at identifier_eq
  cases identifier_eq
  rw [symbol] at readSymbol
  cases readSymbol
  have size_eq :
      initDataListSize globalVariable.initializers = Int.ofNat (8 + 8 * objects.length) := by
    rw [initializers_eq]
    simp only [ToClight.GroundObject.initializers]
    rw [initDataListSize_append, LeanCodegen.CompCert.V318.Concrete.Global.initDataListSize_wordInitializers]
    simp only [ToClight.ObjectHeader.initializers, initDataListSize, initDataSize,
      Int.ofNat_eq_natCast]
    omega
  have blockBytes_eq :=
    LeanCodegen.CompCert.V318.Concrete.Runtime.constructorBlockBytes_words conditions.2
  have fits := ToClight.GroundObject.constructor_fits read
  simp only [ToClight.ObjectHeader.fits, Bool.and_eq_true, decide_eq_true_eq] at fits
  obtain ⟨⟨⟨-, sizeFits⟩, otherFits⟩, -⟩ := fits
  refine ⟨lowered.1, block, loweredIdentifier_eq, symbol, valid, ?_⟩
  refine
    { rcRead := ⟨0, ?_, rfl⟩
      headerWordRead := ?_
      storage := .persistent rfl ?_ ?_ }
  · rw [referenceCount, conditions.1]
    rfl
  · rw [carrier, blockBytes_eq,
      LeanCodegen.CompCert.V318.Concrete.Runtime.packedConstructorHeader_eq_ofNat
        objectHeader.tag objectHeader.other (8 + 8 * objects.length) (by omega) otherFits]
    simp only [ToClight.ObjectHeader.carrier, compactSize_eq]
  · rw [blockBytes_eq, ← size_eq]
    exact readable
  · exact readOnly (by rw [size_eq, Int.ofNat_eq_natCast]; omega) .int32


/--
**The constructor statics that `persistentConstructor?` accepts are persistent constructor
objects of the initial memory** (`Certificate.groundConstructorObject_headerRelation`): the block
of the static satisfies the header relation of `⟨.uncounted, m_tag, m_other⟩` with `m_other`
object fields, no `size_t` field and the other words as scalar bytes, in persistent storage.
-/
theorem Certificate.persistentConstructor?_headerRelation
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
    {name : String} {objectHeader : ToClight.ObjectHeader} {objects : List ToClight.GroundWord}
    (read : ToClight.persistentConstructor? certificate.surfaceUnit.items name =
      some (objectHeader, objects)) :
    ∃ block,
      (ofProgram certificate.program).findSymbol (LP64ClightContext.sourceIdentifier name) =
          some block ∧
        memory.validBlock block ∧
        LeanCodegen.CompCert.V318.Concrete.Runtime.ConstructorHeaderRelation
          { references := .uncounted, tag := objectHeader.tag, other := objectHeader.other }
          objectHeader.other 0 (8 * (objects.length - objectHeader.other)) memory block := by
  obtain ⟨definition, initializer, member, name_eq, type_eq, const_eq, initializer_eq, object_eq,
    conditions, compactSize_eq⟩ := ToClight.persistentConstructor?_eq_some read
  subst name_eq
  obtain ⟨identifier, block, identifier_eq, symbol, valid, relation⟩ :=
    certificate.groundConstructorObject_headerRelation initialized member type_eq const_eq
      initializer_eq object_eq conditions compactSize_eq
  cases identifier_eq
  exact ⟨block, symbol, valid, relation⟩

end LeanCodegen.EmitC.Program

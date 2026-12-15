/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Concrete.Model
import CertiLean.CompCert.V318.Concrete.Memory.Basic
import CertiLean.CompCert.V318.Concrete.Memory.Lemmas
import CertiLean.CompCert.V318.Concrete.Cop

/-!
# Checks of the concrete CompCert model

`decide` and `rfl` checks of `clightModel`, run when `lake build CertiLeanTest`
elaborates this module: the global environment and its initialization, the
memory model, the assembled Clight model, and the scalar semantics. Each section
below keeps the checks of one former `*Checks` module.
-/

/-!
## Global-environment declarations only these checks use

`Environment.publicSymbol` mirrors CompCert's `Genv.public_symbol`, whose consumers are
`eventval_match` and `eventval_valid` (common/Events.v:280/:354). The concrete model has no
event values, so no library declaration uses it, and it lives here beside its two checks with
its statement and body unchanged (it was declared in
`CertiLean/CompCert/V318/Concrete/Model.lean`).
-/

namespace CertiLean.CompCert.V318.Concrete.Global

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Whether an identifier is both defined and externally visible. -/
def Environment.publicSymbol
    (environment : Environment)
    (identifier : Clight.Ident) :
    Bool :=
  (environment.findSymbol identifier).isSome &&
    environment.publicNames.contains identifier

end CertiLean.CompCert.V318.Concrete.Global

/-!
## Permanent concrete-global boundary checks

These checks exercise source-order block assignment, duplicate-name behavior,
function resolution, zero-and-typed initialization, address initializers, and
the final permissions of writable, readonly, volatile, and function globals.
-/

namespace CertiLean.CompCert.V318.Concrete.GlobalChecks

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Global
open CertiLean.CompCert.V318.Concrete.Memory

def identifierFunction : Clight.Ident :=
  .one

def identifierWritable : Clight.Ident :=
  .bit0 .one

def identifierReadonly : Clight.Ident :=
  .bit1 .one

def identifierVolatile : Clight.Ident :=
  .bit0 (.bit0 .one)

def blockFunction : Block :=
  .one

def blockWritable : Block :=
  .bit0 .one

def blockReadonly : Block :=
  .bit1 .one

def blockVolatile : Block :=
  .bit0 (.bit0 .one)

def sampleSignature : Clight.Signature where
  arguments := []
  result := .void

def sampleFunction : Clight.Fundef :=
  .external
    (.runtime "certilean_sample" sampleSignature)
    []
    .void
    Clight.defaultCallingConvention

def signedInt : Clight.CType :=
  .int .i32 .signed Clight.noAttr

def pointerType : Clight.CType :=
  .pointer .void Clight.noAttr

def writableGlobal : Clight.GlobVar Clight.CType where
  info := signedInt
  initializers := [
    .int32 (UInt32.ofNat 0x78563412),
    .space 4
  ]
  readonly := false
  volatile := false

def readonlyGlobal : Clight.GlobVar Clight.CType where
  info := pointerType
  initializers := [
    .addressOf identifierFunction 16
  ]
  readonly := true
  volatile := false

def volatileGlobal : Clight.GlobVar Clight.CType where
  info := signedInt
  initializers := [
    .int8 (UInt32.ofNat 7)
  ]
  readonly := false
  volatile := true

def sampleProgram : Clight.ProgramInput where
  compositeTypes := []
  definitions := [
    (identifierFunction, .function sampleFunction),
    (identifierWritable, .variable writableGlobal),
    (identifierReadonly, .variable readonlyGlobal),
    (identifierVolatile, .variable volatileGlobal)
  ]
  publicNames := [identifierFunction]
  main := identifierFunction

def sampleEnvironment : Environment :=
  ofProgram sampleProgram

example :
    sampleEnvironment.findSymbol identifierFunction =
      some blockFunction := by
  decide

example :
    sampleEnvironment.findSymbol identifierWritable =
      some blockWritable := by
  decide

example :
    sampleEnvironment.findSymbol identifierReadonly =
      some blockReadonly := by
  decide

example :
    sampleEnvironment.findSymbol identifierVolatile =
      some blockVolatile := by
  decide

example :
    (sampleEnvironment.findFunctionPointer blockFunction).isSome = true := by
  decide

example :
    (sampleEnvironment.findFunction
      (.pointer blockFunction Offset.zero)).isSome = true := by
  decide

example :
    (sampleEnvironment.findFunction
      (.pointer blockFunction (UInt64.ofNat 1))).isNone = true := by
  decide

example :
    sampleEnvironment.publicSymbol identifierFunction = true := by
  decide

example :
    sampleEnvironment.publicSymbol identifierWritable = false := by
  decide

def initializedNextBlock : Option Nat :=
  (initialMemory sampleProgram).map
    (fun memory => memory.nextBlock.toNat)

example :
    initializedNextBlock = some 5 := by
  decide

def loadedWritable : Option Value :=
  (initialMemory sampleProgram).bind
    (fun memory =>
      memory.load .int32 blockWritable 0)

example :
    loadedWritable =
      some (.int (UInt32.ofNat 0x78563412)) := by
  decide

def loadedWritablePadding : Option Value :=
  (initialMemory sampleProgram).bind
    (fun memory =>
      memory.load .int32 blockWritable 4)

example :
    loadedWritablePadding =
      some (.int (UInt32.ofNat 0)) := by
  decide

def loadedAddress : Option Value :=
  (initialMemory sampleProgram).bind
    (fun memory =>
      memory.load .int64 blockReadonly 0)

example :
    loadedAddress =
      some
        (.pointer blockFunction
          (Offset.ofInt 16)) := by
  decide

def writablePermission : Option (Option Permission) :=
  (initialMemory sampleProgram).map
    (fun memory =>
      memory.currentPermission blockWritable 0)

example :
    writablePermission = some (some .writable) := by
  decide

def readonlyPermission : Option (Option Permission) :=
  (initialMemory sampleProgram).map
    (fun memory =>
      memory.currentPermission blockReadonly 0)

example :
    readonlyPermission = some (some .readable) := by
  decide

def volatilePermission : Option (Option Permission) :=
  (initialMemory sampleProgram).map
    (fun memory =>
      memory.currentPermission blockVolatile 0)

example :
    volatilePermission = some (some .nonempty) := by
  decide

def functionPermission : Option (Option Permission) :=
  (initialMemory sampleProgram).map
    (fun memory =>
      memory.currentPermission blockFunction 0)

example :
    functionPermission = some (some .nonempty) := by
  decide

def duplicateEnvironment : Environment :=
  ofDefinitions [] [
    (identifierFunction, .function sampleFunction),
    (identifierFunction, .variable writableGlobal)
  ]

example :
    duplicateEnvironment.findSymbol identifierFunction =
      some blockWritable := by
  decide

example :
    (duplicateEnvironment.findFunctionPointer blockFunction).isSome =
      true := by
  decide

example :
    (duplicateEnvironment.findVariableInfo blockWritable).isSome =
      true := by
  decide

end CertiLean.CompCert.V318.Concrete.GlobalChecks

/-!
## Memory declarations only these checks use

`normalizeBitfield` is CompCert's `bitfield_normalize` (cfrontend/Cop.v:1121), the value of
a bitfield assignment expression. Clight's `assign_loc_bitfield` drops that value
(cfrontend/Clight.v:246-248), so no library declaration uses it, and it lives here beside its
check with its statement and body unchanged (it was declared in
`CertiLean/CompCert/V318/Concrete/Memory/Basic.lean`).
-/

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- Result value of a bitfield assignment expression. -/
def normalizeBitfield
    (size : Clight.IntSize)
    (signedness : Clight.Signedness)
    (width : Int)
    (value : UInt32) :
    UInt32 :=
  UInt32.ofBitVec
    (if size = .ibool ∨ signedness = .unsigned then
      FixedWidth.zeroExtend width.toNat value.toBitVec
    else
      FixedWidth.signExtend width.toNat value.toBitVec)

end CertiLean.CompCert.V318.Concrete.Memory

/-!
## Permanent concrete-memory boundary checks

These checks exercise representation-changing paths in the concrete CompCert
memory model: scalar normalization, LP64 pointer fragments, one-past
validity, raw block copying, freeing, and bitfield insertion/extraction.
-/

namespace CertiLean.CompCert.V318.Concrete.MemoryChecks

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Memory

def blockOne : Block :=
  .one

def blockTwo : Block :=
  .bit0 .one

def allocated16 : State :=
  (Memory.empty.allocate 0 16).1

example :
    allocated16.validPointer blockOne 0 = true := by
  decide

example :
    allocated16.validPointer blockOne 15 = true := by
  decide

example :
    allocated16.validPointer blockOne 16 = false := by
  decide

example :
    allocated16.weakValidPointer blockOne 16 = true := by
  decide

example :
    allocated16.weakValidPointer blockOne 17 = false := by
  decide

def loadStoredInt8 : Option Value :=
  match
      allocated16.store .int8Unsigned blockOne 0
        (.int (UInt32.ofNat 0x1ff)) with
  | some stored =>
      stored.load .int8Unsigned blockOne 0
  | none =>
      none

example :
    loadStoredInt8 = some (.int (UInt32.ofNat 0xff)) := by
  decide

def pointerValue : Value :=
  .pointer blockTwo (UInt64.ofNat 24)

def loadStoredPointer : Option Value :=
  match
      allocated16.store .int64 blockOne 0 pointerValue with
  | some stored =>
      stored.load .int64 blockOne 0
  | none =>
      none

example :
    loadStoredPointer = some pointerValue := by
  decide

def allocatedPair : State :=
  let (first, _) := Memory.empty.allocate 0 8
  let (second, _) := first.allocate 0 8
  second

def copiedPointer : Option Value :=
  match
      allocatedPair.store .int64 blockOne 0 pointerValue with
  | none =>
      none
  | some sourceStored =>
      match sourceStored.loadBytes blockOne 0 8 with
      | none =>
          none
      | some cells =>
          match sourceStored.storeBytes blockTwo 0 cells with
          | none =>
              none
          | some copied =>
              copied.load .int64 blockTwo 0

example :
    copiedPointer = some pointerValue := by
  decide

/-- A 16-byte heap block from `malloc` (`extcall_malloc_sem`), with its size word at byte `-8`. -/
def malloced16 : State :=
  (Memory.empty.malloc 16).getD Memory.empty

example :
    malloced16.load .int64 blockOne (-8) = some (.long 16) := by
  decide

/-- `free` (`State.mallocFree`, `extcall_free_sem`) of a stored pointer's heap block. -/
def freedPointerLoad : Option Value :=
  match
      malloced16.store .int64 blockOne 0 pointerValue with
  | none =>
      none
  | some stored =>
      match stored.mallocFree blockOne with
      | none =>
          none
      | some freed =>
          freed.load .int64 blockOne 0

example :
    freedPointerLoad = none := by
  decide

/--
`State.mallocFree_malloc` on `malloc 16`: the free gives back the allocated memory with the
permissions of the block removed on `[-8, 16)`, from byte `-8`, below the object, to its end.
-/
example :
    malloced16.mallocFree blockOne =
      some { malloced16 with
        currentPermission := clearRange malloced16.currentPermission blockOne (-8) 16
        maximumPermission := clearRange malloced16.maximumPermission blockOne (-8) 16 } :=
  State.mallocFree_malloc (memory := Memory.empty) rfl (by decide) (by decide)

example :
    ((malloced16.mallocFree blockOne).map fun freed =>
      (freed.currentPermission blockOne (-8), freed.currentPermission blockOne 15,
        freed.maximumPermission blockOne (-1))) = some (none, none, none) := by
  decide

def insertedCarrier : UInt32 :=
  insertBitfield 4 3 (UInt32.ofNat 0xffff0000)
    (UInt32.ofNat 5)

example :
    extractBitfield .i32 .unsigned 4 3 insertedCarrier =
      UInt32.ofNat 5 := by
  decide

example :
    normalizeBitfield .i8 .signed 3 (UInt32.ofNat 7) =
      UInt32.ofNat 0xffffffff := by
  decide

end CertiLean.CompCert.V318.Concrete.MemoryChecks

/-!
## Permanent concrete-Clight model checks

These checks cover the assembled model boundary: checked-program
construction, field lookup, function classification, identifier-ordered local
enumeration, exact local allocation ranges, and return-time deallocation.
-/

namespace CertiLean.CompCert.V318.Concrete.ModelChecks

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.ClightSemantics

def identifierLow : Clight.Ident :=
  .one

def identifierMiddle : Clight.Ident :=
  .bit0 .one

def identifierHigh : Clight.Ident :=
  .bit1 .one

def blockOne : Block :=
  .one

def blockTwo : Block :=
  .bit0 .one

def signedInt : Clight.CType :=
  .int .i32 .signed Clight.noAttr

def unsignedLong : Clight.CType :=
  .long .unsigned Clight.noAttr

def emptyProgram : Clight.ProgramInput where
  compositeTypes := []
  definitions := []
  publicNames := []
  main := identifierLow

def checkedEmptyProgram : CheckedProgram where
  input := emptyProgram
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

def inertRuntime : Runtime.Interface where
  Trace := Unit
  emptyTrace := ()
  externalCall := fun _ _ _ _ _ _ => False

def sampleModel : ClightSemantics.Model :=
  clightModel checkedEmptyProgram inertRuntime

example :
    (checkProgram emptyProgram).isOk = true := by
  decide

example :
    sampleModel.classifyFunction
        (.function [signedInt] unsignedLong
          Clight.defaultCallingConvention) =
      some
        ([signedInt], unsignedLong,
          Clight.defaultCallingConvention) := by
  rfl

example :
    sampleModel.classifyFunction signedInt = none := by
  rfl

def structComposite : Composite where
  kind := .struct
  members := [
    .plain identifierLow signedInt,
    .plain identifierMiddle
      (.int .i8 .unsigned Clight.noAttr)
  ]
  attr := Clight.noAttr
  size := 8
  alignment := 4
  rank := 0

def unionComposite : Composite where
  kind := .union
  members := [
    .plain identifierLow signedInt,
    .plain identifierMiddle unsignedLong
  ]
  attr := Clight.noAttr
  size := 8
  alignment := 8
  rank := 0

def fieldComposites : CompositeEnvironment :=
  CompositeEnvironment.set
    (CompositeEnvironment.set CompositeEnvironment.empty
      identifierMiddle structComposite)
    identifierHigh unionComposite

example :
    FieldLayout.structFieldOffset fieldComposites
        identifierMiddle identifierLow =
      some (Offset.ofInt 0, .full) := by
  decide

example :
    FieldLayout.structFieldOffset fieldComposites
        identifierMiddle identifierMiddle =
      some (Offset.ofInt 4, .full) := by
  decide

example :
    FieldLayout.unionFieldOffset fieldComposites
        identifierHigh identifierMiddle =
      some (Offset.ofInt 0, .full) := by
  decide

-- As in CompCert 3.18's `eval_Efield_union` and `eval_Efield_struct`, neither lookup checks the
-- kind of the composite: a union lookup in a struct composite and a struct lookup in a union one.
example :
    FieldLayout.unionFieldOffset fieldComposites
        identifierMiddle identifierLow =
      some (Offset.ofInt 0, .full) := by
  decide

example :
    FieldLayout.structFieldOffset fieldComposites
        identifierHigh identifierMiddle =
      some (Offset.ofInt 8, .full) := by
  decide

def pairMemory : Memory.State :=
  let (first, _) := Memory.empty.allocate 0 4
  let (second, _) := first.allocate 0 8
  second

def pairLocals : LocalEnvironment sampleModel :=
  ((emptyLocalEnvironment sampleModel).set
      identifierHigh (blockTwo, unsignedLong)).set
    identifierLow (blockOne, signedInt)

def pairRanges : List (Block × Int × Int) := [
  (blockOne, 0, 4),
  (blockTwo, 0, 8)
]

example :
    sampleModel.blocksOfLocals pairLocals = pairRanges := by
  rfl

example :
    (pairMemory.freeList
      (sampleModel.blocksOfLocals pairLocals)).isSome = true := by
  decide

def freedPairMemory : Memory.State :=
  (pairMemory.freeList pairRanges).getD Memory.empty

example :
    sampleModel.freeLocals
      (sampleModel.blocksOfLocals pairLocals)
      pairMemory freedPairMemory := by
  rfl

example :
    freedPairMemory.currentPermission blockOne 0 = none := by
  decide

example :
    freedPairMemory.currentPermission blockTwo 7 = none := by
  decide

example :
    freedPairMemory.maximumPermission blockOne 3 = none := by
  decide

example :
    allocator checkedEmptyProgram inertRuntime
        Memory.empty 4
        (Memory.empty.allocate 0 4).1 blockOne := by
  rfl

end CertiLean.CompCert.V318.Concrete.ModelChecks

/-!
## Executable checks for concrete CompCert scalar semantics

These checks pin representative conversion, arithmetic, pointer-validity,
and definedness boundaries used by the generated-C proofs.
-/

namespace CertiLean.CompCert.V318.Concrete.ScalarChecks

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Scalar

private def memoryContext : Context Unit where
  composites := CompositeEnvironment.empty
  validPointer := fun _ block offset =>
    match block with
    | .one => decide (0 ≤ offset ∧ offset < 16)
    | .bit0 .one => decide (0 ≤ offset ∧ offset < 8)
    | _ => false

private def signedInt : Clight.CType :=
  .int .i32 .signed Clight.noAttr

private def signedLong : Clight.CType :=
  .long .signed Clight.noAttr

private def intPointer : Clight.CType :=
  .pointer signedInt Clight.noAttr

#guard Binary64.ofSingle 0x3f800000 == 0x3ff0000000000000
#guard Binary64.ofSingle 0x80000000 == 0x8000000000000000
#guard Binary64.ofSingle 0xff812345 == 0xfff82468a0000000
#guard Binary64.toSingle 0x3ff0000000000000 == 0x3f800000
#guard Binary64.toSingle 0x7ff0123456789abc == 0x7fc091a2

#guard FixedWord.div? .signed (0x80000000 : UInt32) 0xffffffff == none
#guard FixedWord.rem? .signed (0x8000000000000000 : UInt64) 0xffffffffffffffff ==
  none
#guard FixedWord.shiftLeft (1 : UInt32) (31 : UInt32) == some 0x80000000
#guard FixedWord.shiftLeft (1 : UInt32) (32 : UInt32) == none
#guard FixedWord.shiftRight .signed (0x8000000000000000 : UInt64) (63 : UInt64) ==
  some 0xffffffffffffffff

#guard memoryContext.weakValidPointer () .one 16
#guard !(memoryContext.weakValidPointer () .one 17)
#guard boolValue memoryContext (.pointer .one 16) intPointer () == some true

#guard
  pointerCompare memoryContext () .equal
      (.long Word64.zero) (.pointer .one 16) ==
    some false

#guard
  pointerCompare memoryContext () .notEqual
      (.pointer .one 0) (.pointer (.bit0 .one) 0) ==
    some true

#guard
  add memoryContext
      (.pointer .one 8) intPointer
      (.int 3) signedInt () ==
    some (.pointer .one 20)

#guard
  subtractPointers memoryContext signedInt
      (.pointer .one 20) (.pointer .one 8) ==
    some (.long 3)

#guard
  switchArgument (.int 0xffffffff) signedInt ==
    some 4294967295

#guard
  cast memoryContext (.int 0xffffffff) signedInt signedLong () ==
    some (.long 0xffffffffffffffff)

end CertiLean.CompCert.V318.Concrete.ScalarChecks

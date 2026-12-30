/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Ground
import CertiLean.Tactic.Certify.Certify
import CertiLeanTest.Certify.EarlierDecision

/-!
# Reads of ordinary constants

A declaration with no parameter whose value is not a closed term is an ordinary constant: Lean
4.35 gives it a `lean_object *` global that the module initializer sets, and a body reads it as
`x = l_g;`. `sevens` and `Sevens.base` are such constants (their initializers call
`lean_mk_array`), and the default instance of `Sevens` is one more. The bodies of `sevensAgain`
and `instInhabitedSevens` are a single read of `sevens` and of `Sevens.base`, the shape of the
`Inhabited` instances of the library whose `default` is such a constant.

`certilean` takes those reads on the ground route (`Tactic.Certify.Statics`): the ground
statics of a body are its reads of a declaration of the unit with no parameter at an object type
that is a simple ground value or an ordinary constant.
`sevensAgain.certified.statics` and `instInhabitedSevens.certified.statics` are the one-entry tables
of `sevens` and `Sevens.base`, and `f.certified.refines` is `GroundCallRefines` over the table:
compiler IR → C refinement under the premise that the caller world places the table (`GroundStatics.Placed`:
the global of each entry holds the pointer to offset 0 of the block of the address of its name).
For an ordinary constant at `object` the premise can hold once the module initializer has stored
the heap pointer in the global; it is not derived from a run of the initializer, so the claim stays
conditional. `constant_placed` is an instance of that premise for an ordinary global: in a program
with a zero-initialized `lean_object *` global `l_c` and an object block, after the store of the
pointer to the object into `l_c`, the one-entry table of `l_c` is placed by
`BlockAllocation.identity` with the global as the reserved set.

An ordinary constant at `tobject`, `tagged` or `erased` may hold a tagged scalar (`lean_box`)
instead of a heap pointer. Its claim is `StaticCallRefines` over the table, at every source value
of each static, a tagged scalar or a heap address, under the premise that the caller world places
the table with those values (`StaticValues.Placed`: the global of each entry holds the word that
`BlockAllocation.ValueRelation` relates to its value, the odd word `2 n + 1` of a tagged `n` or
the pointer to the block of a heap address). `smallCount` (`Nat`, IR type `tobject`) holds
`lean_box 3`, and `smallCountAgain`, its read, is certified with that claim;
`constant_placed_tagged` is an instance of the premise at the tagged value `3`, in the memory
after the store of `lean_box 3` into `l_c`.

An ordinary constant of another module is a ground static too. The unit declares its global
`extern`, with no initializer data in the lowered program, and the module that defines the
constant sets it. `emptyBytes`, a read of `ByteArray.empty` of Init, is certified with
`GroundCallRefines` over the one-entry table of the global `l_ByteArray_empty`, and `bitsAgain`, a
read of the `Nat` constant `System.Platform.numBits` (IR type `tobject`), with `StaticCallRefines`.
Their premise (`GroundStatics.Placed`, `StaticValues.Placed`) cannot hold in a memory of the unit
alone, where the block of an `extern` global has no bytes (`extern_initial`: no 64-bit word loads
from it). It holds where the module that defines the constant has run its initializer, as in the
in-place link of the two programs (`Clight.ProgramInput.linkInPlace?`), which keeps the symbols of
the unit: `extern_placed` is an instance, in the link of a unit that declares `l_c` `extern` with
the program `constantInput` above, after the store of the pointer into `l_c`. `externAndClosed`
reads `ByteArray.empty` beside the closed term of a literal, which it reads through its once cell:
its claim is `WarmCallRefines` over the table of statics and the table of once cells.

An ordinary constant at a scalar IR type has a C scalar global, not a `lean_object *`: a read of
it at the IR type of its signature is a ground static too (`BodyModule.checkScalarGroundRead`),
whose claim is `StaticCallRefinesAt` over the table, under the premise that the caller world
places the table at the signatures of the context of the declaration (`StaticValues.PlacedAt`:
the global of each entry holds, at the chunk of its value, the value related to it, of the IR type
of the signature of its name). `bigWordAgain`, a read of the `UInt64` constant `bigWord` of the
unit, and `windowsAgain`, a read of the `Bool` constant `System.Platform.isWindows` of another
module (IR type `UInt8`), are certified with that claim. `wordAndClosed` reads `bigWord` beside
the closed term of a literal through its once cell. Its caller `wordAndClosedFirst` also unboxes
the first component. Check the earlier rejection beside the counted certificate.
-/

namespace CertiLean.Tactic.ConstantReadTests

/-- An ordinary constant of the unit, computed by an extern call. -/
def sevens : Array Nat := Array.replicate 3 7

/-- A constant that reads `sevens`. -/
def sevensAgain : Array Nat := sevens

/-- A structure with two fields. -/
structure Sevens where
  data : Array Nat
  count : Nat

/-- A value of `Sevens` computed by an extern call. -/
def Sevens.base : Sevens := ⟨Array.replicate 3 7, 3⟩

instance : Inhabited Sevens := ⟨Sevens.base⟩

/-- A constant that reads `ByteArray.empty`, an ordinary constant of another module. -/
def emptyBytes : ByteArray := ByteArray.empty

/-- A constant that reads `System.Platform.numBits`, an ordinary constant of another module at the
IR type `tobject`. -/
def bitsAgain : Nat := System.Platform.numBits

/-- An ordinary constant of the unit at the IR type `tobject`, computed by an extern call: its
value, `3`, is a tagged scalar (`lean_box 3`). -/
def smallCount : Nat := (Array.replicate 3 7).size

/-- A constant that reads `smallCount`. -/
def smallCountAgain : Nat := smallCount

/-- An ordinary constant of the unit at the scalar IR type `UInt64`, computed by an extern call. -/
def bigWord : UInt64 := (Array.replicate 3 7).size.toUInt64

/-- A constant that reads `bigWord`. -/
def bigWordAgain : UInt64 := bigWord

/-- A constant that reads `System.Platform.isWindows`, an ordinary constant of another module at
the scalar IR type `UInt8`. -/
def windowsAgain : Bool := System.Platform.isWindows

/-- A pair of a sum with the ordinary constant `bigWord` of the unit at the scalar IR type `UInt64`
and a closed integer: the body reads the global of `bigWord` and the closed term of the literal
through `lean_obj_once`. -/
def wordAndClosed (n : UInt64) : UInt64 × Int :=
  (n + bigWord, 100000000000000000000)

/-- A triple of the ordinary constant `ByteArray.empty` of another module and a closed integer: the
body reads the global of `ByteArray.empty` and the closed term of the literal through
`lean_obj_once`. -/
def externAndClosed (n : Int) : ByteArray × Int × Int :=
  (ByteArray.empty, n, 100000000000000000000)

/-- The first component of `wordAndClosed`, a call of a function whose body reads the scalar
static `bigWord` and a once cell. -/
def wordAndClosedFirst (n : UInt64) : UInt64 := (wordAndClosed n).1

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean sevensAgain

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sevensAgain.certified.refines sevensAgain.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean smallCountAgain

-- The extra theorem states exactly what the read returns. It does not
-- infer a value for the global from the body of the getter.
/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms smallCountAgain.certified.refines smallCountAgain.certified.total

example : EmitC.GroundLoad.Reads smallCountAgain.certified.input
    "lp_certiLean_CertiLean_Tactic_ConstantReadTests_smallCount"
    `CertiLean.Tactic.ConstantReadTests.smallCount smallCount (fun y => y) smallCountAgain :=
  smallCountAgain.certified.total

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean instInhabitedSevens

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms instInhabitedSevens.certified.refines instInhabitedSevens.certified.total

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean emptyBytes

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean bitsAgain

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean externAndClosed

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean bigWordAgain

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean windowsAgain

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean wordAndClosed

/--
error: certilean: G (residual): callee: the body validator leaves 1 hole in the body of CertiLean.Tactic.ConstantReadTests.wordAndClosedFirst (witness hole, without node checks): let _x.19 := CertiLean.Tactic.ConstantReadTests.wordAndClosed n.18; the search has no case for this node, and the search with node checks leaves a hole at it or above it, so certify stops before the kernel evaluation
  calls: the body of CertiLean.Tactic.ConstantReadTests.wordAndClosed has a call of lean_obj_once, a function of lean.h whose body the C file takes from the once reads of `ToClight.onceDefinitions`; lean_obj_once has no header row
-/
#guard_msgs (drop warning, all) in
certilean_before_passes wordAndClosedFirst

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean wordAndClosedFirst

open Lean.Compiler.LCNF in
/-- Of the object types, only `object` is a heap type for the ground route: `tobject`, `tagged` and
`erased` values may be tagged scalars. -/
example : [ImpureType.object, ImpureType.tobject, ImpureType.tagged, ImpureType.erased].map
    Tactic.Certify.Statics.isHeapType = [true, false, false, false] := by
  decide +kernel

/-- The ground statics of `sevensAgain`: the global of `sevens`. -/
example : sevensAgain.certified.statics =
    [(`CertiLean.Tactic.ConstantReadTests.sevens,
      EmitC.LP64ClightContext.sourceIdentifier
        "lp_certiLean_CertiLean_Tactic_ConstantReadTests_sevens")] :=
  rfl

/-- The ground statics of `instInhabitedSevens`: the global of `Sevens.base`. -/
example : instInhabitedSevens.certified.statics =
    [(`CertiLean.Tactic.ConstantReadTests.Sevens.base,
      EmitC.LP64ClightContext.sourceIdentifier
        "lp_certiLean_CertiLean_Tactic_ConstantReadTests_Sevens_base")] :=
  rfl

/-- The claim of `sevensAgain`: `GroundCallRefines` over its table, for every address. -/
example (address : Lean.Name → CompCert.V318.Concrete.Runtime.SourceAddress) :
    EndToEnd.GroundCallRefines sevensAgain.certified.program
      { pointers := sevensAgain.certified.statics, address := address } sevensAgain.certified.function
      sevensAgain.certified.declaration sevensAgain.certified.code :=
  sevensAgain.certified.refines address

/-- The ground statics of `smallCountAgain`: the global of `smallCount`. -/
example : smallCountAgain.certified.statics =
    [(`CertiLean.Tactic.ConstantReadTests.smallCount,
      EmitC.LP64ClightContext.sourceIdentifier
        "lp_certiLean_CertiLean_Tactic_ConstantReadTests_smallCount")] :=
  rfl

/-- The claim of `smallCountAgain`: `StaticCallRefines` over its table, for every source value of
`smallCount`, a tagged scalar or a heap address. -/
example (value : Lean.Name → CompCert.V318.Concrete.Runtime.SourceValue) :
    EndToEnd.StaticCallRefines smallCountAgain.certified.program
      { pointers := smallCountAgain.certified.statics, value := value }
      smallCountAgain.certified.function smallCountAgain.certified.declaration
      smallCountAgain.certified.code :=
  smallCountAgain.certified.refines value

/-- The claim of `instInhabitedSevens`: `GroundCallRefines` over its table, for every address. -/
example (address : Lean.Name → CompCert.V318.Concrete.Runtime.SourceAddress) :
    EndToEnd.GroundCallRefines instInhabitedSevens.certified.program
      { pointers := instInhabitedSevens.certified.statics, address := address }
      instInhabitedSevens.certified.function instInhabitedSevens.certified.declaration
      instInhabitedSevens.certified.code :=
  instInhabitedSevens.certified.refines address

/-- The ground statics of `emptyBytes`: the global of `ByteArray.empty`, of another module. -/
example : emptyBytes.certified.statics =
    [(`ByteArray.empty, EmitC.LP64ClightContext.sourceIdentifier "l_ByteArray_empty")] :=
  rfl

/-- The claim of `emptyBytes`: `GroundCallRefines` over its table, for every address. -/
example (address : Lean.Name → CompCert.V318.Concrete.Runtime.SourceAddress) :
    EndToEnd.GroundCallRefines emptyBytes.certified.program
      { pointers := emptyBytes.certified.statics, address := address } emptyBytes.certified.function
      emptyBytes.certified.declaration emptyBytes.certified.code :=
  emptyBytes.certified.refines address

/-- The ground statics of `bitsAgain`: the global of `System.Platform.numBits`, of another
module. -/
example : bitsAgain.certified.statics =
    [(`System.Platform.numBits,
      EmitC.LP64ClightContext.sourceIdentifier "l_System_Platform_numBits")] :=
  rfl

/-- The claim of `bitsAgain`: `StaticCallRefines` over its table, for every source value. -/
example (value : Lean.Name → CompCert.V318.Concrete.Runtime.SourceValue) :
    EndToEnd.StaticCallRefines bitsAgain.certified.program
      { pointers := bitsAgain.certified.statics, value := value } bitsAgain.certified.function
      bitsAgain.certified.declaration bitsAgain.certified.code :=
  bitsAgain.certified.refines value

/-- The ground statics of `bigWordAgain`: the `uint64_t` global of `bigWord`. -/
example : bigWordAgain.certified.statics =
    [(`CertiLean.Tactic.ConstantReadTests.bigWord,
      EmitC.LP64ClightContext.sourceIdentifier
        "lp_certiLean_CertiLean_Tactic_ConstantReadTests_bigWord")] :=
  rfl

/-- The claim of `bigWordAgain`: `StaticCallRefinesAt` over its table at the context of the
declaration, for every source value of `bigWord`. -/
example (value : Lean.Name → CompCert.V318.Concrete.Runtime.SourceValue) :
    EndToEnd.StaticCallRefinesAt bigWordAgain.certified.program
      bigWordAgain.certified.input.directContext
      { pointers := bigWordAgain.certified.statics, value := value } bigWordAgain.certified.function
      bigWordAgain.certified.declaration bigWordAgain.certified.code :=
  bigWordAgain.certified.refines value

/-- The claim of `windowsAgain`: `StaticCallRefinesAt` over its table, the `uint8_t` global of
`System.Platform.isWindows` of another module, for every source value. -/
example (value : Lean.Name → CompCert.V318.Concrete.Runtime.SourceValue) :
    EndToEnd.StaticCallRefinesAt windowsAgain.certified.program
      windowsAgain.certified.input.directContext
      { pointers := [(`System.Platform.isWindows,
          EmitC.LP64ClightContext.sourceIdentifier "l_System_Platform_isWindows")],
        value := value }
      windowsAgain.certified.function windowsAgain.certified.declaration windowsAgain.certified.code :=
  windowsAgain.certified.refines value

/-- The ground statics of `externAndClosed`: the global of `ByteArray.empty`, beside its once
cell. -/
example : externAndClosed.certified.statics =
    [(`ByteArray.empty, EmitC.LP64ClightContext.sourceIdentifier "l_ByteArray_empty")] :=
  rfl

/-- The claim of `externAndClosed`: `WarmCallRefines` over its statics and its once cells, for
every source value that has the type of each cell. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ externAndClosed.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.WarmCallRefines externAndClosed.certified.program
      (CompCert.V318.Concrete.Runtime.StaticValues.storedWithCells
        { pointers := externAndClosed.certified.statics, value := value }
        { cells := externAndClosed.certified.cells.map (fun entry => (entry.1, entry.2.2)),
          value := value })
      (fun reserved allocation memory =>
        CompCert.V318.Concrete.Runtime.StaticValues.Placed
            externAndClosed.certified.input.program.input
            { pointers := externAndClosed.certified.statics, value := value }
            reserved allocation memory ∧
          CompCert.V318.Concrete.Runtime.OnceStatics.Warm
            externAndClosed.certified.input.program.input
            { cells := externAndClosed.certified.cells.map (fun entry => (entry.1, entry.2.2)),
              value := value }
            reserved allocation memory)
      externAndClosed.certified.function externAndClosed.certified.declaration
      externAndClosed.certified.code :=
  externAndClosed.certified.refines value typed

/-- The claim of `wordAndClosed`: `WarmCallRefines` over its statics, the `uint64_t` global of
`bigWord`, and its once cells, under the placement of the statics at the signatures of the context
of the declaration (`StaticValues.PlacedAt`), for every source value that has the type of each
cell. -/
example (value : Lean.Name → CertiLean.Runtime.Value)
    (typed : ∀ entry ∈ wordAndClosed.certified.cells,
      CompCert.V318.Concrete.Runtime.GeneratedValueType (value entry.1) entry.2.1) :
    EndToEnd.WarmCallRefines wordAndClosed.certified.program
      (CompCert.V318.Concrete.Runtime.StaticValues.storedWithCells
        { pointers := wordAndClosed.certified.statics, value := value }
        { cells := wordAndClosed.certified.cells.map (fun entry => (entry.1, entry.2.2)),
          value := value })
      (fun reserved allocation memory =>
        CompCert.V318.Concrete.Runtime.StaticValues.PlacedAt
            wordAndClosed.certified.input.directContext
            wordAndClosed.certified.input.program.input
            { pointers := wordAndClosed.certified.statics, value := value }
            reserved allocation memory ∧
          CompCert.V318.Concrete.Runtime.OnceStatics.Warm
            wordAndClosed.certified.input.program.input
            { cells := wordAndClosed.certified.cells.map (fun entry => (entry.1, entry.2.2)),
              value := value }
            reserved allocation memory)
      wordAndClosed.certified.function wordAndClosed.certified.declaration
      wordAndClosed.certified.code :=
  wordAndClosed.certified.refines value typed

end CertiLean.Tactic.ConstantReadTests

open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

namespace CertiLeanTest.Certify.ConstantRead

/-- The identifier of the ordinary constant `l_c`. -/
abbrev constantIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c"

/-- The identifier of the block that stands for the object the initializer stores in `l_c`. -/
abbrev objectIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c_object"

/-- The identifier of the initializer. -/
abbrev initIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "_init_l_c"

/-- The program of an ordinary constant: the zero-initialized `lean_object *` global `l_c`, public
as the global of a constant of a module is, an object block and the initializer. -/
def constantInput : Clight.ProgramInput where
  compositeTypes := []
  definitions := [
    (constantIdent, .variable
      { info := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
        initializers := [.space 8]
        readonly := false
        volatile := false }),
    (objectIdent, .variable
      { info := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
        initializers := [.space 8]
        readonly := false
        volatile := false }),
    (initIdent, .function (.internal
      { returnType := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
        callingConvention := Clight.defaultCallingConvention
        parameters := []
        variables := []
        temporaries := []
        body := .skip }))]
  publicNames := [constantIdent]
  main := initIdent

/-- The global `l_c` is the first block. -/
theorem constant_symbol :
    (Global.ofProgram constantInput).findSymbol constantIdent = some .one := by
  decide +kernel

/-- The memory after the store of the initializer: the pointer to the object block (the second
block) into `l_c`. -/
def initializedMemory : Option Memory.State :=
  (Global.initialMemory constantInput).bind fun memory =>
    memory.store .int64 .one 0 (.pointer (.bit0 .one) (Offset.ofInt 0))

/-- The store succeeds in the initial memory of `constantInput`. -/
theorem initialized_isSome : initializedMemory.isSome = true := by
  decide +kernel

/-- The initialized memory has the three blocks of the globals of `constantInput`. -/
theorem initialized_nextBlock : initializedMemory.map (·.nextBlock.toNat) = some 4 := by
  decide +kernel

/-- The global `l_c` of the initialized memory holds the pointer to the object block. -/
theorem initialized_load :
    (initializedMemory.bind fun memory => memory.load .int64 .one 0) =
      some (.pointer (.bit0 .one) (Offset.ofInt 0)) := by
  decide +kernel

/--
An instance of `GroundStatics.Placed` at an ordinary constant: in the memory obtained from the
initial memory of `constantInput` by the store of the pointer to the object block into `l_c`,
the one-entry table of `c` at `l_c`, with the address of the object block, is placed by
`BlockAllocation.identity` of that memory, with the block of `l_c` as the reserved set.
-/
theorem constant_placed :
    ∃ memory, initializedMemory = some memory ∧
      (GroundStatics.mk [(`c, constantIdent)] fun _ => (Clight.Positive.bit0 .one).toNat - 1).Placed
        constantInput
        ((GroundStatics.mk [(`c, constantIdent)]
          fun _ => (Clight.Positive.bit0 .one).toNat - 1).PointerBlock constantInput)
        (BlockAllocation.identity memory) memory := by
  obtain ⟨memory, initialized⟩ := Option.isSome_iff_exists.mp initialized_isSome
  have next : memory.nextBlock.toNat = 4 := by
    simpa [initialized] using initialized_nextBlock
  have load : memory.load .int64 .one 0 = some (.pointer (.bit0 .one) (Offset.ofInt 0)) := by
    simpa [initialized] using initialized_load
  refine ⟨memory, initialized, GroundStatics.placed_identityAllocation (fun _ => .bit0 .one) ?_⟩
  intro entry member
  simp only [List.mem_singleton] at member
  subst member
  refine ⟨.one, constant_symbol, ?_, load⟩
  unfold Memory.State.validBlock
  rw [next]
  decide

/-- The memory after the store of the initializer of a constant whose value is the tagged scalar
`3`: the word `lean_box 3` into `l_c`. -/
def taggedMemory : Option Memory.State :=
  (Global.initialMemory constantInput).bind fun memory =>
    memory.store .int64 .one 0 (.long (taggedWord 3))

/-- The store succeeds in the initial memory of `constantInput`. -/
theorem tagged_isSome : taggedMemory.isSome = true := by
  decide +kernel

/-- The global `l_c` of that memory holds the word `lean_box 3`. -/
theorem tagged_load :
    (taggedMemory.bind fun memory => memory.load .int64 .one 0) = some (.long (taggedWord 3)) := by
  decide +kernel

/--
An instance of `StaticValues.Placed` at a tagged value: in the memory obtained from the initial
memory of `constantInput` by the store of the word `lean_box 3` into `l_c`, the one-entry table of
`c` at `l_c`, with the source value `.tagged 3`, is placed by every allocation, with the block of
`l_c` as the reserved set.
-/
theorem constant_placed_tagged (allocation : BlockAllocation) :
    ∃ memory, taggedMemory = some memory ∧
      (StaticValues.mk [(`c, constantIdent)] fun _ => .tagged 3).Placed constantInput
        (· = .one) allocation memory := by
  obtain ⟨memory, stored⟩ := Option.isSome_iff_exists.mp tagged_isSome
  have load : memory.load .int64 .one 0 = some (.long (taggedWord 3)) := by
    simpa [stored] using tagged_load
  refine ⟨memory, stored, ?_⟩
  intro entry member
  simp only [List.mem_singleton] at member
  subst member
  exact ⟨.one, _, constant_symbol, rfl, trivial, load,
    ⟨.tagged 3 (by decide +kernel), trivial⟩⟩

/-- The variable of `l_c` in `constantInput`. -/
abbrev constantVariable : Clight.GlobVar Clight.CType :=
  { info := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
    initializers := [.space 8]
    readonly := false
    volatile := false }

/-- The program of a unit that reads the constant `l_c` of `constantInput`: the global `l_c`
declared `extern`, with no initializer data, as the lowering gives a global of `external`
linkage. -/
def externInput : Clight.ProgramInput where
  compositeTypes := []
  definitions := [(constantIdent, .variable { constantVariable with initializers := [] })]
  publicNames := [constantIdent]
  main := initIdent

/-- The global `l_c` is the first block of `externInput` too. -/
theorem extern_symbol :
    (Global.ofProgram externInput).findSymbol constantIdent = some .one := by
  decide +kernel

/-- In the initial memory of `externInput` alone the block of the `extern` global `l_c` has no
bytes: no 64-bit word loads from it, so the initial memory `Global.initialMemory externInput`
places no table at `l_c`. -/
theorem extern_initial :
    ∃ memory, Global.initialMemory externInput = some memory ∧
      memory.load .int64 .one 0 = none := by
  have initial : (Global.initialMemory externInput).isSome = true := by
    decide +kernel
  obtain ⟨memory, found⟩ := Option.isSome_iff_exists.mp initial
  have load : ((Global.initialMemory externInput).bind fun memory =>
      memory.load .int64 .one 0) = none := by
    decide +kernel
  exact ⟨memory, found, by simpa [found] using load⟩

/-- The in-place link of `externInput` with `constantInput`: the definitions of `constantInput`,
whose `l_c` the `extern` declaration links to, and the public names of both. -/
def linkedInput : Clight.ProgramInput :=
  { constantInput with publicNames := externInput.publicNames ++ constantInput.publicNames }

/-- The map of the definitions of `constantInput` has the variable `constantVariable` at `l_c`. -/
theorem constant_map :
    Clight.definitionMap constantInput.definitions constantIdent =
      some (.variable constantVariable) :=
  rfl

/-- The link with `constantInput` turns the `extern` declaration of `l_c` into its definition. -/
theorem extern_linkEntry :
    Clight.linkEntry constantInput.definitions
        (constantIdent, .variable { constantVariable with initializers := [] }) =
      (constantIdent, .variable constantVariable) := by
  unfold Clight.linkEntry
  simp only [constant_map, Option.bind_some, Clight.GlobDef.link?, Clight.GlobVar.link?,
    and_self, ite_true, Clight.linkInitializers?, Option.map_some, Option.getD_some]

/-- The merge of `externInput` and `constantInput` is `linkedInput`. -/
theorem extern_merge : externInput.merge constantInput = linkedInput := by
  simp only [Clight.ProgramInput.merge, linkedInput, externInput, List.map_cons, List.map_nil]
  rw [extern_linkEntry]
  rfl

/-- `externInput` and `constantInput` link (`Clight.ProgramInput.linkableCheck`), in place, to
`linkedInput`. -/
theorem extern_link : externInput.linkInPlace? constantInput = some linkedInput := by
  rw [Clight.ProgramInput.linkInPlace?_eq_some_of_linkableCheck (by decide +kernel), extern_merge]

/-- The memory after the store of the initializer of `constantInput` in the initial memory of the
link: the pointer to the object block (the second block) into `l_c`. -/
def linkedMemory : Option Memory.State :=
  (Global.initialMemory linkedInput).bind fun memory =>
    memory.store .int64 .one 0 (.pointer (.bit0 .one) (Offset.ofInt 0))

/-- The store succeeds in the initial memory of `linkedInput`. -/
theorem linked_isSome : linkedMemory.isSome = true := by
  decide +kernel

/-- That memory has the three blocks of the globals of `linkedInput`. -/
theorem linked_nextBlock : linkedMemory.map (·.nextBlock.toNat) = some 4 := by
  decide +kernel

/-- The global `l_c` of that memory holds the pointer to the object block. -/
theorem linked_load :
    (linkedMemory.bind fun memory => memory.load .int64 .one 0) =
      some (.pointer (.bit0 .one) (Offset.ofInt 0)) := by
  decide +kernel

/--
An instance of `GroundStatics.Placed` at an ordinary constant of another module: `externInput`
declares `l_c` `extern` and links in place with `constantInput` to `linkedInput`; in the memory
obtained from the initial memory of the link by the store of the pointer to the object block into
`l_c`, the one-entry table of `c` at `l_c` of `externInput`, with the address of the object block,
is placed by `BlockAllocation.identity` of that memory, with the block of `l_c` as the reserved
set.
-/
theorem extern_placed :
    externInput.linkInPlace? constantInput = some linkedInput ∧
      ∃ memory, linkedMemory = some memory ∧
        (GroundStatics.mk [(`c, constantIdent)]
            fun _ => (Clight.Positive.bit0 .one).toNat - 1).Placed externInput
          ((GroundStatics.mk [(`c, constantIdent)]
            fun _ => (Clight.Positive.bit0 .one).toNat - 1).PointerBlock externInput)
          (BlockAllocation.identity memory) memory := by
  refine ⟨extern_link, ?_⟩
  obtain ⟨memory, linked⟩ := Option.isSome_iff_exists.mp linked_isSome
  have next : memory.nextBlock.toNat = 4 := by
    simpa [linked] using linked_nextBlock
  have load : memory.load .int64 .one 0 = some (.pointer (.bit0 .one) (Offset.ofInt 0)) := by
    simpa [linked] using linked_load
  refine ⟨memory, linked, GroundStatics.placed_identityAllocation (fun _ => .bit0 .one) ?_⟩
  intro entry member
  simp only [List.mem_singleton] at member
  subst member
  refine ⟨.one, extern_symbol, ?_, load⟩
  unfold Memory.State.validBlock
  rw [next]
  decide

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms extern_symbol extern_initial extern_link extern_placed

end CertiLeanTest.Certify.ConstantRead

namespace CertiLean.Tactic.ConstantReadTests

/-- A sum with the ordinary constant `bigWord` of the unit at the scalar IR type `UInt64`. -/
@[noinline] def addBigWord (n : UInt64) : UInt64 := n + bigWord

/-- One more than `addBigWord n`: a call of a function of the unit whose body reads the scalar
static `bigWord`. The body reads no static itself; the module of the two definitions reads one.
`certilean` takes it on the warm module route (`Tactic.Certify.WarmModule`): one table of
statics and once cells for both members (`addBigWordSucc.certified.tables_statics`), and the claim
`Closing.WarmModuleCallRefinesAt` under `Closing.TablesWarm`, the caller worlds where the table is
placed at the signatures of every member and its once cells are warm. -/
def addBigWordSucc (n : UInt64) : UInt64 := addBigWord n + 1

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean addBigWord

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean addBigWordSucc

/-- The table of statics of the module of `addBigWordSucc`: the global of `bigWord`. -/
example : addBigWordSucc.certified.tables_statics.map (·.1) = [``bigWord] := rfl

/-- The claim of `addBigWordSucc` is the warm module claim under `Closing.TablesWarm`. -/
example := (addBigWordSucc.certified.refines : ∀ value _typed,
    EndToEnd.Closing.WarmModuleCallRefinesAt
      (EndToEnd.Closing.TablesWarm _ _ addBigWordSucc.certified.tables_statics
        addBigWordSucc.certified.tables_cells value) _ _ _ _ _ _ _ _)

/-- A width of two, a `Nat` that `nestTwo` converts to `Int`. -/
def twoWide : Nat := 2

/-- `f` nested by `twoWide`: the body reads the closed term `Int.ofNat twoWide` through its once
cell. Not inlined. -/
@[noinline] def nestTwo (f : Std.Format) : Std.Format := Std.Format.nest twoWide f

/-- `nestTwo` after a line break: a call of a function of the unit whose body reads a once cell,
at an object parameter and result, so the call route does not take the body. `certilean`
takes it on the warm module route, as `addBigWordSucc`: one table of statics and once cells for
both members, the once cell of the closed term that `nestTwo` reads. -/
def indentTwo (f : Std.Format) : Std.Format := nestTwo (Std.Format.line ++ f)

/-- The text of a flag at a precedence it ignores: the body of its copy without the precedence
(`flagText._redArg`) reads a closed term of the text in each arm of a `cases` on the flag, and the
body of `flagText` calls that copy. `certilean` takes it on the warm module route too; the
module reads no once cell and its statics are strings and constructor objects, so the claim is the
run from the initial memory (`Closing.WarmModuleValueInitialRuns`), at the strings `"false"` and
`"true"` of two of its statics. -/
def flagText : Bool → Nat → Std.Format
  | true, _ => "true"
  | false, _ => "false"

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean indentTwo

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certilean flagText

/-- The module of `indentTwo` reads no ground static and one once cell. -/
example : indentTwo.certified.tables_statics = [] ∧ indentTwo.certified.tables_cells.length = 1 :=
  ⟨rfl, rfl⟩

/-- The claim of `indentTwo` is the warm module claim under `Closing.TablesWarm`. -/
example := (indentTwo.certified.refines : ∀ value _typed,
    EndToEnd.Closing.WarmModuleCallRefinesAt
      (EndToEnd.Closing.TablesWarm _ _ indentTwo.certified.tables_statics
        indentTwo.certified.tables_cells value) _ _ _ _ _ _ _ _)

/-- The claim of `flagText` is the run from the initial memory of the warm module route, at the
strings of two of its statics. -/
example := (flagText.certified.refines :
    EndToEnd.Closing.WarmModuleValueInitialRuns flagText.certified.program _ _
      flagText.certified.tables_statics
      [(`CertiLean.Tactic.ConstantReadTests.flagText._redArg._closed_0, "false"),
        (`CertiLean.Tactic.ConstantReadTests.flagText._redArg._closed_2, "true")] _
      flagText.certified.function _ _)

end CertiLean.Tactic.ConstantReadTests

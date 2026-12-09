/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Body.Ground
import LeanCodegen.Tactic.Codegen.Certify

/-!
# Reads of ordinary constants of the unit

A declaration with no parameter whose value is not a closed term is an ordinary constant: Lean
4.35 gives it a `lean_object *` global that the module initializer sets, and a body reads it as
`x = l_g;`. `sevens` and `Sevens.base` are such constants (their initializers call
`lean_mk_array`), and the default instance of `Sevens` is one more. The bodies of `sevensAgain`
and `instInhabitedSevens` are a single read of `sevens` and of `Sevens.base`, the shape of the
`Inhabited` instances of the library whose `default` is such a constant.

`certify_codegen` takes those reads on the ground route (`Tactic.Codegen.Statics`): the ground
statics of a body are its reads of a declaration of the unit with no parameter at an object type
that is a simple ground value or an ordinary constant.
`sevensAgain.codegen.statics` and `instInhabitedSevens.codegen.statics` are the one-entry tables
of `sevens` and `Sevens.base`, and `f.codegen.refines` is `GroundCallRefines` over the table:
claim level 1 under the premise that the caller world places the table (`GroundStatics.Placed`:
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

Two reads stay outside, each rejected with its own reason (`Statics.outsideReason?`): a read of an
ordinary constant of another module, whose global the unit declares `extern` with no initializer
data in the lowered program (`emptyBytes`, a read of `ByteArray.empty` of Init.Prelude), and a read
of an ordinary constant at a scalar IR type, whose global is a C scalar, not a `lean_object *`
(`bigWordAgain`, a read of the `UInt64` constant `bigWord`).
-/

namespace LeanCodegen.Tactic.ConstantReadTests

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

/-- An ordinary constant of the unit at the IR type `tobject`, computed by an extern call: its
value, `3`, is a tagged scalar (`lean_box 3`). -/
def smallCount : Nat := (Array.replicate 3 7).size

/-- A constant that reads `smallCount`. -/
def smallCountAgain : Nat := smallCount

/-- An ordinary constant of the unit at the scalar IR type `UInt64`, computed by an extern call. -/
def bigWord : UInt64 := (Array.replicate 3 7).size.toUInt64

/-- A constant that reads `bigWord`. -/
def bigWordAgain : UInt64 := bigWord

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certify_codegen sevensAgain

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certify_codegen smallCountAgain

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, info) in
certify_codegen instInhabitedSevens

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of LeanCodegen.Tactic.ConstantReadTests.emptyBytes (witness hole, without node checks): let _x.1 := ByteArray.empty; a hole reads an ordinary constant of another module, whose global the unit declares `extern` without its value, which the ground route does not model, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, error) in
certify_codegen emptyBytes

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of LeanCodegen.Tactic.ConstantReadTests.bigWordAgain (witness hole, without node checks): let _x.9 := LeanCodegen.Tactic.ConstantReadTests.bigWord; a hole reads an ordinary constant at a scalar IR type, whose global is a C scalar, not a `lean_object *`, which the ground route does not model, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, error) in
certify_codegen bigWordAgain

open Lean.Compiler.LCNF in
/-- Of the object types, only `object` is a heap type for the ground route: `tobject`, `tagged` and
`erased` values may be tagged scalars. -/
example : [ImpureType.object, ImpureType.tobject, ImpureType.tagged, ImpureType.erased].map
    Tactic.Codegen.Statics.isHeapType = [true, false, false, false] := by
  decide +kernel

/-- The ground statics of `sevensAgain`: the global of `sevens`. -/
example : sevensAgain.codegen.statics =
    [(`LeanCodegen.Tactic.ConstantReadTests.sevens,
      EmitC.LP64ClightContext.sourceIdentifier
        "lp_leanCodegen_LeanCodegen_Tactic_ConstantReadTests_sevens")] :=
  rfl

/-- The ground statics of `instInhabitedSevens`: the global of `Sevens.base`. -/
example : instInhabitedSevens.codegen.statics =
    [(`LeanCodegen.Tactic.ConstantReadTests.Sevens.base,
      EmitC.LP64ClightContext.sourceIdentifier
        "lp_leanCodegen_LeanCodegen_Tactic_ConstantReadTests_Sevens_base")] :=
  rfl

/-- The claim of `sevensAgain`: `GroundCallRefines` over its table, for every address. -/
example (address : Lean.Name → CompCert.V318.Concrete.Runtime.SourceAddress) :
    EndToEnd.GroundCallRefines sevensAgain.codegen.program
      { pointers := sevensAgain.codegen.statics, address := address } sevensAgain.codegen.function
      sevensAgain.codegen.declaration sevensAgain.codegen.code :=
  sevensAgain.codegen.refines address

/-- The ground statics of `smallCountAgain`: the global of `smallCount`. -/
example : smallCountAgain.codegen.statics =
    [(`LeanCodegen.Tactic.ConstantReadTests.smallCount,
      EmitC.LP64ClightContext.sourceIdentifier
        "lp_leanCodegen_LeanCodegen_Tactic_ConstantReadTests_smallCount")] :=
  rfl

/-- The claim of `smallCountAgain`: `StaticCallRefines` over its table, for every source value of
`smallCount`, a tagged scalar or a heap address. -/
example (value : Lean.Name → CompCert.V318.Concrete.Runtime.SourceValue) :
    EndToEnd.StaticCallRefines smallCountAgain.codegen.program
      { pointers := smallCountAgain.codegen.statics, value := value }
      smallCountAgain.codegen.function smallCountAgain.codegen.declaration
      smallCountAgain.codegen.code :=
  smallCountAgain.codegen.refines value

/-- The claim of `instInhabitedSevens`: `GroundCallRefines` over its table, for every address. -/
example (address : Lean.Name → CompCert.V318.Concrete.Runtime.SourceAddress) :
    EndToEnd.GroundCallRefines instInhabitedSevens.codegen.program
      { pointers := instInhabitedSevens.codegen.statics, address := address }
      instInhabitedSevens.codegen.function instInhabitedSevens.codegen.declaration
      instInhabitedSevens.codegen.code :=
  instInhabitedSevens.codegen.refines address

end LeanCodegen.Tactic.ConstantReadTests

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

namespace LeanCodegenTest.Codegen.ConstantRead

/-- The identifier of the ordinary constant `l_c`. -/
abbrev constantIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c"

/-- The identifier of the block that stands for the object the initializer stores in `l_c`. -/
abbrev objectIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c_object"

/-- The identifier of the initializer. -/
abbrev initIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "_init_l_c"

/-- The program of an ordinary constant: the zero-initialized `lean_object *` global `l_c`, an
object block and the initializer. -/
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
  publicNames := []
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

end LeanCodegenTest.Codegen.ConstantRead

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Rows.ArrayFget
import CertiLeanTest.Header.ArrayGet
import CertiLean.Contract.Certify.ArrayCall
import CertiLeanTest.Header.ArraySize
import CertiLean.Tactic.Certify.Array.SizeReady
import CertiLean.Contract.Array.Size
import CertiLeanTest.Header.ExternalCallTotal
import CertiLean.Simulation.Header.Inline.CallSiteRelease

section

/-!
# NON-VACUITY of `lean_array_fget_borrowed`

* `testProgram`: the program of `Header.ArrayGet` with the inline header's `lean_unbox` and the
  body of `lean_array_fget_borrowed`; `unboxCall`, `getCoreTarget` and `toArrayTarget` are the
  program premises of `ArrayGet.callReturnsFrom_fgetBorrowed`.
* `pairSlot_fgetBorrowed`: on the array `#[1, 3]` of `Header.ArrayGet.pair_exists`,
  `lean_array_fget_borrowed(a, lean_box(1))` returns the slot word `3`, at every runtime.
* `pairSlot_contract`: the same call through `callReturnsFrom_fgetBorrowed_of_contract`, from the
  admission of the call by the contract `ArrayGetBorrowed`.

These are examples of the theorems, which hold for every program and every array object.
-/

namespace CertiLeanTest.Header.ArrayFget

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.StringSizeClight (toStringFunction)
open CertiLean.EmitC.ArrayGetClight
open CertiLean.Tactic.Header.ArrayGet
open CertiLeanTest.Header.ArrayGet (objectPointer ids arrayComposite pair_exists)

/-- The identifier of `lean_array_fget_borrowed`, `17`. -/
abbrev fgetId : Clight.Ident := .bit1 (.bit0 (.bit0 (.bit0 .one)))

/-- The identifiers of the inline header, whose `lean_unbox` the program defines. -/
abbrev headerIds : InlineHeaderClight.Identifiers := Program.GeneratedMainInlineHeader.identifiers

/-- The program input of `lean_to_array`, `lean_array_get_core`, `lean_unbox` and
`lean_array_fget_borrowed`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := [arrayComposite]
  definitions :=
    [(ids.toString, .function (.internal (toStringFunction objectPointer ids.toIdentifiers))),
      (ids.getCore, .function (.internal (getCoreFunction objectPointer ids))),
      (ids.unbox, .function (.internal (Clight1Header.unboxFunction headerIds))),
      (fgetId, .function (.internal (fgetBorrowedFunction objectPointer ids)))]
  publicNames := []
  main := fgetId

/-- The checked program of `testInput`, with its composite environment. -/
def testProgram : CheckedProgram where
  input := testInput
  composites :=
    (buildCompositeEnvironment testInput.compositeTypes).toOption.getD CompositeEnvironment.empty
  compositeCheck := by kernel_rfl

/-- The definition names of `testProgram` are distinct. -/
theorem namesNodup : (testProgram.input.definitions.map Prod.fst).Nodup := by
  decide

/-- The call of `lean_unbox` in `lean_array_fget_borrowed` is the inline header's. -/
theorem unboxCall {runtime : Runtime.Interface} :
    CertiLean.Tactic.Header.Unbox.UnboxCall testProgram runtime
      (fgetBorrowedFunction objectPointer ids) ids.unbox objectPointer :=
  .internal rfl ⟨namesNodup, .tail _ (.tail _ (.head _)), by decide⟩

/-- The call target of `lean_array_get_core` in `lean_array_fget_borrowed`. -/
theorem getCoreTarget :
    CallTarget testProgram (fgetBorrowedFunction objectPointer ids) ids.getCore
      (getCoreFunction objectPointer ids) :=
  ⟨namesNodup, .tail _ (.head _), by decide⟩

/-- The call target of `lean_to_array` in `lean_array_get_core`. -/
theorem toArrayTarget :
    CallTarget testProgram (getCoreFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids.toIdentifiers) :=
  ⟨namesNodup, .head _, by decide⟩

/-- `m_data` sits at byte 24 of the composite of `testProgram`. -/
theorem dataOffset :
    FieldLayout.structFieldOffset testProgram.composites ids.stringObject ids.dataMember =
      some (Offset.ofInt 24, .full) := by
  decide +kernel

/-- **`lean_array_fget_borrowed` on `#[1, 3]`.** At every runtime, on the array `#[1, 3]` of
`pair_exists` and the boxed index `lean_box(1)`, the body of `lean_array_fget_borrowed` in
`testProgram` returns slot 1, the word `3`. -/
theorem pairSlot_fgetBorrowed (runtime : Runtime.Interface) :
    ∃ arrayMemory finalMemory : Memory.State,
      CallReturnsFrom testProgram runtime (fgetBorrowedFunction objectPointer ids)
        [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord 1)] arrayMemory
        finalMemory (.long 3) := by
  obtain ⟨arrayMemory, valid, -, slot⟩ := pair_exists
  obtain ⟨finalMemory, -, run⟩ := callReturnsFrom_fgetBorrowed (runtime := runtime) ids unboxCall
    getCoreTarget toArrayTarget dataOffset (by decide) (by decide) valid (index := 1)
    (by decide) (by decide) (.inr ⟨3, rfl⟩) slot
  exact ⟨arrayMemory, finalMemory, run⟩

/-- **The contract call on `#[1, 3]`.** The contract `ArrayGetBorrowed` admits the call of
`lean_array_fget_borrowed` on `#[1, 3]` and the boxed index `lean_box(1)` with the result `3`,
and `callReturnsFrom_fgetBorrowed_of_contract` gives the same call of the body. -/
theorem pairSlot_contract (runtime : Runtime.Interface) :
    ∃ arrayMemory finalMemory : Memory.State,
      Contract.ArrayGetBorrowed
        [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord 1)] arrayMemory (.long 3)
        arrayMemory ∧
      CallReturnsFrom testProgram runtime (fgetBorrowedFunction objectPointer ids)
        [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord 1)] arrayMemory
        finalMemory (.long 3) := by
  obtain ⟨arrayMemory, valid, fields, slot⟩ := pair_exists
  have admitted : Contract.ArrayGetBorrowed
      [.pointer Memory.empty.nextBlock Offset.zero, .long (taggedWord 1)] arrayMemory (.long 3)
      arrayMemory :=
    ⟨_, 2, 2, 1, rfl, fields, by decide, rfl, slot⟩
  obtain ⟨finalMemory, -, run⟩ := callReturnsFrom_fgetBorrowed_of_contract (runtime := runtime)
    ids unboxCall getCoreTarget toArrayTarget dataOffset (by decide) (by decide) admitted
    (fun _ found => by cases found; exact valid) (.inr ⟨3, rfl⟩)
  exact ⟨arrayMemory, finalMemory, admitted, run⟩

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms pairSlot_fgetBorrowed pairSlot_contract
  CertiLean.Tactic.Header.Unbox.UnboxCall.callsReturnFrom
  callReturnsFrom_fgetBorrowed callReturnsFrom_fgetBorrowed_of_contract

end CertiLeanTest.Header.ArrayFget

end

section

/-!
# The call step of `Array.size` at an extended runtime

The premise `includes` of `Tactic.Certify.ArrayCall.keptCallee_callRunAt` holds at every runtime
that extends a base runtime by the calls of the contracts of the table `ArrayCall.arrayEntries`
(`ContractLayer.includesOf_union`), so the theorem applies there to every source step of
`Array.size`, at the tie of the array route without the string tie (`RouteTie False`).
-/

namespace CertiLeanTest.Header.ArraySizeCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Certify.ArrayCall

/-- `keptCallee_callRunAt` at `Array.size` at the runtime that extends `base` by the calls of
`arrayEntries`, for every source step of `Array.size`. -/
example {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    (base : Runtime.Interface) (ghost : MpzGhost) {values : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .size values state finalState result) :
    FundefCallRunAt (RouteTie False) program
      (externalUnion base (ContractLayer.Call arrayEntries ghost base)) projectionIds
      (callee .size) (calleeParameters .size) (fun _ => True)
      (presentBy ArrayOp.size.dropped values) state finalState result := by
  exact keptCallee_callRunAt (ContractLayer.includesOf_union _ base ghost) .size rfl
    (fun tie => tie.1) (fun string => absurd string (by decide)) step trivial

end CertiLeanTest.Header.ArraySizeCall

end

section

/-!
# `SizeReady` of the test program by kernel lookups

The instance of `Tactic.Certify.ArrayCall.SizeReady.ofFunctionAt` at one example program:
`testProgram` of `CertiLeanTest.Header.ArraySize` meets `SizeReady` at its identifiers `ids` and
`boxIds` from the functions that `functionAt` finds (by `rfl`), the `freshIn` checks (by kernel
evaluation) and the offset of `m_size`. The second example shows that `freshIn` rejects an
identifier that is a parameter of `lean_array_get_size`. The last one is an instance of the rule
`Contract.ArrayGetSize` of the contract of `lean_array_get_size`: the call on the empty array of
capacity 1 allocated in the empty memory.
-/

namespace CertiLeanTest.Header.ArraySizeReady

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC.ArraySizeClight
open CertiLean.Tactic.Certify.ArrayCall
open CertiLeanTest.Header.ArraySize
open CertiLeanTest.Header.Int64SintSmall (boxIds)

/-- `testProgram` meets `SizeReady` at `ids` and `boxIds` by `SizeReady.ofFunctionAt`. -/
example : SizeReady testProgram ids boxIds :=
  SizeReady.ofFunctionAt namesNodup rfl rfl rfl (by decide +kernel) sizeOffset

/-- The identifier of the parameter of `lean_array_get_size` is not fresh in it. -/
example : freshIn (getSizeFunction objectPointer ids) ids.string = false := by
  decide +kernel

/-- The rule of `lean_array_get_size` admits a call on the empty array of capacity 1 that
`arrayAllocationMemory` allocates in the empty memory (`Contract.arraySize_model`). -/
example : ∃ memory result finalMemory,
    Runtime.Contract.ArrayGetSize [.pointer Memory.empty.nextBlock Offset.zero] memory result
      finalMemory := by
  obtain ⟨memory, -, fields, -, -, -⟩ :=
    CertiLean.Source.Claim.arrayAllocationMemory_exists Memory.empty (capacity := 1) (by decide)
  obtain ⟨result, finalMemory, -, rule⟩ := Runtime.Contract.arraySize_model fields (by decide)
  exact ⟨memory, result, finalMemory, rule⟩

end CertiLeanTest.Header.ArraySizeReady

end

section

/-!
# NON-VACUITY of the call of `lean_array_to_list` as an owned-call step

* `toListFunction_callsReturnOwned`: the body `t = lean_array_to_list(a); return t;` returns the
  list of the boxed entries `[3, 4]` built from the memory after the release
  (`ArrayToListRuntimeLayer.arrayToListValue`) at `externalUnion base
  (ArrayToListRuntimeLayer.Call base)` (`CallsReturnOwned`, at every base interface, frame and
  owned set that contains the array's block) from the state whose memory `shared` holds an array
  of `lean_box(3)`, `lean_box(4)` (`BoxedArray`) with count 2 at the pointer in `a`:
  `CallsReturnOwned.arrayToList` on `[a]`, whose release stores the count 1, and the state after
  the call holds a fresh list `[3, 4]` (`MemRep.Fresh`, by `Encoding.list (Encoding.tagged id _)`)
  at the pointer in `t`. This is one example; the step covers every boxed array and every
  injective `index`. `CertiLeanTest.Source.ArrayToList.replicate_boxedArray` is an instance of
  the premise `BoxedArray` (the arrays of `lean_mk_array`).
-/

namespace CertiLeanTest.Header.ArrayToListCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim

/-- The temporaries of `toList`: the array `a` and the list `t`. -/
abbrev sourceTemp : Clight.Ident := .one
@[inherit_doc sourceTemp] abbrev listTemp : Clight.Ident := .bit0 .one
/-- The global definitions: `lean_array_to_list` and `toList`. -/
abbrev arrayToListId : Clight.Ident := .bit1 .one
@[inherit_doc arrayToListId] abbrev toListId : Clight.Ident := .bit0 (.bit0 .one)

/-- `lean_object *toList() { t = lean_array_to_list(a); return t; }`, with the array `a` a
temporary. -/
def toListFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := [(sourceTemp, ExternalCallTotal.objectType),
    (listTemp, ExternalCallTotal.objectType)]
  body := .sequence
    (.call (some listTemp)
      (.variable arrayToListId (.function [ExternalCallTotal.objectType]
        ExternalCallTotal.objectType Clight.defaultCallingConvention))
      [.tempVariable sourceTemp ExternalCallTotal.objectType])
    (.return (some (.tempVariable listTemp ExternalCallTotal.objectType)))

/-- The program of `toList` and the header declaration of `lean_array_to_list`. -/
def toListInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(arrayToListId, .function (.external
        (ArrayToListRuntimeLayer.arrayToListExternal LP64ClightContext.context)
        [ExternalCallTotal.objectType] ExternalCallTotal.objectType
        Clight.defaultCallingConvention)),
      (toListId, .function (.internal toListFunction))]
  publicNames := []
  main := toListId

/-- The checked program of `toListInput`. -/
def toListProgram : CheckedProgram where
  input := toListInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The runtime of `toList`: a base interface with the model calls of `lean_array_to_list`. -/
abbrev runtime (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (ArrayToListRuntimeLayer.Call base)

/-- The boxes of natural numbers. -/
abbrev boxes : Encoding Nat := Encoding.tagged id fun _ _ h => h

/-- **The satisfiability instance of `CallsReturnOwned.arrayToList`.** When `shared` holds the
array of `lean_box(3)`, `lean_box(4)` with count 2 at `.pointer block 0`, `block` is owned, `a`
holds that pointer and the store of the count 1 gives `released`, the body of `toList` returns the
list of `[3, 4]` built from `released`, at every frame `locals`: the call of `lean_array_to_list`
on `[a]` is the step `CallsReturnOwned.arrayToList`, whose next state holds a fresh list `[3, 4]`
at the pointer in `t`, and `return t` returns it. -/
theorem toListFunction_callsReturnOwned (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (locals : LocalEnvironment (clightModel toListProgram (runtime base)))
    (owned : Block → Prop) {shared released : Memory.State} {block : Block}
    (inside : owned block)
    (array : BoxedArray shared block [3, 4])
    (count : DecRef.CountAt shared block Offset.zero 2)
    (stored : shared.store .int32 block 0 (.int (1 : Int32).toUInt32) = some released)
    (var : Clight.Ident → Clight.CType →
      Option (clightModel toListProgram (runtime base)).Value)
    (temps : TempEnvironment (clightModel toListProgram (runtime base))) :
    CallsReturnOwned toListProgram (runtime base) toListFunction locals
      owned toListFunction.body []
      (fun memory var' temps' => memory = shared ∧ var' = var ∧
        temps' = temps.set sourceTemp (.pointer block Offset.zero))
      (ArrayToListRuntimeLayer.arrayToListValue [3, 4] released) := by
  exact .sequence (CallsReturnOwned.arrayToList projectionIds id (fun _ _ h => h)
    (S' := fun memory var' temps' => var' = var ∧
      temps' = (temps.set sourceTemp (.pointer block Offset.zero)).set listTemp
        (ArrayToListRuntimeLayer.arrayToListValue [3, 4] released) ∧
      (MemRep.image projectionIds (Encoding.list boxes)).Fresh released memory
        [3, 4] (ArrayToListRuntimeLayer.arrayToListValue [3, 4] released))
    ⟨by decide, .head _, by decide⟩
    (fun _ _ _ hS => by
      obtain ⟨rfl, rfl, rfl⟩ := hS
      refine ⟨block, [3, 4], 2, 1, rfl, inside, array, count, by decide,
        Memory.State.validAccess_of_store stored, fun released' release _ fresh => ?_⟩
      have same : released' = released := by
        cases release with
        | decrement count' _ store =>
          cases DecRef.CountAt.unique count count'
          exact Option.some.inj (store.symm.trans stored)
        | cold count' notAbove _ _ =>
          cases DecRef.CountAt.unique count count'
          exact absurd (by decide) notAbove
        | persistent count' =>
          exact absurd (DecRef.CountAt.unique count count') (by decide)
      subst same
      exact ⟨rfl, rfl, fresh (by decide)⟩)
    (.next (.tail fun _ _ _ hS => by obtain ⟨rfl, rfl, -⟩ := hS; rfl)))

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms toListFunction_callsReturnOwned CallsReturnOwned.arrayToList
  CallsReturnOwned.release

end CertiLeanTest.Header.ArrayToListCall

end

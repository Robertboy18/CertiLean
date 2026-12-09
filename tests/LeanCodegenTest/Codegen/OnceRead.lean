/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/


import LeanCodegen.EndToEnd.Closing.Once
import LeanCodegen.Runtime.Header.Once
import LeanCodegen.Simulation.Concrete.Body.OnceCold
import LeanCodegen.Tactic.Codegen.Certify

/-!
# The once read on the callee route

Three functions of Lean 4.35's library read an extracted closed term through its once cell
(`lean_obj_once`, lean.h:3516-3521) and return it: `Std.LinearOrderPackage.ofLE._auto_1`
(Init.Data.Order.PackageFactories), the syntax of the default tactic of an auto-bound argument;
`Lean.«term∀__,_»` (Init.BinderPredicates), the parser descriptor of a `syntax` command of the
category `term`; and `Lean.Parser.Attr.cbvSimprocAttr` (Init.CbvSimproc), that of a `syntax`
command of the category `attr`. `certify_codegen` takes only functions compiled in its own
module, so the certify inputs here are the same declarations made in this module, in the
namespace `OnceRead`: `preorderOfLE` and `linearOfLE` with the same default tactic (the body of
`linearOfLE._auto_1` reads the closed term `OnceRead.preorderOfLE._auto_1._closed_42` and returns
it), `onceBinder` (`syntax ... binderPred ... : term`) and `onceAttr` (`syntax ... : attr`).

`certify_codegen` takes the once route (`Tactic.Codegen.Once`, fragment `once`) for
`linearOfLE._auto_1`, `onceBinder` and `onceAttr`, whose recordings have 44, 21 and 16
declarations (the recording of `linearOfLE._auto_1` holds the chain of closed terms that build the
syntax it reads): it certifies the whole body with its
once read (`f.codegen.body_ready`, one kernel evaluation of the validator at the table
`f.codegen.cells` of the closed terms the body reads, with no call target and no ground static;
the validator's node `once i`, `BodyModule.checkOnceRead`, checks the read against the target `i`
of the module, built by `Closing.Input.onceTarget` from the slot, cell and initializer globals of
the closed term in the lowered program) and states and proves `f.codegen.refines : ∀ value, (∀
entry ∈ f.codegen.cells, GeneratedValueType (value entry.1) entry.2.1) → EndToEnd.OnceCallRefines
...` (`Closing.Input.CalleeEntryReady.onceCellsCallRefines`): claim level 1 under the premise that
the once cells read are warm (`OnceStatics.Warm` of the caller world: the once cell of each closed
term holds the state 1 and its slot a target value related to `value` at it, the pointer to the
object for a heap object). The recording of `onceLong`, a `syntax` command with a binder
identifier and forty atoms, has more than `Once.maxDeclarations` declarations, so the once route
does not take it and certify rejects it before the kernel evaluation as without the route. The
once route takes `onceScalar`, as
`Int8.maxValueSealed` (Init.Data.Range.Polymorphic.SInt), whose body reads its closed term
through the scalar once read `lean_uint8_once` (lean.h:3525-3530) at the IR type `UInt8`, with the
same theorem `onceCellsCallRefines` at the slot type `uint8_t` (`onceScalar_refines` at the byte 127;
`Codegen/OnceScalar.lean` has a closed term at each of the five scalar once reads). At `onceScalar`
it also states `f.codegen.refines_cold`, the claim from a caller world whose once cell is cold or
warm (`OnceColdCallRefines`, under the premise `OnceInitRefines` of the initializer), and at the
object once read of `onceBinder` none. It takes `onceTactic`, a `syntax` command of the category
`tactic` with the arguments of `Lean.Parser.Tactic.simpArith` (Init.Meta), also under
`maxRecDepth 256`: the kernel's check of
`evaluation_eq` alone stops with deep recursion under that limit, and `certify_codegen` runs the
kernel checks of the once route and of the steps before it under its own limit
(`recordingRecDepth`). It does not take `onceThenMul`, whose body after the read of a closed
integer through `lean_obj_once` multiplies (`Int.mul`, a node the search has no case for):
certify rejects it before the kernel evaluation with the text it gives without the route
(`onceRejection?` in `Tactic.Codegen.Verdict`).

## The warm premise of the once read at a populated frame

`LocatedRecursiveWith.onceReadLet` (Simulation/Concrete/Body/OnceReadLet.lean) steps a callee body
whose first statement reads one closed term through its once cell (`lean_obj_once`,
lean.h:3516-3521, or a scalar once read, lean.h:3525-3566) under `RootFrame.OnceFilled` of the
frame; `Closing.Input.CalleeEntryReady.onceCellsCallRefines` (EndToEnd/Closing/Once.lean) applies
it at the root frame of a call from a caller world whose once cells read are warm (`OnceStatics.Warm`:
the once cell of the closed term holds the state 1 and its slot a target value related to the
stored value, the pointer to the object for a heap object).

`onceHeap_filled` is an instance of the premise of `onceReadLet` at a populated `some` frame:
`onceHeapInput` has the once cell `l_c_once`, the value slot `l_c`, a block `l_c_object` that
stands for the persistent object of the closed term, and its initializer `_init_l_c`; in the
memory that the two stores of `lean_obj_once_cold` make from its initial memory (the pointer to
the object into the slot, then 1 into the state of the cell), the one-entry table of `c` with
the heap object at the address of `l_c_object` is warm (`onceHeap_warm`, by
`OnceStatics.warm_singleton_of_stores`), and `RootFrame.OnceFilled` holds at the root frame of
that memory with the slot and the cell reserved (`RootFrame.OnceFilled.of_warm`).

## The cold premise at program start

`onceBinder_cold` is an instance, for the certified row `OnceRead.onceBinder`, of the premise
`OnceStatics.ColdOrWarm` that `OnceColdRuntimeLayer.clight1Once_closedConstantRead`
(Simulation/Concrete/Body/OnceCold.lean) takes: the lowered file of `OnceRead.onceBinder` declares
the slot and the cell of its closed term `_closed_19` as the C emitter does (the kernel's check
`OnceStatics.cellsDefinedCheck`, `onceBinder_cellsDefined`), so in the initial memory of its program
the table of `OnceRead.onceBinder.codegen.refines` (`onceBinderStatics`, `onceBinder_refines`) is
cold at every address (`OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck`).
-/

namespace OnceRead

/-- A function with an auto-bound argument, as `Std.PreorderPackage.ofLE`. -/
def preorderOfLE (n : Nat) (_refl : n ≤ n := by exact Nat.le_refl _) : Nat := n

/-- A function with the same default tactic, as `Std.LinearOrderPackage.ofLE`: the body of
`linearOfLE._auto_1` reads the closed term extracted for `preorderOfLE._auto_1`. -/
def linearOfLE (n : Nat) (_refl : n ≤ n := by exact Nat.le_refl _) : Nat := n

open Lean in
/-- A `syntax` command of the category `term` with a binder predicate, as `Lean.«term∀__,_»`. -/
syntax (name := onceBinder) "once∀ " binderIdent binderPred ", " term : term

/-- A `syntax` command of the category `attr`, as `Lean.Parser.Attr.cbvSimprocAttr`. -/
syntax (name := onceAttr) "once_simproc"
  (Lean.Parser.Tactic.simpPre <|> Lean.Parser.Tactic.simpPost)? : attr

open Lean in
/-- A `syntax` command of the category `term` with a binder identifier and forty atoms: the parser
descriptor that its body reads is the last of a chain of closed terms, one for each atom and each
sequence of two parsers, so its recording has more than `Once.maxDeclarations` declarations. -/
syntax (name := onceLong) "once_long" binderIdent "a0" "a1" "a2" "a3" "a4" "a5" "a6" "a7" "a8" "a9"
  "b0" "b1" "b2" "b3" "b4" "b5" "b6" "b7" "b8" "b9" "c0" "c1" "c2" "c3" "c4" "c5" "c6" "c7" "c8"
  "c9" "d0" "d1" "d2" "d3" "d4" "d5" "d6" "d7" "d8" "d9" : term

/-- A constant of a scalar type, as `Int8.maxValueSealed`: its body reads the closed term
`onceScalar._closed_0` through the once cell `lean_uint8_once`. -/
def onceScalar : Int8 := Int8.maxValue

/-- A product with a closed integer: the body reads the closed term of the literal through
`lean_obj_once`, then multiplies. -/
def onceThenMul (n : Int) : Int := n * 100000000000000000000

open Lean.Parser.Tactic in
/-- A `syntax` command of the category `tactic` with the arguments of
`Lean.Parser.Tactic.simpArith`. -/
syntax (name := onceTactic) "once_tactic " optConfig (discharger)? (&" only")?
  (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? (location)? : tactic

end OnceRead

-- The kernel's heartbeats of `evaluation_eq` and of the claim count against the command: 153
-- million of the 200 million of the default budget for `onceBinder` under `lean`, over it under
-- `lake build`.
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certify_codegen OnceRead.onceBinder

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 400000 in
certify_codegen OnceRead.onceAttr

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxHeartbeats 1000000 in
certify_codegen OnceRead.linearOfLE._auto_1

-- Under a recursion limit below the one the kernel's checks of the recording need.
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
set_option maxRecDepth 256 in
set_option maxHeartbeats 1000000 in
certify_codegen OnceRead.onceTactic

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of OnceRead.onceLong (witness hole, without node checks): let _x.300 := OnceRead.onceLong._closed_125; a hole reads a constant, which the validator has no case for, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen OnceRead.onceLong

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen OnceRead.onceScalar

/--
error: certify_codegen: G (residual): callee: the body validator leaves 1 hole in the body of OnceRead.onceThenMul (witness hole, without node checks): let _x.5 := OnceRead.onceThenMul._closed_1; a hole reads a constant, which the validator has no case for, so certify stops before the kernel evaluation
-/
#guard_msgs (drop warning, all) in
certify_codegen OnceRead.onceThenMul

#check @OnceRead.linearOfLE._auto_1.codegen.refines
#check @OnceRead.onceBinder.codegen.refines

#check @OnceRead.onceAttr.codegen.refines

#check @OnceRead.onceTactic.codegen.refines

#check @OnceRead.onceScalar.codegen.refines

-- The cold claim (`Once.refinesColdClaim`): `certify_codegen` states `refines_cold` at the scalar
-- once read of `onceScalar` (`lean_uint8_once`), and keeps the warm claim alone at the object once
-- read of `onceBinder` (`lean_obj_once`), whose read from a cold cell has no claim.
#check @OnceRead.onceScalar.codegen.refines_cold

open Lean in
run_meta do
  if (← getEnv).contains `OnceRead.onceBinder.codegen.refines_cold then
    throwError "certify stated a cold claim at the object once read of OnceRead.onceBinder"

open Lean
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd

namespace LeanCodegenTest.Codegen.OnceRead

/-- The identifier of the once cell `l_c_once`. -/
abbrev cellIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c_once"

/-- The identifier of the value slot `l_c`. -/
abbrev slotIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c"

/-- The identifier of the block that stands for the persistent object of the closed term. -/
abbrev objectIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c_object"

/-- The identifier of the initializer `_init_l_c`. -/
abbrev initIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "_init_l_c"

/-- The program of the once cell, the value slot, the object block and the initializer of one
extracted closed term. -/
def onceHeapInput : Clight.ProgramInput where
  compositeTypes := [OnceCellClight.composite LP64ClightContext.onceCellIdentifiers]
  definitions := [
    (cellIdent, .variable
      { info := OnceCellClight.type LP64ClightContext.onceCellIdentifiers
        initializers := OnceCellClight.initializerData
        readonly := false
        volatile := false }),
    (slotIdent, .variable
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

/-- The once cell is the first block. -/
theorem cell_symbol : (Global.ofProgram onceHeapInput).findSymbol cellIdent = some .one := by
  decide +kernel

/-- The value slot is the second block. -/
theorem slot_symbol :
    (Global.ofProgram onceHeapInput).findSymbol slotIdent = some (.bit0 .one) := by
  decide +kernel

/-- The initializer is the fourth block. -/
theorem init_symbol :
    (Global.ofProgram onceHeapInput).findSymbol initIdent = some (.bit0 (.bit0 .one)) := by
  decide +kernel

/-- The memory after the two stores of `lean_obj_once_cold` for the object in the block of
`l_c_object` (the third block): the pointer to it into the slot, then 1 into the state of the
cell. -/
def heapWarmedMemory : Option Memory.State :=
  (Global.initialMemory onceHeapInput).bind fun memory =>
    (memory.store .int64 (.bit0 .one) 0 (.pointer (.bit1 .one) Offset.zero)).bind fun stored =>
      stored.store .int32 .one 0 (.int 1)

/-- The two stores succeed in the initial memory of `onceHeapInput`. -/
theorem heapStores_isSome :
    ((Global.initialMemory onceHeapInput).bind fun memory =>
      (memory.store .int64 (.bit0 .one) 0 (.pointer (.bit1 .one) Offset.zero)).bind
        fun stored => stored.store .int32 .one 0 (.int 1)).isSome = true := by
  decide +kernel

/-- The warmed memory has the four blocks of the globals of `onceHeapInput`. -/
theorem heapWarmed_nextBlock :
    heapWarmedMemory.map (·.nextBlock.toNat) = some 5 := by
  decide +kernel

/-- The heap object of the closed term: the source address `2`, which `BlockAllocation.identity`
maps to the third block. -/
abbrev objectAddress : SourceAddress := 2

/-- The reserved blocks of the frame: the slot and the cell. -/
abbrev onceReserved : Block → Prop := fun block => block = .bit0 .one ∨ block = .one

/--
An instance of `OnceStatics.Warm` at a heap object: in the memory obtained from the initial memory
of `onceHeapInput` by the two stores of `lean_obj_once_cold` for the object in the block of
`l_c_object`, the one-entry table of `c` with the stored value `.heap objectAddress` is warm, with
the slot and the cell as the reserved set, in the world `BlockAllocation.identity` of that memory,
which maps `objectAddress` to that block.
-/
theorem onceHeap_warm :
    ∃ initial stored warmed,
      Global.initialMemory onceHeapInput = some initial ∧
      initial.store .int64 (.bit0 .one) 0 (.pointer (.bit1 .one) Offset.zero) = some stored ∧
      stored.store .int32 .one 0 (.int 1) = some warmed ∧
      heapWarmedMemory = some warmed ∧
      (OnceStatics.mk [(`c, slotIdent, cellIdent)] fun _ => .heap objectAddress).Warm
        onceHeapInput onceReserved (BlockAllocation.identity warmed) warmed := by
  have both := heapStores_isSome
  cases initialized : Global.initialMemory onceHeapInput with
  | none =>
      rw [initialized, Option.bind_none] at both
      cases both
  | some initial =>
      rw [initialized, Option.bind_some] at both
      cases storeSlot :
          initial.store .int64 (.bit0 .one) 0 (.pointer (.bit1 .one) Offset.zero) with
      | none =>
          rw [storeSlot, Option.bind_none] at both
          cases both
      | some stored =>
          rw [storeSlot, Option.bind_some] at both
          obtain ⟨warmed, storeCell⟩ := Option.isSome_iff_exists.mp both
          have memoryEq : heapWarmedMemory = some warmed := by
            unfold heapWarmedMemory
            rw [initialized, Option.bind_some, storeSlot, Option.bind_some, storeCell]
          have next : warmed.nextBlock.toNat = 5 := by
            simpa [memoryEq] using heapWarmed_nextBlock
          have valid : warmed.validBlock (.bit1 .one) := by
            unfold Memory.State.validBlock
            rw [next]
            decide
          obtain ⟨allocated, image⟩ := BlockAllocation.identity_toBlock valid
          exact ⟨initial, stored, warmed, rfl, storeSlot, storeCell, memoryEq,
            OnceStatics.warm_singleton_of_stores slot_symbol cell_symbol (.inl rfl) (.inr rfl)
              (by decide)
              (EmbeddedValueRelation.heap_iff.mpr ⟨allocated,
                congrArg (fun block => Concrete.Value.pointer block Offset.zero) image.symm⟩)
              trivial storeSlot storeCell⟩

/--
THE instance of the premise `filled` of `LocatedRecursiveWith.onceReadLet` at a populated root
frame: at the root frame of the warmed memory of `onceHeapInput`, with the slot and the cell
reserved, for every return type, the once cell of `c` is filled with the object at
`objectAddress` in the world `BlockAllocation.identity` of that memory, the initializer
`_init_l_c` naming a block (`RootFrame.OnceFilled.of_warm` on `onceHeap_warm`).
-/
theorem onceHeap_filled (returnType : Lean.Expr) :
    ∃ warmed, heapWarmedMemory = some warmed ∧
      RootFrame.OnceFilled (some ⟨onceReserved, warmed, returnType⟩) onceHeapInput
        (BlockAllocation.identity warmed) (.heap objectAddress) slotIdent cellIdent initIdent := by
  obtain ⟨_, _, warmed, _, _, _, memoryEq, warm⟩ := onceHeap_warm
  have next : warmed.nextBlock.toNat = 5 := by
    simpa [memoryEq] using heapWarmed_nextBlock
  refine ⟨warmed, memoryEq,
    RootFrame.OnceFilled.of_warm warm (List.mem_singleton_self _) ?_ init_symbol⟩
  intro block reserved
  unfold Memory.State.validBlock
  rcases reserved with rfl | rfl <;> (rw [next]; decide)

/-- The C name `c` of the closed term `closed` that the emitter context of `input` resolves (the
empty string when it does not resolve it). -/
noncomputable def closedCName (input : Closing.Input) (closed : Name) : String :=
  match Direct.requireFunction input.directContext closed with
  | .ok info => info.cName
  | .error _ => ""

/-- The one-entry table of the once read of the closed term `closed` of `input` whose slot holds
`value`: `closed` with the identifiers of `c` and `c_once` for its C name `c` (`closedCName`), the
table of the claim `f.codegen.refines` of the once route at `value`. -/
noncomputable abbrev onceStatics (input : Closing.Input) (closed : Name) (value : SourceValue) :
    OnceStatics :=
  OnceStatics.mk [(closed, LP64ClightContext.sourceIdentifier (closedCName input closed),
    LP64ClightContext.sourceIdentifier (closedCName input closed ++ "_once"))] fun _ => value

/-- The table of the once read of `OnceRead.onceBinder` at `address`: its closed term `_closed_19`
holding the heap object at `address`. -/
noncomputable abbrev onceBinderStatics (address : SourceAddress) : OnceStatics :=
  onceStatics OnceRead.onceBinder.codegen.input `OnceRead.onceBinder._closed_19 (.heap address)

/-- `onceBinderStatics address` is the table of `OnceRead.onceBinder.codegen.refines` at the heap
object at `address`, of the object type of the read (`GeneratedValueType.heap`): the refinement
holds at it, by definitional unfolding. -/
theorem onceBinder_refines (address : SourceAddress) :
    OnceCallRefines OnceRead.onceBinder.codegen.program (onceBinderStatics address)
      OnceRead.onceBinder.codegen.function OnceRead.onceBinder.codegen.declaration
      OnceRead.onceBinder.codegen.code :=
  OnceRead.onceBinder.codegen.refines (fun _ => .heap address) fun _ member => by
    obtain rfl := List.mem_singleton.mp member
    exact .heap address _ rfl

/-- The lowered file of `OnceRead.onceBinder` declares the slot and the cell of its closed term
`_closed_19` as the C emitter does (`OnceStatics.cellsDefinedCheck`). -/
theorem onceBinder_cellsDefined :
    OnceStatics.cellsDefinedCheck OnceRead.onceBinder.codegen.input.evaluation.lowered.definitions
      (onceBinderStatics 0).cells = true := by
  decide +kernel

/--
An instance of the cold premise of `OnceColdRuntimeLayer.clight1Once_closedConstantRead` at
program start for a certified row: in the initial memory of the program of `OnceRead.onceBinder`,
the table of `OnceRead.onceBinder.codegen.refines` is cold (`OnceStatics.ColdOrWarm` with the source
cell empty) at every address and in every world, with the blocks of the global symbols as the
reserved set (`OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck` on
`onceBinder_cellsDefined`).
-/
theorem onceBinder_cold {memory : Memory.State}
    (memoryEquation :
      Global.initialMemory OnceRead.onceBinder.codegen.input.program.input = some memory)
    (address : SourceAddress) (allocation : BlockAllocation) :
    (onceBinderStatics address).ColdOrWarm OnceRead.onceBinder.codegen.input.program.input
      (fun _ => none)
      (fun block => ∃ identifier,
        (Global.ofProgram OnceRead.onceBinder.codegen.input.program.input).findSymbol identifier =
          some block)
      allocation memory :=
  OnceStatics.coldOrWarm_initialMemory_of_cellsDefinedCheck memoryEquation
    OnceRead.onceBinder.codegen.input.programCertificate.definitionNamesNodup
    (fun identifier _ found => ⟨identifier, found⟩)
    (fun _ _ found => OnceRead.onceBinder.codegen.input.lowered_mem found)
    onceBinder_cellsDefined

/-- `OnceRead.onceScalar.codegen.refines` at the byte 127 of `Int8.maxValue` in the slot of its
closed term `_closed_0`, of the IR type `UInt8` of the read (`GeneratedValueType.scalar`): the
claim of a once read through `lean_uint8_once`. -/
theorem onceScalar_refines :
    OnceCallRefines OnceRead.onceScalar.codegen.program
      (onceStatics OnceRead.onceScalar.codegen.input `OnceRead.onceScalar._closed_0
        (.scalar (.uint8 127)))
      OnceRead.onceScalar.codegen.function OnceRead.onceScalar.codegen.declaration
      OnceRead.onceScalar.codegen.code :=
  OnceRead.onceScalar.codegen.refines (fun _ => .scalar (.uint8 127)) fun _ member => by
    obtain rfl := List.mem_singleton.mp member
    exact .scalar (.uint8 127)

#assert_axioms onceBinder_refines onceBinder_cold onceScalar_refines

end LeanCodegenTest.Codegen.OnceRead

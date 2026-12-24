/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.Closing.Warm.Reach

/-!
# A closed term that reads a tagged static keeps constructor values

The shape of the closed term `Char.succ?._closed_0`: it reads the static `_boxed_const_1`, the
boxed scalar that the module initializer stores, and returns `some` of it. Over the warm read of
that static at a tagged value, its source runs satisfy `KeepsReach`
(`CertiLean.EndToEnd.constructorsCheck_keepsReach_warm`): the premises of the theorem hold at this
table and body. The premise `tagged` of `ObjectInitRefinesWarm.of_staticCallRefines` holds at the
table of statics with that one entry and that value (`statics_tagged`). The premises `placed` and
`apart` of `StaticValues.Placed.store_of_ne` hold together at the empty table, after every store
(`placed_store_empty`). The premise `warmOutside` of the claim
`CalleeEntryReady.onceObjectInitCallRefinesWarm` holds at the placed statics of the empty table for
every cell (`outsideCell_empty`, from `StaticValues.Placed.outsideCell`) and at the premise that
always holds (`outsideCell_true`). The premise `apart` of
`CalleeEntryReady.onceObjectStaticCallRefines` holds at `statics` for a cell at another global
(`statics_apart`). The body of the static itself, a box of a `UInt32` literal, returns a tagged
value in every run (`staticBody_tagged`, from `CertiLean.EndToEnd.taggedBoxCheck_returned`).
-/

namespace CertiLeanTest.Certify.WarmReach

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean
open CertiLean.EndToEnd (KeepsReach constructorsCheck constructorsCheck_keepsReach_warm
  WarmOutsideCell)
open CertiLean.CompCert.V318.Concrete.Runtime (StaticValues)

/-- The name of the static that the closed term reads. -/
def static : Name := `Example.succ._closed_0._boxed_const_1

/-- The stored values: the static holds the tagged value `9`. -/
def cells (name : Name) : Option SourceValue :=
  if name == static then some (.tagged 9) else none

/-- `let _x.1 := _boxed_const_1; let _x.2 := some _x.1; return _x.2`. -/
def body : Code .impure :=
  .let { fvarId := ⟨.num `_uniq 1⟩, binderName := .num `_x 1, type := ImpureType.object,
         value := .fap static #[] } <|
  .let { fvarId := ⟨.num `_uniq 2⟩, binderName := .num `_x 2, type := ImpureType.object,
         value := .ctor { name := ``Option.some, cidx := 1, size := 1, usize := 0, ssize := 0 }
           #[.fvar ⟨.num `_uniq 1⟩] } <|
  .return ⟨.num `_uniq 2⟩

/-- The declaration of the closed term. -/
def declaration : Decl .impure where
  name := `Example.succ._closed_0
  levelParams := []
  type := default
  params := #[]
  value := .code body
  inlineAttr? := none

example : constructorsCheck [static] [] body = true := by rfl

/-- The source runs of the closed term over the warm read of its static keep and return
constructor values. -/
theorem keepsReach :
    KeepsReach fun state initialized result => ∃ bodyState,
      Exec (CertiLean.Runtime.model
          ((CertiLean.Source.Model.prims.withWarmCells cells).closeCalls [declaration])) .empty
        (CertiLean.Source.Model.enter state) body (.returned result bodyState) ∧
      initialized = CertiLean.Source.Model.leave state bodyState :=
  constructorsCheck_keepsReach_warm (names := [static])
    (fun name member => by
      obtain rfl := List.mem_singleton.mp member
      exact ⟨⟨9, by simp [cells]⟩, by decide⟩)
    (by rfl)

/-- The table of statics with the one entry `static`, at the global identifier `Positive.one`,
and the value `.tagged 9`. -/
def statics : StaticValues := ⟨[(static, .one)], fun _ => .tagged 9⟩

/-- The premise `tagged` of `ObjectInitRefinesWarm.of_staticCallRefines` at `statics` and the
declaration of the closed term. -/
theorem statics_tagged :
    ∀ name ∈ [static],
      (∃ payload, statics.stored name = some (.tagged payload)) ∧ declaration.name ≠ name := by
  intro name member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨⟨9, StaticValues.stored_of_mem (identifier := .one) (by simp [statics])⟩, by decide⟩

/-- The premises of `StaticValues.Placed.store_of_ne` at the empty table of statics: placed in
every memory and apart from every block, so placed after every store. -/
theorem placed_store_empty {input : Clight.ProgramInput} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory stored : Memory.State} {chunk : Clight.MemoryChunk}
    {block : Block} {offset : Int} {value : Value}
    (store : memory.store chunk block offset value = some stored) :
    (⟨[], fun _ => .tagged 0⟩ : StaticValues).Placed input reserved allocation stored :=
  StaticValues.Placed.store_of_ne (memory := memory) (fun _ member => nomatch member)
    (fun _ member => nomatch member) store

/-- The premise `warmOutside` at the placed statics of the empty table, for every cell: no entry
names the block of the cell (`StaticValues.Placed.outsideCell`). -/
theorem outsideCell_empty {input : Clight.ProgramInput} {cell : Clight.Ident} :
    WarmOutsideCell ((⟨[], fun _ => .tagged 0⟩ : StaticValues).Placed input) input cell :=
  StaticValues.Placed.outsideCell fun _ member => nomatch member

/-- The premise `apart` of `CalleeEntryReady.onceObjectStaticCallRefines` at `statics` and a cell
at the global identifier `2`: the one entry is at the identifier `1`. -/
theorem statics_apart : ∀ entry ∈ statics.pointers, entry.2 ≠ (.bit0 .one : Clight.Ident) := by
  intro entry member same
  obtain rfl := List.mem_singleton.mp member
  cases same

/-- The premise `warmOutside` at the premise on the caller worlds that always holds. -/
theorem outsideCell_true {input : Clight.ProgramInput} {cell : Clight.Ident} :
    WarmOutsideCell (fun _ _ _ => True) input cell :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial

/-- The body of the static: `let _x.1 := 9; let _x.2 := box[UInt32] _x.1; return _x.2`. -/
def staticBody : Code .impure :=
  .let { fvarId := ⟨.num `_uniq 3⟩, binderName := .num `_x 1, type := ImpureType.uint32,
         value := .lit (.uint32 9) } <|
  .let { fvarId := ⟨.num `_uniq 4⟩, binderName := .num `_x 2, type := ImpureType.object,
         value := .box ImpureType.uint32 ⟨.num `_uniq 3⟩ } <|
  .return ⟨.num `_uniq 4⟩

/-- Every run of the body of the static that returns gives a tagged value: the premises of
`CertiLean.EndToEnd.taggedBoxCheck_returned` hold at the source primitives and this body. -/
theorem staticBody_tagged {joins : JoinEnv}
    {state : (CertiLean.Runtime.model CertiLean.Source.Model.prims).State}
    {result : SourceValue} {final : CertiLean.Runtime.State}
    (exec : Exec (CertiLean.Runtime.model CertiLean.Source.Model.prims) joins state staticBody
      (.returned result final)) :
    ∃ payload, result = .tagged payload :=
  CertiLean.EndToEnd.taggedBoxCheck_returned rfl exec (by rfl) rfl

end CertiLeanTest.Certify.WarmReach

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Once.ObjectCold
import CertiLeanTest.Certify.OnceRead

/-!
# The object once read of a certified row

`OnceRead.onceBinder` reads its closed term `_closed_19` through `lean_obj_once`
(tests/CertiLeanTest/Certify/OnceRead.lean). This file gives instances, at its input
`OnceRead.onceBinder.certified.input`, of the read and of the premises on the cells of
`Closing.Input.ObjectColdRead.located`:

* `onceBinderRead`: the `let` of the read of `_closed_19` is an `ObjectColdRead` of the input:
  it passes the kernel's check `onceReadCheck` at `lean_obj_once` with the identifiers of the C
  names of the closed term, its cell and its initializer, and the lowered file defines
  `lean_obj_once` as its Clight1 body and the initializer as an internal function;
* `onceBinder_member`, `onceBinder_storedObject`, `onceBinder_globalsReserved`: the entry of the
  read is in the table of `OnceRead.onceBinder.certified.refines` with a heap object as its stored
  value, and the blocks of the global symbols, the reserved set of `onceBinder_cold`, hold every
  global symbol. `onceBinder_cold` (the table is cold at program start) is the premise `related`;
* `onceBinder_initParameters`: the initializer of `_closed_19` takes no parameter;
* `onceBinder_valueTyped`, `onceBinder_initFound`, `onceBinder_initsAt`,
  `onceBinder_unlinked`: the premises `valueTyped`, `initFound`, `initsAt` and `unlinked` of
  `Closing.Input.CalleeEntryReady.onceObjectCallRefines` with no link, at the initializers that
  give the read's name, and no other, any source run `initRun`;
* `onceBinder_initRefinesNoRun`: `ObjectInitRefines` at the initializer of `_closed_19` and the
  source run with no run, the premise `init` of
  `Closing.Input.CalleeEntryReady.onceObjectInitCallRefines`;
* `onceBinder_cellsWithin`: the cold cells and the cells filled at the read's name fill only names
  with an initializer, the first premise of `OnceCellsCallRefines`.
* the second example at the end: the cold claim `OnceRead.onceBinder.certified.refines_cold` at the
  initial memory of its program (`OnceCellsCallRefines.initial`), at the 8-byte slot chunk and
  the source run with no run;
* the first example at the end: every premise of the cold claim
  `OnceRead.onceBinder.certified.refines_cold` that certify states at the read (the stored value, its
  type, the initializer's definition and `ObjectInitRefines`) holds at the heap object at any
  address and the source run with no run.

The premises on the source run of the initializer (`initKeeps`, `initObject`, `reach`) have
instances in tests/CertiLeanTest/Runtime/OnceCells.lean; `initRefines`, the Clight run of the
initializer, has none here.

These are interface tests: `onceBinder_initRefinesNoRun` and both examples take the source run
with no run (`fun _ _ _ => False`), which no initializer satisfies, so they check that the
statements fit together and exercise no cold read. The cold read with an inhabited source run of a real
initializer, its `ObjectInitRefines` and a run of the C call from the initial memory are in
tests/CertiLeanTest/Certify/OnceColdRun.lean.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EndToEnd

namespace CertiLeanTest.Certify.OnceObjectCold

open CertiLeanTest.Certify.OnceRead (closedCName onceBinderStatics onceBinder_cellsDefined)

/-- The C name of the initializer of the closed term `closed` that the emitter context of `input`
resolves (the empty string when it does not resolve it). -/
noncomputable def closedInitName (input : Closing.Input) (closed : Name) : String :=
  match Direct.requireFunction input.directContext closed with
  | .ok info => info.initName
  | .error _ => ""

/-- The `let` of the read of `_closed_19`, of the object type. -/
def onceBinderLet : LetDecl .impure where
  fvarId := ⟨`x⟩
  binderName := `x
  type := ImpureType.object
  value := .fap `OnceRead.onceBinder._closed_19 #[]

/-- The identifier of the initializer of `_closed_19`. -/
noncomputable abbrev onceBinderInitIdent : Clight.Ident :=
  LP64ClightContext.sourceIdentifier
    (closedInitName OnceRead.onceBinder.certified.input `OnceRead.onceBinder._closed_19)

/-- The internal function that the lowered file of `OnceRead.onceBinder` defines at the
initializer of `_closed_19`. -/
noncomputable def onceBinderInit : Clight.Function :=
  match OnceRead.onceBinder.certified.input.evaluation.lowered.definitions.lookup
      onceBinderInitIdent with
  | some (.function (.internal function)) => function
  | _ => OnceHeaderClight.clight1Function (lp64OnceIds "lean_obj_once" "lean_obj_once_cold")

/-- The read of `_closed_19` in the body of `OnceRead.onceBinder` is an object once read of its
input. -/
noncomputable def onceBinderRead : Closing.Input.ObjectColdRead OnceRead.onceBinder.certified.input where
  declaration := onceBinderLet
  name := `OnceRead.onceBinder._closed_19
  surface := .leanObjectPointer
  slot := LP64ClightContext.sourceIdentifier
    (closedCName OnceRead.onceBinder.certified.input `OnceRead.onceBinder._closed_19)
  cell := LP64ClightContext.sourceIdentifier
    (closedCName OnceRead.onceBinder.certified.input `OnceRead.onceBinder._closed_19 ++ "_once")
  init := onceBinderInitIdent
  initFunction := onceBinderInit
  checked := by kernel_rfl
  surfaceEmission := rfl
  slotLowering := by kernel_rfl
  onceDefined := by kernel_rfl
  initDefined := by kernel_rfl

/-- The entry of the read is the entry of the table of `OnceRead.onceBinder.certified.refines`. -/
theorem onceBinder_member (address : SourceAddress) :
    (onceBinderRead.name, onceBinderRead.slot, onceBinderRead.cell) ∈
      (onceBinderStatics address).cells :=
  List.mem_singleton_self _

/-- The stored value of the read is an object. -/
theorem onceBinder_storedObject (address : SourceAddress) :
    CertiLean.Runtime.Value.IsObject ((onceBinderStatics address).value onceBinderRead.name) :=
  trivial

/-- The blocks of the global symbols, the reserved set of `onceBinder_cold`, hold every global
symbol. -/
theorem onceBinder_globalsReserved :
    ∀ identifier block,
      (Global.ofProgram OnceRead.onceBinder.certified.input.program.input).findSymbol identifier =
          some block →
        ∃ identifier,
          (Global.ofProgram OnceRead.onceBinder.certified.input.program.input).findSymbol
            identifier = some block :=
  fun identifier _ found => ⟨identifier, found⟩

/-- The initializer of `_closed_19` takes no parameter: the premise `initParameters`. -/
theorem onceBinder_initParameters : onceBinderRead.initFunction.parameters = [] := by
  kernel_rfl

/-- The stored value of the read has the object type of its `let`: the premise `valueTyped`. -/
theorem onceBinder_valueTyped (address : SourceAddress) :
    GeneratedValueType ((onceBinderStatics address).value onceBinderRead.name)
      onceBinderRead.declaration.type :=
  .heap address _ rfl

/-- `onceInitsAt` gives `initRun` at the name of the read: the premise `initFound`. -/
theorem onceBinder_initFound
    (initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop) :
    onceInitsAt onceBinderRead.name initRun onceBinderRead.name = some initRun := by
  simp [onceInitsAt, onceBinderRead]

/-- `onceInitsAt` gives no other name an initializer: the premise `initsAt`. -/
theorem onceBinder_initsAt
    (initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop) :
    ∀ name, (onceInitsAt onceBinderRead.name initRun name).isSome = true →
      name = onceBinderRead.name := by
  intro name set
  by_cases named : name = `OnceRead.onceBinder._closed_19
  · exact named
  · simp [onceInitsAt, onceBinderRead, named] at set

/-- With no link, the name of the read is unlinked: the premise `unlinked`. -/
theorem onceBinder_unlinked :
    ([] : List (Name × Clight.Function)).lookup onceBinderRead.name = none :=
  rfl

/-- The cold cells and the cells filled with the stored value at the read's name fill only names
with an initializer of `onceInitsAt`. -/
theorem onceBinder_cellsWithin (address : SourceAddress)
    (initRun : CertiLean.Runtime.State → CertiLean.Runtime.State → SourceValue → Prop) :
    (∀ name, ((fun _ => none : Name → Option SourceValue) name).isSome = true →
        (onceInitsAt onceBinderRead.name initRun name).isSome = true) ∧
      ∀ name,
        ((fun other => if other = onceBinderRead.name then
            some ((onceBinderStatics address).value other) else none :
            Name → Option SourceValue) name).isSome = true →
          (onceInitsAt onceBinderRead.name initRun name).isSome = true := by
  refine ⟨fun _ empty => (nomatch empty), fun name filled => ?_⟩
  by_cases named : name = `OnceRead.onceBinder._closed_19
  · simp [onceInitsAt, onceBinderRead, named]
  · simp [named, onceBinderRead] at filled

/-- An interface test: `ObjectInitRefines` holds at the initializer of `_closed_19` and the
source run with no run, which no initializer satisfies; it covers no run of the initializer. -/
theorem onceBinder_initRefinesNoRun :
    ObjectInitRefines OnceRead.onceBinder.certified.input.program onceBinderRead.initFunction
      (fun _ _ _ => False) onceBinderRead.declaration.type :=
  ⟨onceBinder_initParameters, fun never => never.elim⟩

/-- An interface test: the premises of the cold claim `OnceRead.onceBinder.certified.refines_cold`
hold at the table of `OnceRead.onceBinder.certified.refines` at the heap object at `address`, the
initializer of `_closed_19` and the source run with no run. With that run no read of the empty
cell steps, so the claim it gives covers no cold read. -/
example (address : SourceAddress) :=
  OnceRead.onceBinder.certified.refines_cold (onceBinderStatics address).value
    (onceBinder_valueTyped address) (onceBinder_storedObject address) onceBinderInit
    (by kernel_rfl) (fun _ _ _ => False) ⟨onceBinder_initParameters, fun never => never.elim⟩

set_option maxRecDepth 4096 in
/-- An interface test: the cold claim `OnceRead.onceBinder.certified.refines_cold` at the table of
`OnceRead.onceBinder.certified.refines` holds at the initial memory of the program
(`OnceInitialWith`), where the cell of `_closed_19` is cold, at the 8-byte slot chunk `.int64`
that the lowered file defines (`onceBinder_cellsDefined`). It takes the source run with no run,
so no source run of the body reads the cold cell and the claim covers no cold read. -/
example (address : SourceAddress) :=
  OnceCellsCallRefines.initial (input := OnceRead.onceBinder.certified.input)
    (chunk := fun _ => .int64) (fun _ _ => OnceStatics.chunkSize_slotChunk_le _)
    (by exact onceBinder_cellsDefined)
    (OnceRead.onceBinder.certified.refines_cold (onceBinderStatics address).value
      (onceBinder_valueTyped address) (onceBinder_storedObject address) onceBinderInit
      (by kernel_rfl) (fun _ _ _ => False) ⟨onceBinder_initParameters, fun never => never.elim⟩)

end CertiLeanTest.Certify.OnceObjectCold

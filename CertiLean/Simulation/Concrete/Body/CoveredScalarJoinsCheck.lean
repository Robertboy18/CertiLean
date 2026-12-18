/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.CoveredJoinsCheck
import CertiLean.Simulation.Concrete.Body.CoveredResetHolderCheck
import CertiLean.Simulation.Concrete.Body.ScalarShapedValidate
import CertiLean.Simulation.Concrete.Heap.CoveredScalarJoins
import CertiLean.Simulation.Concrete.Jump.Data

/-!
# The check of a covered body after scalar field reads

* `ScalarJoinsFact.write`: writing a local that no local of `owned`, of the domain of `layoutsOf`
  or of `selected` names keeps `ScalarJoinsFact` when the written state meets `ObjectsTagged` (a
  write of a local of no object type meets it by `ObjectsTagged.write_scalarLocal`).
* `checkScalarJoins context call budget shaped layoutsOf owned selected fuel code`: scalar field
  reads `let y := sproj[n, k] x` whose result type is the expression of a scalar field type
  (`scalarFieldTypeOf?`), with `k` a multiple of the field's width and `8 * n + k < 2 ^ 32`, to a
  local of no object type (`scalarLocal`) that is not in `owned`, has no known layouts and is no
  discriminant of `selected`, before a body that passes `checkCoveredJoinsWith` at
  `resetCalls = false` or `checkScalarReset`. The locals are compared by the UTF-8 bytes of their
  names (`Utf8.FVarId.bytesBEq`). Linear in the reads.
* `scalarJoinsFreshLet`: the other `let`s that `checkScalarJoinsOn` passes over, a field read of
  object type or a scalar unbox (`ScalarUnbox.check`) to a fresh local, as in a body that unboxes a
  field and takes cases on it before the field reads of a reset; `ScalarJoinsFact.write_checked`
  is `ScalarJoinsFact.write` at the Boolean checks of the fresh local.
* `checkScalarReset`: the reset branch of `checkCoveredJoinsWith` at `resetCalls = false` (the
  first field read `let y := x.i` of an owned local `x` with known layouts) whose field reads before
  the reset block may be interleaved with scalar field reads (`checkScalarResetPrefix`), as Lean's
  structure update `{ r with a := s }` reads them when a scalar field follows the object fields;
  `scalarResetPending` is its oracle of the positions that the reset releases.
* `checkScalarResetScalarWith`: the reset branch when the first read of the reset object is a
  scalar field read, before the field reads and the reset block of `checkScalarResetPrefixWith`
  with no masked local (`{ r with a := s }` that keeps only scalar fields of `r`);
  `checkScalarResetScalarWith_sound` is its soundness.
* `checkScalarResetPrefixWith`, `checkScalarResetWith`, `checkScalarJoinsWith`: the same checks at
  `resetCalls`, the flag of `checkCoveredJoinsWith` under which a reset block may hold the steps
  of `resetHeldSteps` (call `let`s, boxed scalar `let`s such as nullary constructors, releases)
  and a case may be a `switch`; the checks above are their case `resetCalls = false`.
  `checkScalarResetPrefixWith` also takes the field layouts `fields` of the reset local and the
  layouts `shapes` of the locals read, so that at `resetCalls = true` its reset block may be a
  nested one (`checkResetNested`, or `checkResetHolderWith … true`, whose holder may also read
  scalar fields), when its last argument `arms` holds, one with two local join points
  (`checkResetArmsBlock`), or a chain of reset blocks nested at any depth whose holders may read
  scalar fields (`checkResetChainWith … true`); `checkScalarResetWith` and
  `checkScalarResetScalarWith` take the field layouts `fieldLayoutsOf` of the locals and pass
  those of the reset local. `checkScalarJoinsOn` takes `fieldLayoutsOf` too and passes it to them
  and to `checkCoveredJoinsOn`; a scalar field read writes no local with field layouts.
  `checkScalarJoinsWith` is `checkScalarJoinsOn` with no field layouts.
* `checkScalarResetPrefixWith_sound`, `checkScalarResetWith_sound`: at the premises of
  `checkCoveredBody_sound`, such reads and a reset block are `CoveredScalarJoinsReadyWith` at
  `resetCalls`; `checkScalarResetPrefix_sound`, `checkScalarReset_sound` are the case
  `resetCalls = false` at `CoveredScalarJoinsReady`. The theorems at `resetCalls` take the premise
  `deleteHeader`, that the runtime header declares `lean_del_object`, which binds only at
  `arms = true` (the block with two local join points releases the reset object).
* `checkScalarJoinsOn_sound`: at the premises of `checkCoveredBody_sound`, a body that passes
  `checkScalarJoinsOn … resetCalls … fieldLayoutsOf` from every state of a fact that gives
  `ScalarJoinsFact` and `FieldShapes fieldLayoutsOf` is `CoveredScalarJoinsReadyWith … resetCalls`
  from `finalHeadroom + budget` to `finalHeadroom` at that fact.
* `checkScalarJoinsWith_sound`, `checkScalarJoins_sound`: at the premises of
  `checkCoveredBody_sound`, a body that passes `checkScalarJoinsWith … resetCalls` (or
  `checkScalarJoins`) from every state of a fact that gives `ScalarJoinsFact` is
  `CoveredScalarJoinsReadyWith … resetCalls` (or `CoveredScalarJoinsReady`) from
  `finalHeadroom + budget` to `finalHeadroom` at that fact.

They hold for every program, context, frame, owned locals, layouts, selected arms, fact and body.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- Writing `value` to `written` keeps `ScalarJoinsFact` when the written state meets
`ObjectsTagged` (`tagged`) and no local of `owned` (`fresh`), with known layouts (`unshaped`) or of
a selected pair (`unselected`) has the name of `written`: the write keeps the heap and every other
local reads as before. -/
theorem ScalarJoinsFact.write {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {selected : List (FVarId × CtorInfo)} {source : CertiLean.Runtime.State} {written : FVarId}
    {value : CertiLean.Runtime.Value}
    (held : ScalarJoinsFact context primitives frame owned layoutsOf selected source)
    (fresh : ∀ other ∈ owned, other.name ≠ written.name)
    (unshaped : ∀ ⦃x : FVarId⦄ ⦃layouts : List ConstructorLayout⦄, layoutsOf x = some layouts →
      x.name ≠ written.name)
    (unselected : ∀ pair ∈ selected, pair.1.name ≠ written.name)
    (tagged : ObjectsTagged context (source.write written value)) :
    ScalarJoinsFact context primitives frame owned layoutsOf selected
      (source.write written value) := by
  refine ⟨⟨held.covered.1.write fresh, held.covered.2.1.write _ _, held.covered.2.2.write _ _⟩,
    tagged, ?_, ?_⟩
  · intro x layouts known found read
    rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (unshaped known)] at read
    exact held.shapes known read
  · intro pair member
    obtain ⟨code, picked⟩ := held.chosen pair member
    refine ⟨code, ?_⟩
    simp only [AltSelected] at picked ⊢
    obtain ⟨found, read, tagRead⟩ := picked
    refine ⟨found, ?_, ?_⟩
    · rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (unselected pair member)]
      exact read
    · cases found <;> exact tagRead

section ByteComparisons

attribute [local instance high] CertiLean.EmitC.Utf8.FVarId.bytesBEq

/-- `scalarResetPending fuel x code`: `resetPending fuel x code` past the scalar field reads
`let y := sproj[n, k] z`: the positions `i` of the field reads `let y := x.i` at the head of `code`,
in order, then the positions that the `isShared` switch after the join declaration that ends the
prefix releases. An oracle for `checkScalarReset`, whose result is checked. -/
def scalarResetPending (fuel : Nat) (x : FVarId) : Code .impure → List Nat
  | .let declaration next =>
      match declaration.value with
      | .oproj index objectId =>
          if objectId == x then index :: scalarResetPending fuel x next else []
      | .sproj _ _ _ => scalarResetPending fuel x next
      | _ => []
  | code => resetPending fuel x code

/-- The check of the field reads of the reset local `x` before its reset block, after the reads of
`masked` at `indices`, with the positions `pending` not read and the layouts `shapes` of the locals
read, as `checkResetPrefix` at `resetCalls` past scalar field reads: each `let y := x.i` of object
type reads the head `i` of `pending`, and its layouts are those of the position `i` of the field
layouts `fields` of `x` (`readShapes`); each `let y := sproj[n, k] z` has a result type with a
scalar field type `fieldType` (`scalarFieldTypeOf?`), an offset `k` that is a multiple of the width
of `fieldType` and `8 * n + k < 2 ^ 32`; each `y` is none of `masked ++ x :: owned` and of the
locals of `shapes`; and the block passes `checkResetBlock` at `resetCalls` or, when
`resetCalls = true`, `checkResetNested` or `checkResetHolderWith … true` at `shapes` (whose holder
reads may also read scalar fields), when `arms = true`, `checkResetArmsBlock`, or
`checkResetChainWith … true` at `shapes` (a chain of reset blocks nested at any depth whose holders
may read scalar fields). -/
def checkScalarResetPrefixWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool)
    (budget fuel : Nat) (x : FVarId) (owned : List FVarId)
    (fields : Option (List (Nat × List ConstructorLayout))) :
    List (FVarId × List ConstructorLayout) → List FVarId → List Nat → List Nat → Code .impure →
      (arms : Bool := false) → Bool
  | shapes, masked, indices, pending, .let declaration next, arms =>
      (masked ++ x :: owned).all (· != declaration.fvarId) &&
        (shapes.map Prod.fst).all (· != declaration.fvarId) &&
        match declaration.value with
        | .sproj wordIndex offset _ =>
            match scalarFieldTypeOf? declaration.type with
            | some fieldType =>
                offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) == 0 &&
                  decide (8 * wordIndex + offset < UInt32.size) &&
                  checkScalarResetPrefixWith context call resetCalls budget fuel x owned fields
                    shapes masked indices pending next arms
            | none => false
        | .oproj read objectId =>
            match pending with
            | index :: pending =>
                objectId == x && read == index && Direct.isObjectType declaration.type &&
                  checkScalarResetPrefixWith context call resetCalls budget fuel x owned fields
                    (readShapes fields index declaration.fvarId shapes)
                    (declaration.fvarId :: masked) (index :: indices) pending next arms
            | [] => false
        | _ => false
  | shapes, masked, indices, pending, .jp decl next, arms =>
      checkResetBlock context call resetCalls budget fuel x owned masked indices pending decl
          next ||
        (resetCalls &&
          (checkResetNested context call budget fuel x owned masked indices pending shapes decl
              next ||
            checkResetHolderWith context call true budget fuel x owned masked indices pending
              shapes decl next ||
            arms &&
              checkResetArmsBlock context call budget fuel x owned masked indices pending decl
                next ||
            checkResetChainWith context call true budget fuel x owned masked indices pending
              shapes decl next))
  | _, _, _, _, _, _ => false

/-- `ownedShapes layoutsOf owned`: the locals of `owned` with known layouts, each with its layouts
(`layoutsOf`), in the order of `owned`. -/
def ownedShapes (layoutsOf : FVarId → Option (List ConstructorLayout)) (owned : List FVarId) :
    List (FVarId × List ConstructorLayout) :=
  owned.filterMap fun y => (layoutsOf y).map (y, ·)

/-- The locals of `ownedShapes layoutsOf owned` are locals of `owned`, for every layouts. -/
theorem mem_of_mem_ownedShapes {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {owned : List FVarId} {y : FVarId} (member : y ∈ (ownedShapes layoutsOf owned).map Prod.fst) :
    y ∈ owned := by
  obtain ⟨pair, inShapes, rfl⟩ := List.mem_map.mp member
  obtain ⟨z, inOwned, found⟩ := List.mem_filterMap.mp inShapes
  obtain ⟨layouts, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact inOwned

/-- The shapes `constructor layouts` of the values of the locals with known layouts (the field
`shapes` of `ScalarJoinsFact`) give `ResetFieldsShaped` of `ownedShapes layoutsOf owned`, for every
list of locals and state (`ResetFieldsShaped.of_shapes`). -/
theorem ResetFieldsShaped.of_owned {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {owned : List FVarId} {state : CertiLean.Runtime.State}
    (shapes : ∀ ⦃x : FVarId⦄ ⦃layouts : List ConstructorLayout⦄, layoutsOf x = some layouts →
      ∀ ⦃value : CertiLean.Runtime.Value⦄, state.read x = some value →
        ObjectShape.Holds state.heap (.constructor layouts) value) :
    ResetFieldsShaped (ownedShapes layoutsOf owned) state :=
  ResetFieldsShaped.of_shapes fun pair member _ read => by
    obtain ⟨y, _, found⟩ := List.mem_filterMap.mp member
    obtain ⟨layouts, layoutsEq, rfl⟩ := Option.map_eq_some_iff.mp found
    exact shapes layoutsEq read

/-- The check of the first field read `let y := x.i` of object type of an owned local `x` with
layouts `layoutsOf x = some layouts` to a local not in `owned`, whose layouts have the `count`
fields of the positions `i :: scalarResetPending fuel x next` (`fieldsSized`), before field reads,
scalar field reads and a reset block that pass `checkScalarResetPrefixWith`: the reset branch of
`checkCoveredJoinsWith` at `resetCalls`, past scalar field reads, at the field layouts
`fieldLayoutsOf x` of `x` and the layouts of `y` there (`readShapes`), after the layouts of the other
owned locals (`ownedShapes`), so that the holders of a chain of nested reset blocks read before the
block find theirs. -/
def checkScalarResetWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool)
    (budget : Nat) (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))) (owned : List FVarId)
    (selected : List (FVarId × CtorInfo)) (fuel : Nat) (declaration : LetDecl .impure)
    (next : Code .impure) (arms : Bool := false) : Bool :=
  match declaration.value with
  | .oproj index x =>
      match layoutsOf x with
      | some layouts =>
          let pending := scalarResetPending fuel x next
          owned.elem x && Direct.isObjectType declaration.type &&
            owned.all (· != declaration.fvarId) &&
            fieldsSized x layouts selected (pending.length + 1) &&
            (index :: pending).isPerm (List.range (pending.length + 1)) &&
            checkScalarResetPrefixWith context call resetCalls budget fuel x (owned.erase x)
              (fieldLayoutsOf x)
              (readShapes (fieldLayoutsOf x) index declaration.fvarId
                (ownedShapes layoutsOf (owned.erase x)))
              [declaration.fvarId] [index] pending next arms
      | none => false
  | _ => false

/-- The check of a first scalar field read `let y := sproj[n, k] x` of an owned local `x` with
layouts `layoutsOf x = some layouts`, whose layouts have the `count` object fields of the positions
`scalarResetPending fuel x next` (`fieldsSized`), to a local not in `owned`, before field reads,
scalar field reads and a reset block that pass `checkScalarResetPrefixWith` with no masked local:
the reset branch of `checkScalarResetWith` when the reset object is first read at a scalar field,
as Lean's structure update `{ r with a := s }` reads it when it keeps scalar fields and replaces
every object field it does not read; at the field layouts `fieldLayoutsOf x` of `x`. -/
def checkScalarResetScalarWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool)
    (budget : Nat) (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))) (owned : List FVarId)
    (selected : List (FVarId × CtorInfo)) (fuel : Nat) (declaration : LetDecl .impure)
    (next : Code .impure) (arms : Bool := false) : Bool :=
  match declaration.value with
  | .sproj wordIndex offset x =>
      match layoutsOf x, scalarFieldTypeOf? declaration.type with
      | some layouts, some fieldType =>
          let pending := scalarResetPending fuel x next
          owned.elem x && owned.all (· != declaration.fvarId) &&
            offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) == 0 &&
            decide (8 * wordIndex + offset < UInt32.size) &&
            fieldsSized x layouts selected pending.length &&
            pending.isPerm (List.range pending.length) &&
            checkScalarResetPrefixWith context call resetCalls budget fuel x (owned.erase x)
              (fieldLayoutsOf x) [] [] [] pending next arms
      | _, _ => false
  | _ => false

/-- Whether `checkScalarJoinsOn` passes over the `let` `declaration` to the body after it: a field
read `let y := x.i` of object type or a scalar unbox `let y := unbox x` at a type of
`ScalarUnbox.check` whose local `y` is of no object type (`scalarLocal`), where `y` is not in
`owned`, has no layouts (`layoutsOf y = none`) and is no discriminant of `selected`. The locals are
compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`). -/
def scalarJoinsFreshLet (context : Direct.Context)
    (layoutsOf : FVarId → Option (List ConstructorLayout)) (owned : List FVarId)
    (selected : List (FVarId × CtorInfo)) (declaration : LetDecl .impure) : Bool :=
  (match declaration.value with
    | .oproj _ _ => Direct.isObjectType declaration.type
    | .unbox _ => ScalarUnbox.check declaration.type && scalarLocal context declaration.fvarId
    | _ => false) &&
    owned.all (· != declaration.fvarId) && (layoutsOf declaration.fvarId).isNone &&
    selected.all (·.1 != declaration.fvarId)

/-- The check of a covered body after scalar field reads, linear in the reads, at the field layouts
`fieldLayoutsOf`: each `let y := sproj[n, k] x` has a result type with a scalar field type
`fieldType` (`scalarFieldTypeOf?`), an offset `k` that is a multiple of the width of `fieldType`,
`8 * n + k < 2 ^ 32`, and a local `y` of no object type (`scalarLocal`) that is not in `owned`, has
no layouts (`layoutsOf y = none`) and no field layouts (`fieldLayoutsOf y = none`) and is no
discriminant of `selected`; the body after the reads passes `checkCoveredJoinsWithDelete arms boxes` at
`resetCalls`, `whole = true` and `fieldLayoutsOf` (with the tagged box step of reset blocks at
`boxes = true`) or `checkScalarResetWith` at `fieldLayoutsOf`, or a scalar field read starts a reset
(`checkScalarResetScalarWith` at `fieldLayoutsOf`). A scalar field read of a scalar field type that
fails these checks is rejected. Another `let` that `checkCoveredJoinsWithDelete arms boxes` and
`checkScalarResetWith` reject may be a field read of object type or a scalar unbox to a fresh local
with no field layouts (`scalarJoinsFreshLet`) before a body that passes the check, as in a body that
unboxes a field and takes cases on it before the reads of a reset (`(p.1, !p.2)` on `Nat × Bool`).
When `resetCalls = true`, a field read `let y := x.i` of object type that these reject, to a local
not in `owned`, `selected` or the domain of `fieldLayoutsOf`, where `fieldLayoutsOf x` has layouts
at `i`, may come before a body that passes the check at the layouts `layoutsAtField layoutsOf
fieldLayoutsOf y x i`, so that a reset block of `y` later finds its layouts. When
`resetCalls = true`, an `inc x n` that `checkCoveredJoinsWithDelete arms boxes` rejects may be
nonpersistent with `n ≤ LEAN_RC_INC_MAX` and `n ≤ budget` before a body that passes the check within
`budget - n` with `n` more copies of `x` owned, so that the reads may go on after it.
The locals are compared by the UTF-8 bytes of their names (`Utf8.FVarId.bytesBEq`).
-/
def checkScalarJoinsOnAt (boxes : Bool) (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool)
    (budget : Nat) (shaped : List FVarId) (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout)))
    (owned : List FVarId) (selected : List (FVarId × CtorInfo)) (fuel : Nat) :
    Code .impure → (arms : Bool := false) → Bool
  | .let declaration next, arms =>
      match declaration.value, scalarFieldTypeOf? declaration.type with
      | .sproj wordIndex offset _, some fieldType =>
          offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) == 0 &&
            decide (8 * wordIndex + offset < UInt32.size) &&
            scalarLocal context declaration.fvarId &&
            owned.all (· != declaration.fvarId) &&
            (layoutsOf declaration.fvarId).isNone &&
            (fieldLayoutsOf declaration.fvarId).isNone &&
            selected.all (·.1 != declaration.fvarId) &&
            checkScalarJoinsOnAt boxes context call resetCalls budget shaped layoutsOf
              fieldLayoutsOf owned selected fuel next arms ||
          checkScalarResetScalarWith context call resetCalls budget layoutsOf fieldLayoutsOf owned
            selected fuel declaration next arms
      | _, _ =>
          checkCoveredJoinsWithDelete arms boxes context call resetCalls true budget shaped layoutsOf
              fieldLayoutsOf owned selected fuel (.let declaration next) ||
            checkScalarResetWith context call resetCalls budget layoutsOf fieldLayoutsOf owned
              selected fuel declaration next arms ||
            scalarJoinsFreshLet context layoutsOf owned selected declaration &&
              (fieldLayoutsOf declaration.fvarId).isNone &&
              checkScalarJoinsOnAt boxes context call resetCalls budget shaped layoutsOf
                fieldLayoutsOf owned selected fuel next arms ||
            resetCalls &&
              (match declaration.value with
                | .oproj index x =>
                    Direct.isObjectType declaration.type &&
                      owned.all (· != declaration.fvarId) &&
                      selected.all (·.1 != declaration.fvarId) &&
                      (fieldLayoutsOf declaration.fvarId).isNone &&
                      ((fieldLayoutsOf x).bind (·.lookup index)).isSome &&
                      checkScalarJoinsOnAt boxes context call resetCalls budget shaped
                        (layoutsAtField layoutsOf fieldLayoutsOf declaration.fvarId x index)
                        fieldLayoutsOf owned selected fuel next arms
                | _ => false)
  | .inc x count check persistent next, arms =>
      checkCoveredJoinsWithDelete arms boxes context call resetCalls true budget shaped layoutsOf
          fieldLayoutsOf owned selected fuel (.inc x count check persistent next) ||
        resetCalls && !persistent && decide (count ≤ 0x10000) && decide (count ≤ budget) &&
          checkScalarJoinsOnAt boxes context call resetCalls (budget - count) shaped layoutsOf
            fieldLayoutsOf (List.replicate count x ++ owned) selected fuel next arms
  | code, arms =>
      checkCoveredJoinsWithDelete arms boxes context call resetCalls true budget shaped layoutsOf
        fieldLayoutsOf owned selected fuel code

/-- `checkScalarJoinsOn`: `checkScalarJoinsOnAt` with no tagged box step (`boxes = false`). -/
def checkScalarJoinsOn (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool)
    (budget : Nat) (shaped : List FVarId) (layoutsOf : FVarId → Option (List ConstructorLayout))
    (fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout)))
    (owned : List FVarId) (selected : List (FVarId × CtorInfo)) (fuel : Nat) :
    Code .impure → (arms : Bool := false) → Bool :=
  fun code arms =>
    checkScalarJoinsOnAt false context call resetCalls budget shaped layoutsOf fieldLayoutsOf owned
      selected fuel code arms

/-- `checkScalarJoinsWith context call resetCalls`: `checkScalarJoinsOn` with no field layouts. -/
abbrev checkScalarJoinsWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool)
    (budget : Nat) (shaped : List FVarId) (layoutsOf : FVarId → Option (List ConstructorLayout)) :
    List FVarId → List (FVarId × CtorInfo) → Nat → Code .impure → (arms : Bool := false) → Bool :=
  fun owned selected fuel code arms =>
    checkScalarJoinsOn context call resetCalls budget shaped layoutsOf (fun _ => none) owned
      selected fuel code arms

/-- `checkScalarResetPrefixWith` at `resetCalls = false`: the reset block holds no step of
`resetHeldSteps`. -/
def checkScalarResetPrefix (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget fuel : Nat) (x : FVarId) (owned : List FVarId) :
    List FVarId → List Nat → List Nat → Code .impure → Bool :=
  fun masked indices pending code =>
    checkScalarResetPrefixWith context call false budget fuel x owned none [] masked indices pending
      code

/-- `checkScalarResetWith` at `resetCalls = false`: the reset block holds no step of
`resetHeldSteps`. -/
def checkScalarReset (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget : Nat) (layoutsOf : FVarId → Option (List ConstructorLayout)) (owned : List FVarId)
    (selected : List (FVarId × CtorInfo)) (fuel : Nat) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  checkScalarResetWith context call false budget layoutsOf (fun _ => none) owned selected fuel
    declaration next

/-- `checkScalarJoinsWith` at `resetCalls = false`: the reset blocks of the body hold no step of
`resetHeldSteps`. -/
def checkScalarJoins (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget : Nat) (shaped : List FVarId) (layoutsOf : FVarId → Option (List ConstructorLayout))
    (owned : List FVarId) (selected : List (FVarId × CtorInfo)) (fuel : Nat) :
    Code .impure → Bool :=
  fun code =>
    checkScalarJoinsWith context call false budget shaped layoutsOf owned selected fuel code

/-- Writing a local `written` that is not in `owned`, has no layouts and is no discriminant of
`selected` by the byte comparison keeps `ScalarJoinsFact` when the written state meets
`ObjectsTagged` (`ScalarJoinsFact.write`), for every value and state. -/
theorem ScalarJoinsFact.write_checked {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)} {selected : List (FVarId × CtorInfo)}
    {source : CertiLean.Runtime.State} {written : FVarId} {value : CertiLean.Runtime.Value}
    (held : ScalarJoinsFact context primitives frame owned layoutsOf selected source)
    (freshChecked : (owned.all fun other => other != written) = true)
    (unshapedChecked : (layoutsOf written).isNone = true)
    (unselectedChecked : (selected.all fun pair => pair.1 != written) = true)
    (tagged : ObjectsTagged context (source.write written value)) :
    ScalarJoinsFact context primitives frame owned layoutsOf selected
      (source.write written value) := by
  refine held.write (names_ne_of_all freshChecked) ?_ ?_ tagged
  · intro x _ known same
    have same : x = written := congrArg FVarId.mk same
    rw [same, Option.isNone_iff_eq_none.mp unshapedChecked] at known
    cases known
  · exact fun pair member => name_ne_of_bne (List.all_eq_true.mp unselectedChecked pair member)

/-! The soundness theorem below takes the premises of `checkCoveredBody_sound`. -/

section Sound

variable
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value}
    {call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (lets :
      projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection ∧
        Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program ∧
        program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites ∧
        CertiLean.Runtime.BoxingRefinement primitives ∧
        Nonempty
          (Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (literals :
      (∃ functionDeclaration : Decl .impure, directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        ScalarSetRuntimeLayer.Includes runtime program ∧
        Nonempty (ScalarSetters program runtimeHeader) ∧ primitives.byteOrder = .little)
    (calls : CoveredCallsChecked directContext caller signatures call) (finalHeadroom : Nat)

include includes decrementRefinement incrementHeader decrementHeader lets literals constructors
    calls

/-- Field reads, scalar field reads and a reset block that pass
`checkScalarResetPrefixWith … resetCalls … fields shapes`, at the premises of
`checkCoveredBody_sound`, are `CoveredScalarJoinsReadyWith … resetCalls` from
`finalHeadroom + budget` to `finalHeadroom` at every fact that gives the covered fact of
`x :: owned`, the positions `ResetPositions x released masked indices` with the positions `pending`
of `released`, no unboxed scalar in an object local of `masked ++ owned`, the layouts
`ResetFieldsShaped shapes` and the field shapes `fields` of the value of `x`: each field read is
the constructor `projection`, whose premise `factWrite` is `ResetPositions.write_entry` and
`ResetFieldsShaped.write_read`; each scalar field read is the constructor `scalarProjection` at the
same five facts (`OwnedLocalsCovered.write`, `ResetPositions.write`,
`ObjectLocalsBoxed.write_fresh`, `ResetFieldsShaped.write`, as its local is fresh); and the block
is `checkResetBlock_sound` or `checkResetNested_sound` under the constructor `joins`, the
`scalar = true` half of `checkResetHolderWith_sound` (the constructor `resetHolderLiterals`), at
the premise `deleteHeader` (the runtime header declares `lean_del_object`, needed only at
`arms = true`), `checkResetArmsBlock_sound` under the constructor `joins`, or the `scalar = true`
half of `checkResetChainWith_sound` (the constructor `resetNestedChain`); for every final
headroom, frame and fact. -/
theorem checkScalarResetPrefixWith_sound {resetCalls arms : Bool} {budget fuel : Nat} {x : FVarId}
    {owned : List FVarId} {fields : Option (List (Nat × List ConstructorLayout))}
    (deleteHeader :
      arms = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)) :
    ∀ {shapes : List (FVarId × List ConstructorLayout)} {masked : List FVarId}
      {indices pending : List Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop} {released : List (FVarId × Nat)},
      released.map Prod.snd = pending →
      (∀ state, fact state → CoveredFact frame (x :: owned) state ∧
        ResetPositions x released masked indices state ∧
        ObjectLocalsBoxed directContext (masked ++ owned) state ∧
        ResetFieldsShaped shapes state ∧
        ∀ positions, fields = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
          state.read x = some value → ObjectShape.Holds state.heap (.fields positions) value) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkScalarResetPrefixWith directContext call resetCalls budget fuel x owned fields shapes
        masked indices pending code arms = true →
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code
  | shapes, masked, indices, pending, .let declaration next, fact, released, names, implies,
      ready, checked => by
      simp only [checkScalarResetPrefixWith, Bool.and_eq_true] at checked
      obtain ⟨⟨freshChecked, shapesFresh⟩, checked⟩ := checked
      have fresh := names_ne_of_all freshChecked
      have xName : x.name ≠ declaration.fvarId.name :=
        fresh x (List.mem_append_right _ List.mem_cons_self)
      split at checked
      · rename_i wordIndex offset objectId valueShape
        split at checked
        · rename_i fieldType found
          simp only [Bool.and_eq_true, beq_iff_eq] at checked
          obtain ⟨⟨aligned, fit⟩, nextChecked⟩ := checked
          refine .scalarProjection valueShape (scalarFieldTypeOf?_sound found) aligned
            (of_decide_eq_true fit) (nextFact := fun state =>
              CoveredFact frame (x :: owned) state ∧ ResetPositions x released masked indices state ∧
                ObjectLocalsBoxed directContext (masked ++ owned) state ∧
                ResetFieldsShaped shapes state ∧
                ∀ positions, fields = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
                  state.read x = some value →
                    ObjectShape.Holds state.heap (.fields positions) value) ?_
            (checkScalarResetPrefixWith_sound deleteHeader names (fun _ held => held)
              ready.letDecl_next
              nextChecked)
          intro source value held _
          obtain ⟨covered, positions, boxed, shaped, fieldsHeld⟩ := implies source held
          refine ⟨⟨covered.1.write fun other member => fresh other (List.mem_append_right _ member),
              covered.2.1.write _ _, covered.2.2.write _ _⟩,
            positions.write xName (fun other member => fresh other (List.mem_append_left _ member)),
            boxed.write_fresh (fun other member => fresh other ?_),
            shaped.write (names_ne_of_all shapesFresh),
            fun positions same _ xRead => fieldsHeld positions same (by
              rwa [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ xName] at xRead)⟩
          rcases List.mem_append.mp member with inMasked | inOwned
          · exact List.mem_append_left _ inMasked
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ inOwned)
        · cases checked
      · rename_i read objectId valueShape
        cases pending with
        | nil => cases checked
        | cons index pending =>
          simp only [Bool.and_eq_true, beq_iff_eq] at checked
          obtain ⟨⟨⟨sameObject, sameIndex⟩, objectType⟩, nextChecked⟩ := checked
          cases released with
          | nil => cases names
          | cons pair released =>
            obtain ⟨pendingName, pairIndex⟩ := pair
            simp only [List.map_cons, List.cons.injEq] at names
            obtain ⟨same, names⟩ := names
            rw [same] at implies
            rw [sameObject, sameIndex] at valueShape
            refine .projection valueShape objectType ?_
              (checkScalarResetPrefixWith_sound deleteHeader
                (fact := fun state => CoveredFact frame (x :: owned) state ∧
                  ResetPositions x released (declaration.fvarId :: masked) (index :: indices)
                    state ∧
                  ObjectLocalsBoxed directContext ((declaration.fvarId :: masked) ++ owned) state ∧
                  ResetFieldsShaped (readShapes fields index declaration.fvarId shapes) state ∧
                  ∀ positions, fields = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
                    state.read x = some value →
                      ObjectShape.Holds state.heap (.fields positions) value)
                names (fun _ held => held) ready.letDecl_next nextChecked)
            intro source object result held read projection
            obtain ⟨covered, positions, boxed, shaped, fieldsHeld⟩ := implies source held
            have entry := ResetPositions.write_entry ⟨covered, positions, boxed⟩ fresh read
              projection
            exact ⟨entry.1, entry.2.1, entry.2.2,
              shaped.write_read (names_ne_of_all shapesFresh)
                (fun positions same => fieldsHeld positions same read) projection,
              fun positions same _ xRead => fieldsHeld positions same (by
                rwa [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ xName] at xRead)⟩
      · cases checked
  | _, _, _, _, .jp decl next, _, _, names, implies, ready, checked => by
      simp only [checkScalarResetPrefixWith, Bool.or_eq_true, Bool.and_eq_true] at checked
      rcases checked with
        blockChecked | ⟨allowed, ((nestedChecked | holderChecked) | ⟨armsOn, armsChecked⟩) |
          chainChecked⟩
      · exact .joins (checkResetBlock_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom names
          (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1⟩) ready blockChecked)
      · subst allowed
        exact .joins (checkResetNested_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom names
          (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1, (implies state held).2.2.2.1⟩) ready nestedChecked)
      · subst allowed
        exact (checkResetHolderWith_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom names
          (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1, (implies state held).2.2.2.1⟩) ready holderChecked).2 rfl
      · subst allowed
        exact .joins (checkResetArmsBlock_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom (deleteHeader armsOn) names
          (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1⟩) ready armsChecked)
      · subst allowed
        exact (checkResetChainWith_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom names
          (fun state held => ⟨(implies state held).1, (implies state held).2.1,
            (implies state held).2.2.1, (implies state held).2.2.2.1⟩) ready chainChecked).2 rfl
  | _, _, _, _, .jmp _ _, _, _, _, _, _, checked | _, _, _, _, .cases _, _, _, _, _, _, checked
  | _, _, _, _, .return _, _, _, _, _, _, checked
  | _, _, _, _, .unreach _, _, _, _, _, _, checked
  | _, _, _, _, .oset _ _ _ _, _, _, _, _, _, checked
  | _, _, _, _, .uset _ _ _ _, _, _, _, _, _, checked
  | _, _, _, _, .sset _ _ _ _ _ _, _, _, _, _, _, checked
  | _, _, _, _, .setTag _ _ _, _, _, _, _, _, checked
  | _, _, _, _, .inc _ _ _ _ _, _, _, _, _, _, checked
  | _, _, _, _, .dec _ _ _ _ _ _, _, _, _, _, _, checked
  | _, _, _, _, .del _ _, _, _, _, _, _, checked => by simp [checkScalarResetPrefixWith] at checked

/-- A first field read before field reads, scalar field reads and a reset block that pass
`checkScalarResetWith … resetCalls`, at the premises of `checkCoveredBody_sound`, is
`CoveredScalarJoinsReadyWith … resetCalls` from
`finalHeadroom + budget` to `finalHeadroom` at every fact that gives `ScalarJoinsFact` of `owned`,
`layoutsOf` and `selected` and `FieldShapes fieldLayoutsOf`: the constructor `projection`, whose
premise `factWrite` is `ResetPositions.write_first` (as in `CoveredJoinsReady.of_check`) and
`ResetFieldsShaped.write_read` at the field layouts of `x`, before
`checkScalarResetPrefixWith_sound`; for every final headroom, frame and fact. The premise
`deleteHeader`, that the runtime header declares `lean_del_object`, binds only at
`arms = true`. -/
theorem checkScalarResetWith_sound
    {resetCalls arms : Bool} {budget : Nat} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)} {fuel : Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    {fact : CertiLean.Runtime.State → Prop}
    (deleteHeader :
      arms = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (implies : ∀ state, fact state →
      ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
        FieldShapes fieldLayoutsOf state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.let declaration next))
    (checked :
      checkScalarResetWith directContext call resetCalls budget layoutsOf fieldLayoutsOf owned
        selected fuel declaration next arms = true) :
    CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
      (.let declaration next) := by
  unfold checkScalarResetWith at checked
  split at checked
  · rename_i index x valueShape
    split at checked
    · rename_i layouts layoutsEq
      simp only [Bool.and_eq_true, and_assoc] at checked
      obtain ⟨ownedX, objectType, freshChecked, sizedChecked, positionsChecked,
        prefixChecked⟩ := checked
      have member : x ∈ owned := by simpa using ownedX
      have names :
          ((scalarResetPending fuel x next).map fun index => (x, index)).map Prod.snd =
            scalarResetPending fuel x next := by
        simp [List.map_map, Function.comp_def]
      have xName : x.name ≠ declaration.fvarId.name :=
        names_ne_of_all freshChecked x member
      refine .projection valueShape objectType ?_
        (checkScalarResetPrefixWith_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom deleteHeader
          (fact := fun state => CoveredFact frame (x :: owned.erase x) state ∧
            ResetPositions x ((scalarResetPending fuel x next).map fun index => (x, index))
              [declaration.fvarId] [index] state ∧
            ObjectLocalsBoxed directContext ([declaration.fvarId] ++ owned.erase x) state ∧
            ResetFieldsShaped (readShapes (fieldLayoutsOf x) index declaration.fvarId
              (ownedShapes layoutsOf (owned.erase x))) state ∧
            ∀ positions, fieldLayoutsOf x = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
              state.read x = some value → ObjectShape.Holds state.heap (.fields positions) value)
          names (fun _ held => held) ready.letDecl_next prefixChecked)
      intro source object result held read projection
      have joins := (implies source held).1
      have fields := (implies source held).2
      have first := ResetPositions.write_first (pending := x)
        (pairs := (scalarResetPending fuel x next).map fun index => (x, index))
        ⟨joins.covered.1.perm (List.perm_cons_erase member), joins.covered.2.1,
          joins.covered.2.2⟩
        joins.tagged.objectLocalsBoxed
        (fun _ xRead => joins.shapes layoutsEq xRead)
        (fieldsSized_sound sizedChecked joins.chosen)
        (by simpa [List.map_map, Function.comp_def] using List.isPerm_iff.mp positionsChecked)
        (fun other inList => names_ne_of_all freshChecked other (by
          rcases List.mem_cons.mp inList with same | inErased
          · rw [same]
            exact member
          · exact List.mem_of_mem_erase inErased))
        read projection
      exact ⟨first.1, first.2.1, first.2.2,
        ResetFieldsShaped.write_read (ResetFieldsShaped.of_owned joins.shapes)
          (fun other inList => names_ne_of_all freshChecked other
            (List.mem_of_mem_erase (mem_of_mem_ownedShapes inList)))
          (fun _ same => fields same read) projection,
        fun _ same _ xRead => fields same (by
          rwa [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ xName] at xRead)⟩
    · cases checked
  · cases checked

/-- A first scalar field read before field reads, scalar field reads and a reset block that pass
`checkScalarResetScalarWith … resetCalls`, at the premises of `checkCoveredBody_sound`, is
`CoveredScalarJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at
every fact that gives `ScalarJoinsFact` of `owned`, `layoutsOf` and `selected` and
`FieldShapes fieldLayoutsOf`: the constructor `scalarProjection`, whose premise `factWrite` gives the entry fact of the reset block with no
masked local (`ResetPositions.of_layout` at the object that the read finds, then
`ResetPositions.write`), before `checkScalarResetPrefixWith_sound`; for every final headroom,
frame and fact. The premise `deleteHeader`, that the runtime
header declares `lean_del_object`, binds only at `arms = true`. -/
theorem checkScalarResetScalarWith_sound
    {resetCalls arms : Bool} {budget : Nat} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)} {fuel : Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    {fact : CertiLean.Runtime.State → Prop}
    (deleteHeader :
      arms = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (implies : ∀ state, fact state →
      ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
        FieldShapes fieldLayoutsOf state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.let declaration next))
    (checked :
      checkScalarResetScalarWith directContext call resetCalls budget layoutsOf fieldLayoutsOf
        owned selected fuel declaration next arms = true) :
    CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
      (.let declaration next) := by
  unfold checkScalarResetScalarWith at checked
  split at checked
  · rename_i wordIndex offset x valueShape
    split at checked
    · rename_i layouts fieldType layoutsEq found
      simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at checked
      obtain ⟨ownedX, freshChecked, aligned, fit, sizedChecked, positionsChecked,
        prefixChecked⟩ := checked
      have member : x ∈ owned := by simpa using ownedX
      have fresh : ∀ other ∈ x :: owned.erase x, other.name ≠ declaration.fvarId.name :=
        fun other inList => names_ne_of_all freshChecked other (by
          rcases List.mem_cons.mp inList with same | inErased
          · rw [same]
            exact member
          · exact List.mem_of_mem_erase inErased)
      have names :
          ((scalarResetPending fuel x next).map fun index => (x, index)).map Prod.snd =
            scalarResetPending fuel x next := by
        simp [List.map_map, Function.comp_def]
      refine .scalarProjection valueShape (scalarFieldTypeOf?_sound found) aligned
        (of_decide_eq_true fit)
        (nextFact := fun state => CoveredFact frame (x :: owned.erase x) state ∧
          ResetPositions x ((scalarResetPending fuel x next).map fun index => (x, index)) [] []
            state ∧
          ObjectLocalsBoxed directContext ([] ++ owned.erase x) state ∧
          ∀ positions, fieldLayoutsOf x = some positions → ∀ ⦃value : CertiLean.Runtime.Value⦄,
            state.read x = some value → ObjectShape.Holds state.heap (.fields positions) value) ?_
        (checkScalarResetPrefixWith_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom deleteHeader
          names (fun _ held => ⟨held.1, held.2.1, held.2.2.1, by simp [ResetFieldsShaped],
            held.2.2.2⟩)
          ready.letDecl_next prefixChecked)
      intro source value held evaluated
      have joins := (implies source held).1
      have fields := (implies source held).2
      rw [valueShape] at evaluated
      obtain ⟨object, xRead, projection⟩ :=
        (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mp evaluated
      have heapOf : ∀ {wordIndex offset : Nat} {type : Expr} {object : CertiLean.Runtime.Value}
          {state later : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          CertiLean.Runtime.ScalarProjection primitives.byteOrder wordIndex offset type object
            state later result → ∃ cell, object = .heap cell := by
        intro _ _ _ _ _ _ _ projected
        cases projected
        exact ⟨_, rfl⟩
      obtain ⟨cell, rfl⟩ := heapOf projection
      have positions : ResetPositions x
          ((scalarResetPending fuel x next).map fun index => (x, index)) [] [] source := by
        cases joins.shapes layoutsEq xRead with
        | constructorHeap _ _ cellObject cellLookup layout layoutMember matched =>
          refine ResetPositions.of_layout xRead cellLookup matched ?_
          rw [fieldsSized_sound sizedChecked joins.chosen _ cellObject xRead cellLookup layout
            layoutMember matched]
          simpa [List.map_map, Function.comp_def] using List.isPerm_iff.mp positionsChecked
      have covered : CoveredFact frame (x :: owned.erase x) source :=
        ⟨joins.covered.1.perm (List.perm_cons_erase member), joins.covered.2.1,
          joins.covered.2.2⟩
      exact ⟨⟨covered.1.write fresh, covered.2.1.write _ _, covered.2.2.write _ _⟩,
        positions.write (fresh x List.mem_cons_self) (fun _ none => nomatch none),
        (joins.tagged.objectLocalsBoxed (owned := [] ++ owned.erase x)).write_fresh
          (fun other inList => fresh other (List.mem_cons_of_mem _ (by simpa using inList))),
        fun _ same _ xRead => fields same (by
          rwa [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _
            (fresh x List.mem_cons_self)] at xRead)⟩
    · cases checked
  · cases checked

/-- **Soundness of `checkScalarJoinsOnAt`, for all programs.** At the premises of
`checkCoveredBody_sound`, a body that passes
`checkScalarJoinsOnAt boxes … resetCalls … fieldLayoutsOf` is
`CoveredScalarJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at
every fact that gives `ScalarJoinsFact` of `owned`, `layoutsOf` and `selected` and
`FieldShapes fieldLayoutsOf`: each scalar field read is the constructor `scalarProjection`, whose
premise `factWrite` is `ScalarJoinsFact.write` at `ObjectsTagged.write_scalarLocal` and
`FieldShapes.write`, each `let` of `scalarJoinsFreshLet` is the constructor `projection` (at
`ObjectsTagged.write_projection`) or `unbox` (at `ObjectsTagged.write_scalarLocal` and the boxing
refinement of `lets`), with `FieldShapes.write`, a field read at the layouts of a claimed field is
the constructor `projection` at `ScalarJoinsFact.write_field` and `FieldShapes.write`, and the
body after the reads is
`CoveredJoinsReady.of_checkOnAt`, `checkScalarResetWith_sound` or
`checkScalarResetScalarWith_sound`, and a nonpersistent `inc` that the covered check rejects is
the constructor `increment`, whose `transport` is `ScalarJoinsFact.increment` and
`FieldShapes.shapeStep`; for every final headroom, frame and fact. The premise
`deleteHeader`, that the runtime header declares `lean_del_object`, binds only at `arms = true`,
and the box facts `boxFacts` only at `boxes = true`. -/
theorem checkScalarJoinsOnAt_sound
    {boxes resetCalls arms : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)} {fuel : Nat}
    (deleteHeader :
      arms = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    (boxFacts : boxes = true → TaggedBoxFacts runtime runtimeHeader primitives) :
    ∀ {code : Code .impure} {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state →
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
          FieldShapes fieldLayoutsOf state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkScalarJoinsOnAt boxes directContext call resetCalls budget shaped layoutsOf
        fieldLayoutsOf owned selected fuel code arms = true →
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code
  | .let declaration next, fact, implies, ready, checked => by
      simp only [checkScalarJoinsOnAt] at checked
      split at checked
      · rename_i wordIndex offset objectId fieldType valueShape found
        rcases Bool.or_eq_true _ _ ▸ checked with checked | resetChecked
        case inr =>
          exact checkScalarResetScalarWith_sound includes decrementRefinement incrementHeader
            decrementHeader lets literals constructors calls finalHeadroom deleteHeader implies
            ready resetChecked
        simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at checked
        obtain ⟨aligned, fit, scalarChecked, freshChecked, unshapedChecked, unfieldedChecked,
          unselectedChecked, nextChecked⟩ := checked
        refine .scalarProjection valueShape (scalarFieldTypeOf?_sound found) aligned
          (of_decide_eq_true fit) (nextFact := fun state =>
            ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
              FieldShapes fieldLayoutsOf state) ?_
          (checkScalarJoinsOnAt_sound deleteHeader boxFacts (fun _ held => held) ready.letDecl_next
            nextChecked)
        intro source value held _
        exact ⟨(implies source held).1.write_checked freshChecked unshapedChecked unselectedChecked
          ((implies source held).1.tagged.write_scalarLocal (scalarLocal_sound scalarChecked)),
          (implies source held).2.write (Option.isNone_iff_eq_none.mp unfieldedChecked)⟩
      · rcases Bool.or_eq_true _ _ ▸ checked with checked | fieldChecked
        case inr =>
          simp only [Bool.and_eq_true] at fieldChecked
          obtain ⟨-, fieldChecked⟩ := fieldChecked
          split at fieldChecked
          · rename_i index x valueShape
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at fieldChecked
            obtain ⟨⟨⟨⟨⟨objectType, fresh⟩, unselected⟩, unclaimed⟩, -⟩, nextChecked⟩ :=
              fieldChecked
            exact .projection valueShape objectType
              (fun held read projection =>
                ⟨(implies _ held).1.write_field (implies _ held).2 (names_ne_of_all fresh)
                  (fun pair member => name_ne_of_bne (List.all_eq_true.mp unselected pair member))
                  read projection, (implies _ held).2.write unclaimed⟩)
              (checkScalarJoinsOnAt_sound deleteHeader boxFacts
                (layoutsOf := layoutsAtField layoutsOf fieldLayoutsOf declaration.fvarId x index)
                (fun _ held => held) ready.letDecl_next nextChecked)
          · cases fieldChecked
        rcases Bool.or_eq_true _ _ ▸ checked with checked | freshChecked
        case inr =>
          simp only [scalarJoinsFreshLet, Bool.and_eq_true] at freshChecked
          obtain ⟨⟨⟨⟨⟨stepChecked, ownedChecked⟩, unshapedChecked⟩, unselectedChecked⟩,
            unfieldedChecked⟩, nextChecked⟩ := freshChecked
          have nextReady :=
            checkScalarJoinsOnAt_sound deleteHeader boxFacts (fact := fun state =>
                ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
                  FieldShapes fieldLayoutsOf state)
              (fun _ held => held) ready.letDecl_next nextChecked
          split at stepChecked
          · rename_i index objectId valueShape
            refine .projection valueShape stepChecked (fun held _ projection => ?_) nextReady
            exact ⟨(implies _ held).1.write_checked ownedChecked unshapedChecked unselectedChecked
              ((implies _ held).1.tagged.write_projection projection),
              (implies _ held).2.write (Option.isNone_iff_eq_none.mp unfieldedChecked)⟩
          · rename_i valueId valueShape
            simp only [Bool.and_eq_true] at stepChecked
            obtain ⟨_, _, ⟨scalar⟩⟩ := ScalarUnbox.nonempty_of_check stepChecked.1
            refine .unbox valueShape scalar lets.2.2.2.1 (fun held _ => ?_) nextReady
            exact ⟨(implies _ held).1.write_checked ownedChecked unshapedChecked unselectedChecked
              ((implies _ held).1.tagged.write_scalarLocal (scalarLocal_sound stepChecked.2)),
              (implies _ held).2.write (Option.isNone_iff_eq_none.mp unfieldedChecked)⟩
          · cases stepChecked
        rcases Bool.or_eq_true _ _ ▸ checked with joinsChecked | resetChecked
        · exact .joins (CoveredJoinsReady.of_checkWithDelete includes decrementRefinement incrementHeader
            decrementHeader lets literals constructors calls finalHeadroom deleteHeader boxFacts
            (whole := true)
            implies ready joinsChecked)
        · exact checkScalarResetWith_sound includes decrementRefinement incrementHeader
            decrementHeader lets literals constructors calls finalHeadroom deleteHeader implies
            ready resetChecked
  | .inc x count check persistent next, fact, implies, ready, checked => by
      simp only [checkScalarJoinsOnAt] at checked
      rcases Bool.or_eq_true _ _ ▸ checked with joinsChecked | incChecked
      · exact .joins (CoveredJoinsReady.of_checkWithDelete includes decrementRefinement
          incrementHeader decrementHeader lets literals constructors calls finalHeadroom
          deleteHeader boxFacts (whole := true) implies ready joinsChecked)
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at incChecked
      obtain ⟨⟨⟨⟨allowed, notPersistent⟩, small⟩, room⟩, nextChecked⟩ := incChecked
      subst notPersistent
      have headroom : finalHeadroom + budget = finalHeadroom + (budget - count) + count := by
        omega
      rw [headroom]
      exact .increment allowed small
        (fun held read step fits => ⟨(implies _ held).1.increment read step fits,
          (implies _ held).2.shapeStep (ShapeStep.increment step)⟩)
        (checkScalarJoinsOnAt_sound deleteHeader boxFacts (fun _ held => held)
          (by cases ready; assumption) nextChecked)
  | .jp _ _, _, implies, ready, checked | .jmp _ _, _, implies, ready, checked
  | .cases _, _, implies, ready, checked | .return _, _, implies, ready, checked
  | .unreach _, _, implies, ready, checked | .oset _ _ _ _, _, implies, ready, checked
  | .uset _ _ _ _, _, implies, ready, checked | .sset _ _ _ _ _ _, _, implies, ready, checked
  | .setTag _ _ _, _, implies, ready, checked
  | .dec _ _ _ _ _ _, _, implies, ready, checked | .del _ _, _, implies, ready, checked =>
      .joins (CoveredJoinsReady.of_checkWithDelete includes decrementRefinement incrementHeader
        decrementHeader lets literals constructors calls finalHeadroom deleteHeader boxFacts
          (whole := true)
        implies ready checked)

/-- **Soundness of `checkScalarJoinsOn`, for all programs.** `checkScalarJoinsOnAt_sound` with no
tagged box step (`boxes = false`). -/
theorem checkScalarJoinsOn_sound
    {resetCalls arms : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {fieldLayoutsOf : FVarId → Option (List (Nat × List ConstructorLayout))}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)} {fuel : Nat}
    (deleteHeader :
      arms = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)) :
    ∀ {code : Code .impure} {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state →
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state ∧
          FieldShapes fieldLayoutsOf state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkScalarJoinsOn directContext call resetCalls budget shaped layoutsOf fieldLayoutsOf owned
        selected fuel code arms = true →
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code :=
  checkScalarJoinsOnAt_sound (boxes := false) includes decrementRefinement incrementHeader
    decrementHeader lets literals constructors calls finalHeadroom deleteHeader nofun

/-- **Soundness of `checkScalarJoinsWith`, for all programs.** At the premises of
`checkCoveredBody_sound`, a body that passes `checkScalarJoinsWith … resetCalls` is
`CoveredScalarJoinsReadyWith … resetCalls` from
`finalHeadroom + budget` to `finalHeadroom` at every fact that gives `ScalarJoinsFact` of `owned`,
`layoutsOf` and `selected`: `checkScalarJoinsOn_sound` with no field layouts, whose `FieldShapes`
holds at every state; for every final headroom, frame and fact. The premise `deleteHeader`, that
the runtime header declares `lean_del_object`, binds only at `arms = true`. -/
theorem checkScalarJoinsWith_sound
    {resetCalls arms : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)} {fuel : Nat}
    (deleteHeader :
      arms = true →
        Nonempty
          (DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader))
    {code : Code .impure} {fact : CertiLean.Runtime.State → Prop}
    (implies : ∀ state, fact state →
      ScalarJoinsFact directContext primitives frame owned layoutsOf selected state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType code)
    (checked :
      checkScalarJoinsWith directContext call resetCalls budget shaped layoutsOf owned selected fuel
        code arms = true) :
    CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
      code :=
  checkScalarJoinsOn_sound includes decrementRefinement incrementHeader decrementHeader lets
    literals constructors calls finalHeadroom deleteHeader
    (fun state held => ⟨implies state held, by intro _ _ claimed; cases claimed⟩) ready checked

/-- Field reads, scalar field reads and a reset block that pass `checkScalarResetPrefix`, at the
premises of `checkCoveredBody_sound`, are `CoveredScalarJoinsReady` from `finalHeadroom + budget`
to `finalHeadroom` at every fact that gives the covered fact of `x :: owned`, the positions
`ResetPositions x released masked indices` with the positions `pending` of `released`, and no
unboxed scalar in an object local of `masked ++ owned`: `checkScalarResetPrefixWith_sound` at
`resetCalls = false` and `CoveredScalarJoinsReady.ofWith`; for every final headroom, frame and
fact. -/
theorem checkScalarResetPrefix_sound {budget fuel : Nat} {x : FVarId} {owned : List FVarId} :
    ∀ {masked : List FVarId} {indices pending : List Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop} {released : List (FVarId × Nat)},
      released.map Prod.snd = pending →
      (∀ state, fact state → CoveredFact frame (x :: owned) state ∧
        ResetPositions x released masked indices state ∧
        ObjectLocalsBoxed directContext (masked ++ owned) state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkScalarResetPrefix directContext call budget fuel x owned masked indices pending code =
        true →
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom (finalHeadroom + budget) fact code :=
  fun names implies ready checked =>
    .ofWith (checkScalarResetPrefixWith_sound includes decrementRefinement incrementHeader
      decrementHeader lets literals constructors calls finalHeadroom (resetCalls := false)
      (arms := false) nofun
      names
      (fun state held => ⟨(implies state held).1, (implies state held).2.1,
        (implies state held).2.2, by simp [ResetFieldsShaped], by simp⟩) ready checked)

/-- A first field read before field reads, scalar field reads and a reset block that pass
`checkScalarReset`, at the premises of `checkCoveredBody_sound`, is `CoveredScalarJoinsReady` from
`finalHeadroom + budget` to `finalHeadroom` at every fact that gives `ScalarJoinsFact` of `owned`,
`layoutsOf` and `selected`: `checkScalarResetWith_sound` at `resetCalls = false` and
`CoveredScalarJoinsReady.ofWith`; for every final headroom, frame and fact. -/
theorem checkScalarReset_sound
    {budget : Nat} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)} {fuel : Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    {fact : CertiLean.Runtime.State → Prop}
    (implies : ∀ state, fact state →
      ScalarJoinsFact directContext primitives frame owned layoutsOf selected state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.let declaration next))
    (checked :
      checkScalarReset directContext call budget layoutsOf owned selected fuel declaration next =
        true) :
    CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom (finalHeadroom + budget) fact
      (.let declaration next) :=
  .ofWith (checkScalarResetWith_sound includes decrementRefinement incrementHeader decrementHeader
    lets literals constructors calls finalHeadroom (resetCalls := false) (arms := false)
    nofun
    (fun state held => ⟨implies state held, by intro _ _ claimed; cases claimed⟩) ready checked)

/-- **Soundness of `checkScalarJoins`, for all programs.** At the premises of
`checkCoveredBody_sound`, a body that passes `checkScalarJoins` is `CoveredScalarJoinsReady` from
`finalHeadroom + budget` to `finalHeadroom` at every fact that gives `ScalarJoinsFact` of `owned`,
`layoutsOf` and `selected`: `checkScalarJoinsWith_sound` at `resetCalls = false` and
`CoveredScalarJoinsReady.ofWith`; for every final headroom, frame and fact. -/
theorem checkScalarJoins_sound
    {budget : Nat} {shaped : List FVarId} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)} {fuel : Nat} :
    ∀ {code : Code .impure} {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state →
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkScalarJoins directContext call budget shaped layoutsOf owned selected fuel code =
        true →
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom (finalHeadroom + budget) fact code :=
  fun implies ready checked =>
    .ofWith (checkScalarJoinsWith_sound includes decrementRefinement incrementHeader
      decrementHeader lets literals constructors calls finalHeadroom (resetCalls := false)
      (arms := false) (shaped := shaped) nofun implies ready checked)

end Sound

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime

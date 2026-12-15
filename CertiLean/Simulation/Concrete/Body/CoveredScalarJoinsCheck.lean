/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Body.CoveredJoinsCheck
import CertiLean.Simulation.Concrete.Body.ScalarShapedValidate
import CertiLean.Simulation.Concrete.Heap.CoveredScalarJoins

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
* `checkScalarResetPrefixWith_sound`, `checkScalarResetWith_sound`: at the premises of
  `checkCoveredBody_sound`, such reads and a reset block are `CoveredScalarJoinsReadyWith` at
  `resetCalls`; `checkScalarResetPrefix_sound`, `checkScalarReset_sound` are the case
  `resetCalls = false` at `CoveredScalarJoinsReady`.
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
`masked` at `indices`, with the positions `pending` not read, as `checkResetPrefix` at
`resetCalls` past scalar field reads: each `let y := x.i` of object type reads the head `i`
of `pending`; each `let y := sproj[n, k] z` has a result type with a scalar field type `fieldType`
(`scalarFieldTypeOf?`), an offset `k` that is a multiple of the width of `fieldType` and
`8 * n + k < 2 ^ 32`; each `y` is none of `masked ++ x :: owned`; and the block passes
`checkResetBlock` at `resetCalls`. -/
def checkScalarResetPrefixWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool)
    (budget fuel : Nat) (x : FVarId) (owned : List FVarId) :
    List FVarId → List Nat → List Nat → Code .impure → Bool
  | masked, indices, pending, .let declaration next =>
      (masked ++ x :: owned).all (· != declaration.fvarId) &&
        match declaration.value with
        | .sproj wordIndex offset _ =>
            match scalarFieldTypeOf? declaration.type with
            | some fieldType =>
                offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) == 0 &&
                  decide (8 * wordIndex + offset < UInt32.size) &&
                  checkScalarResetPrefixWith context call resetCalls budget fuel x owned masked
                    indices pending next
            | none => false
        | .oproj read objectId =>
            match pending with
            | index :: pending =>
                objectId == x && read == index && Direct.isObjectType declaration.type &&
                  checkScalarResetPrefixWith context call resetCalls budget fuel x owned
                    (declaration.fvarId :: masked) (index :: indices) pending next
            | [] => false
        | _ => false
  | masked, indices, pending, .jp decl next =>
      checkResetBlock context call resetCalls budget fuel x owned masked indices pending decl next
  | _, _, _, _ => false

/-- The check of the first field read `let y := x.i` of object type of an owned local `x` with
layouts `layoutsOf x = some layouts` to a local not in `owned`, whose layouts have the `count`
fields of the positions `i :: scalarResetPending fuel x next` (`fieldsSized`), before field reads,
scalar field reads and a reset block that pass `checkScalarResetPrefixWith`: the reset branch of
`checkCoveredJoinsWith` at `resetCalls`, past scalar field reads. -/
def checkScalarResetWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool)
    (budget : Nat) (layoutsOf : FVarId → Option (List ConstructorLayout)) (owned : List FVarId)
    (selected : List (FVarId × CtorInfo)) (fuel : Nat) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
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
              [declaration.fvarId] [index] pending next
      | none => false
  | _ => false

/-- The check of a first scalar field read `let y := sproj[n, k] x` of an owned local `x` with
layouts `layoutsOf x = some layouts`, whose layouts have the `count` object fields of the positions
`scalarResetPending fuel x next` (`fieldsSized`), to a local not in `owned`, before field reads,
scalar field reads and a reset block that pass `checkScalarResetPrefixWith` with no masked local:
the reset branch of `checkScalarResetWith` when the reset object is first read at a scalar field,
as Lean's structure update `{ r with a := s }` reads it when it keeps scalar fields and replaces
every object field it does not read. -/
def checkScalarResetScalarWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool)
    (budget : Nat) (layoutsOf : FVarId → Option (List ConstructorLayout)) (owned : List FVarId)
    (selected : List (FVarId × CtorInfo)) (fuel : Nat) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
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
            checkScalarResetPrefixWith context call resetCalls budget fuel x (owned.erase x) [] []
              pending next
      | _, _ => false
  | _ => false

/-- The check of a covered body after scalar field reads, linear in the reads: each
`let y := sproj[n, k] x` has a result type with a scalar field type `fieldType`
(`scalarFieldTypeOf?`), an offset `k` that is a multiple of the width of `fieldType`,
`8 * n + k < 2 ^ 32`, and a local `y` of no object type (`scalarLocal`) that is not in `owned`, has
no layouts (`layoutsOf y = none`) and is no discriminant of `selected`; the body after the reads
passes `checkCoveredJoinsWith` at `resetCalls` or `checkScalarResetWith`, or a scalar field read
starts a reset (`checkScalarResetScalarWith`). A scalar field read of a scalar field type that
fails these checks is rejected. The locals are compared by the UTF-8 bytes of their names
(`Utf8.FVarId.bytesBEq`). -/
def checkScalarJoinsWith (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (resetCalls : Bool)
    (budget : Nat) (shaped : List FVarId) (layoutsOf : FVarId → Option (List ConstructorLayout))
    (owned : List FVarId) (selected : List (FVarId × CtorInfo)) (fuel : Nat) :
    Code .impure → Bool
  | .let declaration next =>
      match declaration.value, scalarFieldTypeOf? declaration.type with
      | .sproj wordIndex offset _, some fieldType =>
          offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) == 0 &&
            decide (8 * wordIndex + offset < UInt32.size) &&
            scalarLocal context declaration.fvarId &&
            owned.all (· != declaration.fvarId) &&
            (layoutsOf declaration.fvarId).isNone &&
            selected.all (·.1 != declaration.fvarId) &&
            checkScalarJoinsWith context call resetCalls budget shaped layoutsOf owned selected fuel
              next ||
          checkScalarResetScalarWith context call resetCalls budget layoutsOf owned selected fuel
            declaration next
      | _, _ =>
          checkCoveredJoinsWith context call resetCalls budget shaped layoutsOf owned selected fuel
              (.let declaration next) ||
            checkScalarResetWith context call resetCalls budget layoutsOf owned selected fuel
              declaration next
  | code =>
      checkCoveredJoinsWith context call resetCalls budget shaped layoutsOf owned selected fuel code

/-- `checkScalarResetPrefixWith` at `resetCalls = false`: the reset block holds no step of
`resetHeldSteps`. -/
def checkScalarResetPrefix (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget fuel : Nat) (x : FVarId) (owned : List FVarId) :
    List FVarId → List Nat → List Nat → Code .impure → Bool :=
  checkScalarResetPrefixWith context call false budget fuel x owned

/-- `checkScalarResetWith` at `resetCalls = false`: the reset block holds no step of
`resetHeldSteps`. -/
def checkScalarReset (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget : Nat) (layoutsOf : FVarId → Option (List ConstructorLayout)) (owned : List FVarId)
    (selected : List (FVarId × CtorInfo)) (fuel : Nat) (declaration : LetDecl .impure)
    (next : Code .impure) : Bool :=
  checkScalarResetWith context call false budget layoutsOf owned selected fuel declaration next

/-- `checkScalarJoinsWith` at `resetCalls = false`: the reset blocks of the body hold no step of
`resetHeldSteps`. -/
def checkScalarJoins (context : Direct.Context)
    (call : LetDecl .impure → Code .impure → Option (List Bool × List FVarId × Nat))
    (budget : Nat) (shaped : List FVarId) (layoutsOf : FVarId → Option (List ConstructorLayout))
    (owned : List FVarId) (selected : List (FVarId × CtorInfo)) (fuel : Nat) :
    Code .impure → Bool :=
  checkScalarJoinsWith context call false budget shaped layoutsOf owned selected fuel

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
`checkScalarResetPrefixWith … resetCalls`, at the premises of `checkCoveredBody_sound`, are
`CoveredScalarJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at
every fact that gives the covered fact of `x :: owned`, the positions
`ResetPositions x released masked indices` with the positions `pending` of `released`, and no
unboxed scalar in an object local of `masked ++ owned`: each field read is the constructor
`projection`, whose premise `factWrite` is `ResetPositions.write_entry`; each scalar field read is
the constructor `scalarProjection` at the same three facts (`OwnedLocalsCovered.write`,
`ResetPositions.write`, `ObjectLocalsBoxed.write_fresh`, as its local is fresh); and the block is
`checkResetBlock_sound` under the constructor `joins`; for every final headroom, frame and fact. -/
theorem checkScalarResetPrefixWith_sound {resetCalls : Bool} {budget fuel : Nat} {x : FVarId}
    {owned : List FVarId} :
    ∀ {masked : List FVarId} {indices pending : List Nat} {code : Code .impure}
      {fact : CertiLean.Runtime.State → Prop} {released : List (FVarId × Nat)},
      released.map Prod.snd = pending →
      (∀ state, fact state → CoveredFact frame (x :: owned) state ∧
        ResetPositions x released masked indices state ∧
        ObjectLocalsBoxed directContext (masked ++ owned) state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkScalarResetPrefixWith directContext call resetCalls budget fuel x owned masked indices
        pending code = true →
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code
  | masked, indices, pending, .let declaration next, fact, released, names, implies, ready,
      checked => by
      simp only [checkScalarResetPrefixWith, Bool.and_eq_true] at checked
      obtain ⟨freshChecked, checked⟩ := checked
      have fresh := names_ne_of_all freshChecked
      split at checked
      · rename_i wordIndex offset objectId valueShape
        split at checked
        · rename_i fieldType found
          simp only [Bool.and_eq_true, beq_iff_eq] at checked
          obtain ⟨⟨aligned, fit⟩, nextChecked⟩ := checked
          refine .scalarProjection valueShape (scalarFieldTypeOf?_sound found) aligned
            (of_decide_eq_true fit) (nextFact := fun state =>
              CoveredFact frame (x :: owned) state ∧ ResetPositions x released masked indices state ∧
                ObjectLocalsBoxed directContext (masked ++ owned) state) ?_
            (checkScalarResetPrefixWith_sound names (fun _ held => held) ready.letDecl_next
              nextChecked)
          intro source value held _
          obtain ⟨covered, positions, boxed⟩ := implies source held
          refine ⟨⟨covered.1.write fun other member => fresh other (List.mem_append_right _ member),
              covered.2.1.write _ _, covered.2.2.write _ _⟩,
            positions.write (fresh x (List.mem_append_right _ List.mem_cons_self))
              (fun other member => fresh other (List.mem_append_left _ member)),
            boxed.write_fresh fun other member => fresh other ?_⟩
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
              (checkScalarResetPrefixWith_sound
                (fact := fun state => CoveredFact frame (x :: owned) state ∧
                  ResetPositions x released (declaration.fvarId :: masked) (index :: indices)
                    state ∧
                  ObjectLocalsBoxed directContext ((declaration.fvarId :: masked) ++ owned) state)
                names (fun _ held => held) ready.letDecl_next nextChecked)
            intro source object result held read projection
            exact ResetPositions.write_entry (implies source held) fresh read projection
      · cases checked
  | _, _, _, .jp decl next, _, _, names, implies, ready, checked => by
      simp only [checkScalarResetPrefixWith] at checked
      exact .joins (checkResetBlock_sound includes decrementRefinement incrementHeader
        decrementHeader lets literals constructors calls finalHeadroom names implies ready checked)
  | _, _, _, .jmp _ _, _, _, _, _, _, checked | _, _, _, .cases _, _, _, _, _, _, checked
  | _, _, _, .return _, _, _, _, _, _, checked | _, _, _, .unreach _, _, _, _, _, _, checked
  | _, _, _, .oset _ _ _ _, _, _, _, _, _, checked
  | _, _, _, .uset _ _ _ _, _, _, _, _, _, checked
  | _, _, _, .sset _ _ _ _ _ _, _, _, _, _, _, checked
  | _, _, _, .setTag _ _ _, _, _, _, _, _, checked
  | _, _, _, .inc _ _ _ _ _, _, _, _, _, _, checked
  | _, _, _, .dec _ _ _ _ _ _, _, _, _, _, _, checked
  | _, _, _, .del _ _, _, _, _, _, _, checked => by simp [checkScalarResetPrefixWith] at checked

/-- A first field read before field reads, scalar field reads and a reset block that pass
`checkScalarResetWith … resetCalls`, at the premises of `checkCoveredBody_sound`, is
`CoveredScalarJoinsReadyWith … resetCalls` from
`finalHeadroom + budget` to `finalHeadroom` at every fact that gives `ScalarJoinsFact` of `owned`,
`layoutsOf` and `selected`: the constructor `projection`, whose premise `factWrite` is
`ResetPositions.write_first` (as in `CoveredJoinsReady.of_check`), before
`checkScalarResetPrefixWith_sound`; for every final headroom, frame and fact. -/
theorem checkScalarResetWith_sound
    {resetCalls : Bool} {budget : Nat} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)} {fuel : Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    {fact : CertiLean.Runtime.State → Prop}
    (implies : ∀ state, fact state →
      ScalarJoinsFact directContext primitives frame owned layoutsOf selected state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.let declaration next))
    (checked :
      checkScalarResetWith directContext call resetCalls budget layoutsOf owned selected fuel
        declaration next = true) :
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
      refine .projection valueShape objectType ?_
        (checkScalarResetPrefixWith_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom
          (fact := fun state => CoveredFact frame (x :: owned.erase x) state ∧
            ResetPositions x ((scalarResetPending fuel x next).map fun index => (x, index))
              [declaration.fvarId] [index] state ∧
            ObjectLocalsBoxed directContext ([declaration.fvarId] ++ owned.erase x) state)
          names (fun _ held => held) ready.letDecl_next prefixChecked)
      intro source object result held read projection
      have joins := implies source held
      exact ResetPositions.write_first (pending := x)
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
    · cases checked
  · cases checked

/-- A first scalar field read before field reads, scalar field reads and a reset block that pass
`checkScalarResetScalarWith … resetCalls`, at the premises of `checkCoveredBody_sound`, is
`CoveredScalarJoinsReadyWith … resetCalls` from `finalHeadroom + budget` to `finalHeadroom` at
every fact that gives `ScalarJoinsFact` of `owned`, `layoutsOf` and `selected`: the constructor
`scalarProjection`, whose premise `factWrite` gives the entry fact of the reset block with no
masked local (`ResetPositions.of_layout` at the object that the read finds, then
`ResetPositions.write`), before `checkScalarResetPrefixWith_sound`; for every final headroom,
frame and fact. -/
theorem checkScalarResetScalarWith_sound
    {resetCalls : Bool} {budget : Nat} {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)} {fuel : Nat}
    {declaration : LetDecl .impure} {next : Code .impure}
    {fact : CertiLean.Runtime.State → Prop}
    (implies : ∀ state, fact state →
      ScalarJoinsFact directContext primitives frame owned layoutsOf selected state)
    (ready : ReturnTypeReadiness.CodeReady directContext returnType (.let declaration next))
    (checked :
      checkScalarResetScalarWith directContext call resetCalls budget layoutsOf owned selected fuel
        declaration next = true) :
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
          ObjectLocalsBoxed directContext ([] ++ owned.erase x) state) ?_
        (checkScalarResetPrefixWith_sound includes decrementRefinement incrementHeader
          decrementHeader lets literals constructors calls finalHeadroom
          names (fun _ held => held) ready.letDecl_next prefixChecked)
      intro source value held evaluated
      have joins := implies source held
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
          fun other inList => fresh other (List.mem_cons_of_mem _ (by simpa using inList))⟩
    · cases checked
  · cases checked

/-- **Soundness of `checkScalarJoinsWith`, for all programs.** At the premises of
`checkCoveredBody_sound`, a body that passes `checkScalarJoinsWith … resetCalls` is
`CoveredScalarJoinsReadyWith … resetCalls` from
`finalHeadroom + budget` to `finalHeadroom` at every fact that gives `ScalarJoinsFact` of `owned`,
`layoutsOf` and `selected`: each scalar field read is the constructor `scalarProjection`, whose
premise `factWrite` is `ScalarJoinsFact.write` at `ObjectsTagged.write_scalarLocal`, and the body
after the reads is `CoveredJoinsReady.of_check` or `checkScalarResetWith_sound`; for every final
headroom, frame and fact. -/
theorem checkScalarJoinsWith_sound
    {resetCalls : Bool} {budget : Nat} {shaped : List FVarId}
    {layoutsOf : FVarId → Option (List ConstructorLayout)}
    {owned : List FVarId} {selected : List (FVarId × CtorInfo)} {fuel : Nat} :
    ∀ {code : Code .impure} {fact : CertiLean.Runtime.State → Prop},
      (∀ state, fact state →
        ScalarJoinsFact directContext primitives frame owned layoutsOf selected state) →
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkScalarJoinsWith directContext call resetCalls budget shaped layoutsOf owned selected fuel
        code = true →
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (finalHeadroom + budget) fact
        code
  | .let declaration next, fact, implies, ready, checked => by
      simp only [checkScalarJoinsWith] at checked
      split at checked
      · rename_i wordIndex offset objectId fieldType valueShape found
        rcases Bool.or_eq_true _ _ ▸ checked with checked | resetChecked
        case inr =>
          exact checkScalarResetScalarWith_sound includes decrementRefinement incrementHeader
            decrementHeader lets literals constructors calls finalHeadroom implies ready
            resetChecked
        simp only [Bool.and_eq_true, and_assoc, beq_iff_eq] at checked
        obtain ⟨aligned, fit, scalarChecked, freshChecked, unshapedChecked, unselectedChecked,
          nextChecked⟩ := checked
        refine .scalarProjection valueShape (scalarFieldTypeOf?_sound found) aligned
          (of_decide_eq_true fit) (nextFact := fun state =>
            ScalarJoinsFact directContext primitives frame owned layoutsOf selected state) ?_
          (checkScalarJoinsWith_sound (fun _ held => held) ready.letDecl_next nextChecked)
        intro source value held _
        refine (implies source held).write (names_ne_of_all freshChecked) ?_ ?_
          ((implies source held).tagged.write_scalarLocal (scalarLocal_sound scalarChecked))
        · intro x _ known same
          have same : x = declaration.fvarId := congrArg FVarId.mk same
          rw [same, Option.isNone_iff_eq_none.mp unshapedChecked] at known
          cases known
        · exact fun pair member =>
            name_ne_of_bne (List.all_eq_true.mp unselectedChecked pair member)
      · rcases Bool.or_eq_true _ _ ▸ checked with joinsChecked | resetChecked
        · exact .joins (CoveredJoinsReady.of_check includes decrementRefinement incrementHeader
            decrementHeader lets literals constructors calls finalHeadroom implies ready
            joinsChecked)
        · exact checkScalarResetWith_sound includes decrementRefinement incrementHeader
            decrementHeader lets literals constructors calls finalHeadroom implies ready
            resetChecked
  | .jp _ _, _, implies, ready, checked | .jmp _ _, _, implies, ready, checked
  | .cases _, _, implies, ready, checked | .return _, _, implies, ready, checked
  | .unreach _, _, implies, ready, checked | .oset _ _ _ _, _, implies, ready, checked
  | .uset _ _ _ _, _, implies, ready, checked | .sset _ _ _ _ _ _, _, implies, ready, checked
  | .setTag _ _ _, _, implies, ready, checked | .inc _ _ _ _ _, _, implies, ready, checked
  | .dec _ _ _ _ _ _, _, implies, ready, checked | .del _ _, _, implies, ready, checked =>
      .joins (CoveredJoinsReady.of_check includes decrementRefinement incrementHeader
        decrementHeader lets literals constructors calls finalHeadroom implies ready checked)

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
      decrementHeader lets literals constructors calls finalHeadroom names implies ready checked)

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
    lets literals constructors calls finalHeadroom implies ready checked)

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
      decrementHeader lets literals constructors calls finalHeadroom implies ready checked)

end Sound

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime

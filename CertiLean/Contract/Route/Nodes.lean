/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.Run
public import CertiLean.Contract.Route.Boxes
public import CertiLean.Contract.Route.ProjectionType
public import CertiLean.Contract.Route.Steps
public import CertiLean.Simulation.Concrete.Cases.SwitchJoins
public import CertiLean.Simulation.Concrete.Data.ScalarProjLet
public import CertiLean.Simulation.Concrete.Data.UnboxObject
public import CertiLean.Simulation.Concrete.Heap.Counted.Keeping
public import CertiLean.Simulation.Concrete.Heap.Delete
public import CertiLean.Simulation.Concrete.Heap.DeleteReset
public import CertiLean.Simulation.Concrete.Heap.SetTag
public import CertiLean.Simulation.Concrete.Let.WordLet

import all Lean.Compiler.LCNF.Basic

/-!
# The steps of the counted route at the nodes outside the base route

A step moves a simulation of the code after a node to one of the node, in the form that the
induction over a body of the counted route needs: at every root frame, result relation, Clight tail
and lexical root, at the setter check and the deletion check as the source fact (`InPlaceAt`), and
under the one entry premise `WithCounts headroom good`, for every tie `good` with the step law of
the route (`KeepsRouteStep`, at both values of `scalars`).

| step | node | what the check of a body must establish |
|---|---|---|
| `persistentDec` | `dec x n c true k` | nothing |
| `setTag` | `setTag x i` | nothing: the setter check gives that `x` is counted |
| `scalarSet` | `sset x[n, k] : type := y` | `8 * n + k < 2 ^ 32`, and the offset is aligned |
| `usizeSet` | `uset x[i] := y` | `i < 2 ^ 32` |
| `delete` | `del x` | nothing: the deletion check gives that `x` names a counted constructor |
| `scalarSwitch` | `cases x` on a `uint8_t`, a C `switch` | the type of `x`, and that it is one |
| `box` | `let y := box x` at each of the seven boxed types | nothing |
| `unbox` | `let y := unbox x` at 32 bits or less | the type of `y` (`ScalarUnbox`) |
| `unboxObject` | `let y := unbox x` at `UInt64`, `USize`, `Float`, `Float32` | the type of `y` |
| `scalarProjection` | `let y := sproj[n, k] x` | the type, `8 * n + k < 2 ^ 32`, `k` is aligned |
| `usizeProjection` | `let y := uproj[i] x` | the type `usize`, and `i < 2 ^ 31` |
| `wordLiteral` | `let y := n`, by `lean_uint64_to_nat` | `2 ^ 32 ≤ n < 2 ^ 63`, `y` is an object |

Each also takes the facts of the module that its call needs: the declaration of the runtime
function in the header, the layer of the runtime that defines its effect, and the byte order. The
theorems are the counted steps of the library at these premises (`countedSetTagRecursive`,
`ScalarSetters.countedScalarSetRecursiveStore`, `.countedUSizeSetRecursiveStore`,
`countedDeleteRecursiveWith`, `LocatedRecursiveWith.scalarSwitchJoinsSelected`,
`countedBoxLetRecursiveWith`, where `KeepsRouteStep.boxCall` carries the tie). The four reads
and the literal are `LocatedRecursiveWith.letCallTo`, the step of every `let` that runs as a call;
the two field reads and `unboxObject` also need the scalar areas of the constructor objects from the
tie (`ScalarHeapReady`, the part `scalars` of the tie of the route).

All results are operational refinement statements (compiler IR → C refinement) for every program.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.RouteStep

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
section ProjectionFacts

variable {fieldReads : CertiLean.Runtime.DeleteReads}

open CertiLean.Runtime (GuardedAt InPlaceAtWith setsGuarded)

variable
  {moduleName : Name}
  {declarationNames : Array Name}
  {output : String}
  {resolved : Resolve.FunctionSection}
  {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary}
  {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved
      runtimeBoundary LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram}
  {runtime : Runtime.Interface}
  {primitives : CertiLean.Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {functionDeclaration : Decl .impure}
  {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation executionContinuation :
    ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation}
  {reserved : Block → Prop}
  {rootMemory : Memory.State}
  {returnType : Expr}
  {sourceJoins : JoinEnv}
  {sourceResult : ExecResult (CertiLean.Runtime.model primitives)}
  {resultRelation :
    ExecResult (CertiLean.Runtime.model primitives) →
      ClightSemantics.State (clightModel program runtime) → Prop}
  {clightTail : List Clight.Statement}
  {root : Option LexicalRoot}
  {headroom : Nat}
  {scalars : Bool}
  {codes : Name → Value}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {next : Code .impure}

set_option quotPrecheck false in
/-- `UnderTie tie at k before tail code`: the simulation of the counted route for `code`, under the
execution continuation `k` and before the Clight statements `tail`. -/
local notation "UnderTie " tie:arg "at " k:max " before " tail:max code:max =>
  LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
    (some fun state => InPlaceAtWith fieldReads sourceJoins state code) program runtime primitives
    projectionIds directContext lowered functionContinuation k targetLocals rootAllocation
    sourceJoins sourceResult resultRelation code tail root [WithCounts headroom tie]

set_option quotPrecheck false in
/-- `Simulates at k before tail code`: the simulation of the counted route for `code`, under the
execution continuation `k` and before the Clight statements `tail`. -/
local notation "Simulates" "at " k:max " before " tail:max code:max =>
  UnderTie good at k before tail code

/-- A persistent decrement `dec x n c true k`: the emitter prints nothing for it, and the source
step keeps the state when the decrements of `primitives` are the concrete ones (`refinement`).
Nothing is asked of the tie. -/
theorem persistentDecWith
    (refinement : CertiLean.Runtime.DecrementRefinement primitives)
    {objectId : FVarId} {count : Nat} {check : Bool} {objects : Option Nat}
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail
      (.dec objectId count check true objects next) :=
  LocatedEntryRelation.persistentDecRecursiveWith refinement
    (nextRecursive.mono_holds fun state (checked : InPlaceAtWith fieldReads sourceJoins state _) =>
      checked.decrement (primitives := Source.Model.prims) Source.Model.prims_keepsInPlace
        (.persistent (.tagged 0) count check objects state))

section Stores

variable
  (environment :
    ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
      lowered.function)
  (includes : ScalarSetRuntimeLayer.Includes runtime program)
  (keeps : KeepsRouteStep scalars projectionIds codes good)

include environment includes keeps

/-- A tag update `setTag x i`, the call `lean_ctor_set_tag(x, i)`. The setter check makes the object
of `x` counted, and the readiness of the node bounds `i`. -/
theorem setTagWith
    (header :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    {objectId : FVarId} {tag : Nat}
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.setTag objectId tag next) :=
  LocatedRecursiveWith.withCounts_of_counted (otherType := default)
    (LocatedEntryRelation.countedSetTagRecursive includes environment header
      (fact := InvariantHolds
        (some fun state => InPlaceAtWith fieldReads sourceJoins state (.setTag objectId tag next)))
      (fun checked _ step => InPlaceAtWith.setTag checked step)
      (fun checked => GuardedAt.counted checked.1 fun _ _ checked => by
        simpa [setsGuarded] using checked)
      (fun _ _ _ _ _ _ held relation step _ _ assignment =>
        keeps.setTag relation.runtime step assignment held)
      (LocatedRecursiveWith.counted_of_withCounts nextRecursive))

omit keeps in
/-- A store of a scalar field, `sset x[n, k] : type := y`, along the setter routes `setters` of the
header (an external `lean_ctor_set_*` or its body), at little-endian primitives. The byte offset
`8 * n + k` fits an `unsigned int` (`fit`), and the address of the field is a multiple of the
alignment of its type (`aligned`). The setter check makes the object of `x` counted. -/
theorem scalarSetToWith
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {objectId valueId : FVarId} {wordIndex offset : Nat} {type : Expr}
    (fit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) % ScalarSetRuntimeLayer.storeAlignment type = 0)
    {after : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (step : SetterStep objectId (ScalarMask.scalar offset type) good after)
    (nextRecursive : UnderTie after at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail
      (.sset objectId wordIndex offset valueId type next) :=
  LocatedRecursiveWith.withCounts_of_counted (otherType := default)
    (setters.countedScalarSetRecursiveStoreTo includes environment littleEndian fit aligned
      (fact := InvariantHolds (some fun state =>
        InPlaceAtWith fieldReads sourceJoins state (.sset objectId wordIndex offset valueId type next)))
      (fun checked step => InPlaceAtWith.scalarSet checked step)
      (fun checked => GuardedAt.counted checked.1 fun _ _ checked => by
        simpa [setsGuarded] using checked)
      step (LocatedRecursiveWith.counted_of_withCounts nextRecursive))

/-- A scalar store with the same heap relation before and after the assignment. -/
theorem scalarSetWith
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {objectId valueId : FVarId} {wordIndex offset : Nat} {type : Expr}
    (fit : 8 * wordIndex + offset < UInt32.size)
    (aligned :
      Int.ofNat (8 + 8 * wordIndex + offset) % ScalarSetRuntimeLayer.storeAlignment type = 0)
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail
      (.sset objectId wordIndex offset valueId type next) :=
  scalarSetToWith environment includes setters littleEndian fit aligned (fun _ => keeps.scalarStore)
    nextRecursive

omit keeps in
/-- A store of a `size_t` field, `uset x[i] := y`, along the setter routes `setters` of the header.
The index fits an `unsigned int` (`fit`). The setter check makes the object of `x` counted. -/
theorem usizeSetToWith
    (setters : ScalarSetters program runtimeHeader)
    {objectId valueId : FVarId} {index : Nat}
    (fit : index < UInt32.size)
    {after : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (step : SetterStep objectId (ScalarMask.usize index) good after)
    (nextRecursive : UnderTie after at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.uset objectId index valueId next) :=
  LocatedRecursiveWith.withCounts_of_counted (otherType := default)
    (setters.countedUSizeSetRecursiveStoreTo includes environment fit
      (fact := InvariantHolds (some fun state =>
        InPlaceAtWith fieldReads sourceJoins state (.uset objectId index valueId next)))
      (fun checked step => InPlaceAtWith.usizeSet checked step)
      (fun checked => GuardedAt.counted checked.1 fun _ _ checked => by
        simpa [setsGuarded] using checked)
      step (LocatedRecursiveWith.counted_of_withCounts nextRecursive))

/-- A machine-word store with the same heap relation before and after the assignment. -/
theorem usizeSetWith
    (setters : ScalarSetters program runtimeHeader)
    {objectId valueId : FVarId} {index : Nat}
    (fit : index < UInt32.size)
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.uset objectId index valueId next) :=
  usizeSetToWith environment includes setters fit (fun _ => keeps.scalarStore)
    nextRecursive

/-- Consecutive stores on one fresh constructor reestablish the original tie. -/
theorem fillWith {x : FVarId} {info : CtorInfo} {m : ScalarMask} {code : Code .impure}
    (setters : ScalarSetters program runtimeHeader)
    (little : primitives.byteOrder = .little)
    (chain : FillChain x info next m code)
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    UnderTie (Filling projectionIds codes good x info m) at executionContinuation before clightTail
      code := by
  induction chain with
  | done all =>
    intro valid avoids below locals lowering temps allocation memory state located both
    exact nextRecursive valid avoids below locals located ⟨both.1, both.2.close keeps all⟩
  | scalar fit aligned _ ih =>
    exact scalarSetToWith environment includes setters little fit aligned Filling.setter ih
  | usize fit _ ih => exact usizeSetToWith environment includes setters fit Filling.setter ih

omit includes keeps in
/-- Begin the simulation of a fresh reference constructor with exactly its initialized bytes.
The continuation supplies the evidence for every further write. -/
theorem beginFillWith {declaration : LetDecl .impure} {info : CtorInfo}
    {args : Array (Arg .impure)} {code : Code .impure}
    (ctor : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (header : Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (shape : declaration.value = .ctor info args)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (place : primitives.KeepsInPlace)
    (room : 1 + headroom < 2 ^ 31)
    (child : UnderTie (Filling projectionIds codes good declaration.fvarId info (.initial info.ssize))
      at executionContinuation before clightTail code) :
    Simulates at executionContinuation before clightTail (.let declaration code) := by
  refine LocatedRecursiveWith.withCounts_of_counted (otherType := default)
    (LocatedEntryRelation.countedReferenceConstructorLetRecursiveScalarTo
      (certified := certified) (functionDeclaration := functionDeclaration) ctor
      environment.checkedProgramInput environment.directContext_eq environment.functionNames
      header shape reference room
      (fact := InvariantHolds (some fun s => InPlaceAtWith fieldReads sourceJoins s (.let declaration code)))
      (nextFact := InvariantHolds (some fun s => InPlaceAtWith fieldReads sourceJoins s code))
      (fun held _ ev => InPlaceAtWith.letStep held place ev) ?_
      (LocatedRecursiveWith.counted_of_withCounts child))
  intro a b mem out s t fields v alloc ext frames rel reads _ held
  obtain ⟨_, relation⟩ := rel
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp alloc
  exact ⟨_, _, _, held, reads, fun p laws h =>
    laws.keeps.allocateConstructor h relation ext (fun addr obj found => (frames addr obj found).2)⟩

/-- Allocate a reference constructor, execute its setters, then resume the ordinary simulation. -/
theorem filledWith {declaration : LetDecl .impure} {info : CtorInfo} {args : Array (Arg .impure)}
    {code : Code .impure}
    (ctor : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (header : Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (little : primitives.byteOrder = .little)
    (shape : declaration.value = .ctor info args)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (chain : FillChain declaration.fvarId info next (.initial info.ssize) code)
    (place : primitives.KeepsInPlace)
    (room : 1 + headroom < 2 ^ 31)
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.let declaration code) :=
  beginFillWith environment ctor header shape reference place room
    (fillWith environment includes keeps setters little chain nextRecursive)

end Stores

/-- A deletion `del x`, the call `lean_del_object(x)`, which frees the block of the object of `x`
without a read of its fields and does nothing at a tagged scalar. The deletion check makes every
object that `x` names a counted constructor (`InPlaceAtWith.live`). -/
theorem deleteWith
    (includes : RefCountRuntimeLayer.Includes runtime)
    (refinement : CertiLean.Runtime.DecrementRefinement primitives)
    (programInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context) directContext lowered.function)
    (header :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (keeps : KeepsRouteStep scalars projectionIds codes good)
    {objectId : FVarId}
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.del objectId next) :=
  LocatedRecursiveWith.withCounts_of_counted (otherType := default)
    (LocatedEntryRelation.countedDeleteRecursiveWith includes refinement programInput header
      functionNames
      (fact := InvariantHolds
        (some fun state => InPlaceAtWith fieldReads sourceJoins state (.del objectId next)))
      (fun checked => InPlaceAtWith.live checked)
      (fun checked _ step => InPlaceAtWith.delete (primitives := Source.Model.prims) checked
        Source.Model.prims_keepsInPlace step)
      keeps.erase keeps.free (LocatedRecursiveWith.counted_of_withCounts nextRecursive))

/-- A `cases` on a `uint8_t` local that the emitter lowers to a C `switch`, before any Clight tail,
with arms that may declare join points. The checks pass to the arm that the byte selects, and the
dispatch changes neither the source state nor the memory. -/
theorem scalarSwitchWith
    {typeName : Name} {resultType discriminantType : Expr} {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    (lookup : directContext.localType discriminant = some discriminantType)
    (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
    (route : caseAlternativesUseSwitch alternatives = true)
    (armsRecursive :
      ∀ alternative ∈ alternatives, ∀ (armTail : List Clight.Statement)
          (armContinuation : ClightSemantics.Continuation (clightModel program runtime)),
        armContinuation.callContinuation = executionContinuation.callContinuation →
          Simulates at armContinuation before armTail (alternative.getCode)) :
    Simulates at executionContinuation before clightTail
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) :=
  LocatedRecursiveWith.scalarSwitchJoinsSelected
    (armInvariant := fun alternative =>
      some fun state => InPlaceAtWith fieldReads sourceJoins state alternative.getCode)
    lookup uint8 route
    (fun _ _ _ _ checked read selection => InPlaceAtWith.scalarCases checked read rfl selection)
    fun alternative member armTail armContinuation same _ =>
      armsRecursive alternative member armTail armContinuation same

/-- A sharing test in a counted frame. The header determines the result at both
tagged values and allocated objects, and the assignment preserves the heap tie. -/
theorem sharedWith
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    {ids : DataRuntimeHeaderClight.Identifiers}
    (projection : projectionIds = ids.release.projection)
    (exclusive : DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
      runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (layout : program.composites ids.release.projection.objectComposite =
      some ids.release.projection.objectLayout)
    (unique : (program.input.definitions.map Prod.fst).Nodup)
    (keepsInPlace : primitives.KeepsInPlace)
    (keeps : KeepsRouteStep scalars projectionIds codes good)
    {declaration : LetDecl .impure} {objectId : FVarId}
    (shape : declaration.value = .isShared objectId)
    (typed : declaration.type = ImpureType.uint8)
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.let declaration next) := by
  subst projectionIds
  exact LocatedRecursiveWith.withCounts_of_counted (otherType := default)
    (LocatedEntryRelation.countedIsSharedLetRecursiveWith (certified := certified)
      (fact := InvariantHolds
        (some fun state => InPlaceAtWith fieldReads sourceJoins state (.let declaration next)))
      (nextFact := InvariantHolds (some fun state => InPlaceAtWith fieldReads sourceJoins state next))
      environment.checkedProgramInput exclusive layout unique environment.functionNames shape typed
      (fun guarded read step => InPlaceAtWith.letStep guarded keepsInPlace
        (by rw [shape]; exact .isShared read step))
      keeps.letAssign
      (LocatedRecursiveWith.counted_of_withCounts nextRecursive))

/-- A box `let y := box x` of a value of any of the seven boxed types, the call of the helper of the
type, at little-endian primitives. A new object starts at the count `1` (`room`). -/
theorem boxWith
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (includes : ScalarBoxingRuntimeLayer.Includes runtime)
    (header :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader type)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    (keepsInPlace : primitives.KeepsInPlace)
    (keeps : KeepsRouteStep scalars projectionIds codes good)
    (room : 1 + headroom < 2 ^ 31)
    {declaration : LetDecl .impure} {sourceType : Expr} {valueId : FVarId}
    (valueShape : declaration.value = .box sourceType valueId)
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.let declaration next) :=
  LocatedRecursiveWith.withCounts_of_counted (otherType := default)
    (LocatedEntryRelation.countedBoxLetRecursiveWith (certified := certified) includes header
      environment.checkedProgramInput environment.functionNames boxing littleEndian valueShape
      (fact := InvariantHolds
        (some fun state => InPlaceAtWith fieldReads sourceJoins state (.let declaration next)))
      (nextFact := InvariantHolds (some fun state => InPlaceAtWith fieldReads sourceJoins state next))
      room (fun checked evaluation => InPlaceAtWith.letStep checked keepsInPlace evaluation)
      (fun _ execution held =>
        keeps.letAssign execution.targetExecution.runtimeOutcome.finalRelation.runtime
          execution.targetExecution.finalRelation.runtime rfl (BlockAllocation.Extends.refl _)
          (Memory.State.PreservesExistingBlocks.refl _)
          execution.targetExecution.destinationLookup execution.targetExecution.assignment
          (keeps.boxCall execution.initialRelation execution.concreteEvaluation
            execution.targetExecution.runtimeOutcome held))
      (LocatedRecursiveWith.counted_of_withCounts nextRecursive))

/-! ### Reads that run as calls -/

/-- The entry premise of the counted route survives a `let` that runs as a call and an assignment
into its destination local. -/
theorem withCounts_keepsLetAssign (keeps : KeepsRouteStep scalars projectionIds codes good) :
    ∀ premise ∈ [WithCounts headroom good], KeepsLetAssign premise := by
  rintro _ (_ | ⟨_, ⟨⟩⟩)
  exact fun relation later heap_eq extension preservation lookup assignment held =>
    ⟨CountsReady.keepsLetAssign headroom relation later heap_eq extension preservation lookup
        assignment held.1,
      keeps.letAssign relation later heap_eq extension preservation lookup assignment held.2⟩

section Reads

variable
  (projectionIds_eq : projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
  (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
  (functionNames :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel program runtime)
      (clightContext := LP64ClightContext.context) directContext lowered.function)
  (keepsInPlace : primitives.KeepsInPlace)
  (keeps : KeepsRouteStep scalars projectionIds codes good)

include projectionIds_eq certificate functionNames keepsInPlace keeps

/-- A read `let y := unbox x` of a boxed `UInt8`, `UInt16` or `UInt32` (`scalar`), the call
`lean_unbox(x)` or `lean_unbox_uint32(x)`. -/
theorem unboxWith
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    {declaration : LetDecl .impure} {valueId : FVarId}
    {surface : Surface.CType} {destinationType : Clight.CType}
    (scalar : ScalarUnbox declaration.type surface destinationType)
    (valueShape : declaration.value = .unbox valueId)
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.let declaration next) := by
  subst projectionIds_eq
  exact LocatedRecursiveWith.letCallTo List.mem_cons_self (withCounts_keepsLetAssign keeps)
    (fun _ _ _ checked evaluation => InPlaceAtWith.letStep checked keepsInPlace evaluation)
    (fun located _ => LocatedEntryRelation.unboxLetSimulation certificate functionNames boxing
      scalar valueShape rfl located)
    nextRecursive

/-- A read `let y := unbox x` of a boxed `UInt64`, `USize`, `Float` or `Float32` (`object`: the box
is no tagged word), the call `lean_unbox_<type>(x)`, at little-endian primitives. The program
declares the four functions (`members`) and the runtime includes their contracts (`includes`). The
box is a constructor object that holds the number in its scalar area, and the tie gives these areas
(`scalarHeap`). -/
theorem unboxObjectWith
    (members : UnboxMembers program) {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf Contract.objectUnboxEntries runtime ghost)
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    (scalarHeap :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄,
        good allocation state memory → ScalarHeapReady allocation state memory)
    {declaration : LetDecl .impure} {valueId : FVarId}
    {type : Correspondence.ScalarBoxingType}
    (object : taggedBoxType? type.expr = false)
    (valueShape : declaration.value = .unbox valueId)
    (typed : declaration.type = type.expr)
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.let declaration next) := by
  subst projectionIds_eq
  exact LocatedRecursiveWith.letCallTo List.mem_cons_self (withCounts_keepsLetAssign keeps)
    (fun _ _ _ checked evaluation => InPlaceAtWith.letStep checked keepsInPlace evaluation)
    (fun located held => LocatedEntryRelation.objectUnboxLetSimulation certificate members includes
      functionNames boxing littleEndian object valueShape typed located
        (.ofHeap (scalarHeap held.2)))
    nextRecursive

section Fields

variable
  (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
  (getters : GetterMembers program)
  (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
  (scalarHeap :
    ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄ ⦃memory : Memory.State⦄,
      good allocation state memory → ScalarHeapReady allocation state memory)

include composites_eq getters compatibility scalarHeap

/-- A read of a scalar field, `let y := sproj[n, k] x` at the scalar type `fieldType`, the call
`lean_ctor_get_<T>(x, 8 * n + k)`, at little-endian primitives. The byte offset fits an
`unsigned int` (`fit`), and `k` is a multiple of the width of the field (`aligned`). The tie gives
the scalar areas of the constructor objects (`scalarHeap`). -/
theorem scalarProjectionWith
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure} {wordIndex offset : Nat} {objectId : FVarId}
    {fieldType : Correspondence.ScalarFieldType}
    (valueShape : declaration.value = .sproj wordIndex offset objectId)
    (typed : fieldType.supported.expr = declaration.type)
    (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
    (fit : 8 * wordIndex + offset < UInt32.size)
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.let declaration next) := by
  subst projectionIds_eq
  exact LocatedRecursiveWith.letCallTo List.mem_cons_self (withCounts_keepsLetAssign keeps)
    (fun _ _ _ checked evaluation => InPlaceAtWith.letStep checked keepsInPlace evaluation)
    (fun located held => LocatedEntryRelation.scalarProjectionLetSimulation certificate
      composites_eq getters functionNames compatibility valueShape typed aligned fit littleEndian
      located (scalarHeap held.2))
    nextRecursive

/-- A read of a `size_t` field, `let y := uproj[i] x`, the call `lean_ctor_get_usize(x, i)`. The
index is below `2 ^ 31` (`bound`). The tie gives the scalar areas of the constructor objects
(`scalarHeap`). -/
theorem usizeProjectionWith
    {declaration : LetDecl .impure} {index : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .uproj index objectId)
    (typed : Correspondence.SupportedType.usize.expr = declaration.type)
    (bound : index < 2 ^ 31)
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.let declaration next) := by
  subst projectionIds_eq
  exact LocatedRecursiveWith.letCallTo List.mem_cons_self (withCounts_keepsLetAssign keeps)
    (fun _ _ _ checked evaluation => InPlaceAtWith.letStep checked keepsInPlace evaluation)
    (fun located held => LocatedEntryRelation.usizeProjectionLetSimulation certificate
      composites_eq getters functionNames compatibility valueShape typed bound located
      (scalarHeap held.2))
    nextRecursive

end Fields

end Reads

/-- A natural literal `let y := n` with `2 ^ 32 ≤ n < 2 ^ 63`, the call `lean_uint64_to_nat(n##ULL)`
of the inline function of the header, in a program that has this function (`boundary`). The call
returns the tagged word of `n` and allocates nothing, so the step needs no contract of the runtime
library. -/
theorem wordLiteralWith
    (environment :
      ErasedLetProgramEnvironment certified program runtime functionDeclaration directContext
        lowered.function)
    (boundary : WordProgramBoundary program)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives CertiLean.RuntimeLimits.lean64)
    (target : directContext.target = LP64ClightContext.context.target)
    (keepsInPlace : primitives.KeepsInPlace)
    (keeps : KeepsRouteStep scalars projectionIds codes good)
    {declaration : LetDecl .impure} {value : Nat}
    (valueShape : declaration.value = .lit (.nat value))
    (notSmall : ¬ value < UInt32.size) (small : value < 2 ^ 63)
    (object : Direct.isObjectType declaration.type = true)
    (nextRecursive : Simulates at executionContinuation before clightTail next) :
    Simulates at executionContinuation before clightTail (.let declaration next) :=
  LocatedRecursiveWith.letCallTo List.mem_cons_self (withCounts_keepsLetAssign keeps)
    (fun _ _ _ checked evaluation => InPlaceAtWith.letStep checked keepsInPlace evaluation)
    (fun located _ => LocatedEntryRelation.wordLetSimulation boundary literalRefinement target
      valueShape notSmall small object located (environment.wordIdentifierAbsent located))
    nextRecursive

end ProjectionFacts

/-! ### Steps with the original projection policy -/

open scoped CertiLean.Runtime.InPlaceAt

@[inherit_doc persistentDecWith]
theorem persistentDec : in_place_type% persistentDecWith :=
  @persistentDecWith false

@[inherit_doc setTagWith]
theorem setTag : in_place_type% setTagWith :=
  @setTagWith false

@[inherit_doc scalarSetToWith]
theorem scalarSetTo : in_place_type% scalarSetToWith :=
  @scalarSetToWith false

@[inherit_doc scalarSetWith]
theorem scalarSet : in_place_type% scalarSetWith :=
  @scalarSetWith false

@[inherit_doc usizeSetToWith]
theorem usizeSetTo : in_place_type% usizeSetToWith :=
  @usizeSetToWith false

@[inherit_doc usizeSetWith]
theorem usizeSet : in_place_type% usizeSetWith :=
  @usizeSetWith false

@[inherit_doc fillWith]
theorem fill : in_place_type% fillWith :=
  @fillWith false

@[inherit_doc filledWith]
theorem filled : in_place_type% filledWith :=
  @filledWith false

@[inherit_doc deleteWith]
theorem delete : in_place_type% deleteWith :=
  @deleteWith false

@[inherit_doc scalarSwitchWith]
theorem scalarSwitch : in_place_type% scalarSwitchWith :=
  @scalarSwitchWith false

@[inherit_doc boxWith]
theorem box : in_place_type% boxWith :=
  @boxWith false

@[inherit_doc unboxWith]
theorem unbox : in_place_type% unboxWith :=
  @unboxWith false

@[inherit_doc unboxObjectWith]
theorem unboxObject : in_place_type% unboxObjectWith :=
  @unboxObjectWith false

@[inherit_doc scalarProjectionWith]
theorem scalarProjection : in_place_type% scalarProjectionWith :=
  @scalarProjectionWith false

@[inherit_doc usizeProjectionWith]
theorem usizeProjection : in_place_type% usizeProjectionWith :=
  @usizeProjectionWith false

end CertiLean.CompCert.V318.Concrete.Runtime.RouteStep

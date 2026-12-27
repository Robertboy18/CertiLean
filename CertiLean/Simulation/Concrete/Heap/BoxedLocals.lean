/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.CallRuns

/-!
# Object locals hold objects or tagged words

`ObjectLocalsBoxed`: the owned locals of a state hold values of object type. Every `let` of a covered body,
its call arguments and its parameters keep it.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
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
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/-- The `let` of an unboxed scalar literal (`uint8` to `usize`) keeps the state and gives a value
that is not a heap reference, when the literal step of the primitives is the concrete relation. -/
theorem scalarLiteralLet_unheaped {primitives : Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure} {literal : LitValue}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    evaluatedState = state ∧ ∀ address, value ≠ .heap address := by
  rw [valueShape] at evaluation
  have concrete := literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation)
  cases scalarLiteral <;> cases concrete <;> exact ⟨rfl, nofun⟩

/-- The unbox `let` keeps the state and gives a value that is not a heap reference, a scalar, at
every unbox type, when the unbox of the primitives is the concrete relation. -/
theorem unboxLet_unheaped {primitives : Runtime.Primitives}
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    {declaration : LetDecl .impure} {valueId : FVarId}
    (valueShape : declaration.value = .unbox valueId)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    evaluatedState = state ∧ ∀ address, value ≠ .heap address := by
  rw [valueShape] at evaluation
  obtain ⟨_, _, unboxing⟩ := (EvalLet.unbox_iff _ _ _ _ _ _).mp evaluation
  have refined := boxing.unbox _ _ _ _ _ unboxing
  refine ⟨refined.preservesState, ?_⟩
  generalize declaration.type = type at refined
  cases refined <;> nofun

/-- The `let` of a `Nat` literal below `UInt32.size` keeps the state and gives a value that is not
a heap reference, a tagged scalar, when the literal step of the primitives is the concrete
relation. -/
theorem naturalLet_unheaped {primitives : Runtime.Primitives}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {declaration : LetDecl .impure} {literal : Nat}
    (valueShape : declaration.value = .lit (.nat literal)) (range : literal < UInt32.size)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    evaluatedState = state ∧ ∀ address, value ≠ .heap address := by
  rw [valueShape] at evaluation
  cases literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation) with
  | natImmediate => exact ⟨rfl, nofun⟩
  | natMPZ large =>
      rw [CertiLean.Runtime.smallNatBound_lean64] at large
      exact absurd (Nat.lt_trans range (by decide : UInt32.size < 2 ^ 63)) (Nat.not_lt.mpr large)

/-- An impure type that `Direct.ofImpureType` emits as `lean_object *` has `Direct.isObjectType`
(the converse of `Direct.ofImpureType_of_isObjectType`). -/
theorem _root_.CertiLean.EmitC.Direct.isObjectType_of_ofImpureType {type : Expr}
    (emitted : Direct.ofImpureType type = .ok .leanObjectPointer) :
    Direct.isObjectType type = true := by
  unfold Direct.ofImpureType Direct.ofImpureType? at emitted
  unfold Direct.isObjectType
  supported_cases at emitted ⊢ <;> first | rfl | cases emitted

/-- The local `id` has no object type in `context`. -/
def ScalarLocal (context : Direct.Context) (id : FVarId) : Prop :=
  ∀ type, context.localType id = some type → Direct.isObjectType type = false

/-- No owned local of object type holds an unboxed scalar: every local of `owned` whose value is
a scalar has no object type in `context`. -/
def ObjectLocalsBoxed (context : Direct.Context) (owned : List FVarId)
    (state : CertiLean.Runtime.State) : Prop :=
  ∀ ⦃id : FVarId⦄ ⦃scalar : CertiLean.Runtime.Scalar⦄ ⦃type : Expr⦄, id ∈ owned →
    state.read id = some (.scalar scalar) → context.localType id = some type →
      Direct.isObjectType type = false

/-- A typed state holds no unboxed scalar in a local of object type: the type of a scalar local is
the impure type of the scalar (`SourceStateTyped.localType_of_scalar`), which is no object type. -/
theorem SourceStateTyped.objectLocalsBoxed {context : Direct.Context} {owned : List FVarId}
    {state : CertiLean.Runtime.State} (typed : SourceStateTyped context state) :
    ObjectLocalsBoxed context owned state := by
  intro id scalar type _ read lookup
  rw [typed.localType_of_scalar read] at lookup
  cases lookup
  cases scalar <;> rfl

/-- Writing a new owned local keeps `ObjectLocalsBoxed` when the value is no unboxed scalar or the
local has no object type. -/
theorem ObjectLocalsBoxed.write {context : Direct.Context} {owned : List FVarId}
    {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value}
    (boxed : ObjectLocalsBoxed context owned state)
    (valueBoxed : ∀ {scalar : CertiLean.Runtime.Scalar} {type : Expr},
      value = .scalar scalar → context.localType localId = some type →
        Direct.isObjectType type = false) :
    ObjectLocalsBoxed context (localId :: owned) (state.write localId value) := by
  intro id scalar type member read lookup
  rw [CertiLean.Runtime.State.read_write] at read
  split at read
  · rename_i same
    obtain ⟨name⟩ := id
    obtain ⟨localName⟩ := localId
    dsimp only at same
    subst same
    exact valueBoxed (Option.some.inj read) lookup
  · rename_i other
    rcases List.mem_cons.mp member with rfl | member
    · exact absurd rfl other
    · exact boxed member read lookup

/-- Writing a local whose name no owned local has keeps `ObjectLocalsBoxed`. -/
theorem ObjectLocalsBoxed.write_fresh {context : Direct.Context} {owned : List FVarId}
    {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value}
    (boxed : ObjectLocalsBoxed context owned state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name) :
    ObjectLocalsBoxed context owned (state.write localId value) := by
  intro id scalar type member read lookup
  rw [CertiLean.Runtime.State.read_write] at read
  split at read
  · rename_i same
    exact absurd same (fresh id member)
  · exact boxed member read lookup

/-- `ObjectLocalsBoxed` holds for fewer owned locals. -/
theorem ObjectLocalsBoxed.subset {context : Direct.Context} {owned kept : List FVarId}
    {state : CertiLean.Runtime.State} (boxed : ObjectLocalsBoxed context owned state)
    (sub : ∀ id ∈ kept, id ∈ owned) : ObjectLocalsBoxed context kept state :=
  fun _ _ _ member read lookup => boxed (sub _ member) read lookup

/-- A step that keeps the value of every local keeps `ObjectLocalsBoxed`: a constructor allocation
(`State.read_allocateConstructor`), an `inc` (`Increment.preserves_read`), a `dec`
(`ReferenceDecrement.preserves_read`), and a call under `CallContract`. -/
theorem ObjectLocalsBoxed.of_read {context : Direct.Context} {owned : List FVarId}
    {state later : CertiLean.Runtime.State} (boxed : ObjectLocalsBoxed context owned state)
    (same : ∀ id, later.read id = state.read id) :
    ObjectLocalsBoxed context owned later := by
  intro id scalar type member read lookup
  rw [same] at read
  exact boxed member read lookup

/-- The values of call arguments that are owned locals of `ObjectLocalsBoxed` are no unboxed
scalars at the parameters of object type: a variable argument emits to the type of its parameter
(`CallParameterTypes`), so it has an object type when the parameter has one
(`Direct.isObjectType_of_ofImpureType`), and an erased argument is the tagged `lean_box(0)`. -/
theorem CallParameterTypes.objectArgumentsBoxed {context : Direct.Context}
    {primitives : Runtime.Primitives} {owned : List FVarId} {state : CertiLean.Runtime.State}
    (boxed : ObjectLocalsBoxed context owned state) :
    ∀ {arguments : List (Arg .impure)} {parameters : List (Param .impure)}
      {values : List CertiLean.Runtime.Value},
      CallParameterTypes context arguments parameters →
      (∀ id, (.fvar id : Arg .impure) ∈ arguments → id ∈ owned) →
      EvalArgs (Runtime.model primitives) state arguments values →
      CertiLean.Runtime.ObjectArgumentsBoxed
        (parameters.map fun parameter => Direct.isObjectType parameter.type) values
  | _, _, _, .nil, _, .nil => by
      intro argument member
      cases member
  | _, parameter :: _, _, .fvar typeLookup sameEmission tail, inside,
      .cons (.fvar read) evaluations => by
      have rest := objectArgumentsBoxed boxed tail
        (fun id member => inside id (List.mem_cons_of_mem _ member)) evaluations
      intro argument member scalar isScalar
      rcases List.mem_cons.mp member with head | member
      · obtain ⟨object, rfl⟩ := Prod.mk.inj head
        subst isScalar
        have objectType := boxed (inside _ List.mem_cons_self) read typeLookup
        have emitted := Direct.ofImpureType_of_isObjectType _ object.symm
        rw [sameEmission] at emitted
        rw [Direct.isObjectType_of_ofImpureType emitted] at objectType
        cases objectType
      · exact rest argument member scalar isScalar
  | _, parameter :: _, _, .erased _ tail, inside, .cons .erased evaluations => by
      have rest := objectArgumentsBoxed boxed tail
        (fun id member => inside id (List.mem_cons_of_mem _ member)) evaluations
      intro argument member scalar isScalar
      rcases List.mem_cons.mp member with head | member
      · obtain ⟨_, rfl⟩ := Prod.mk.inj head
        cases isScalar
      · exact rest argument member scalar isScalar

/-- `ObjectLocalsBoxed` at the entry of a callee: binding parameters with distinct names, typed
in `context` at their types, to arguments with no unboxed scalar at a parameter of object type
(`ObjectArgumentsBoxed`), for owned locals among the parameters. -/
theorem ObjectLocalsBoxed.bindParams {primitives : Runtime.Primitives} {context : Direct.Context}
    {params : List (Param .impure)} {owned : List FVarId}
    {arguments : List CertiLean.Runtime.Value} {state entryState : CertiLean.Runtime.State}
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (types : ∀ parameter ∈ params, context.localType parameter.fvarId = some parameter.type)
    (inside : ∀ id ∈ owned, id ∈ params.map (·.fvarId))
    (boxedArguments :
      CertiLean.Runtime.ObjectArgumentsBoxed
        (params.map fun parameter => Direct.isObjectType parameter.type) arguments)
    (bound : bindParams (Runtime.model primitives) params arguments state = some entryState) :
    ObjectLocalsBoxed context owned entryState := by
  intro id scalar type member read lookup
  obtain ⟨parameter, parameterMember, rfl⟩ := List.mem_map.mp (inside id member)
  obtain ⟨value, zipMember⟩ :=
    exists_mem_zip_of_length_eq (bindParams_length_eq_of_some bound) parameterMember
  rw [bindParams_read_of_mem_zip distinct bound zipMember] at read
  cases read
  rw [types parameter parameterMember] at lookup
  cases lookup
  cases objectType : Direct.isObjectType parameter.type
  · rfl
  · refine absurd rfl (boxedArguments _ ?_ scalar)
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨_, zipMember, Prod.ext objectType rfl⟩

/-- A projection from a state whose objects have present children (`ChildrenPresent`) reads a
tagged value or a present object, never an unboxed scalar. -/
theorem _root_.CertiLean.Runtime.ObjectProjection.present_of_childrenPresent {index : Nat}
    {object result : CertiLean.Runtime.Value} {state evaluated : CertiLean.Runtime.State}
    (projection : CertiLean.Runtime.ObjectProjection index object state evaluated result)
    (children : CertiLean.Source.Ownership.Invariant.ChildrenPresent state) :
    CertiLean.Source.Ownership.Invariant.PresentValue state result := by
  cases projection with
  | constructor lookup payload field =>
      obtain ⟨fields, synchronous, present⟩ := children _ _ lookup
      rw [payload] at synchronous
      cases synchronous
      exact present _ (List.mem_of_getElem? field)

end CertiLean.CompCert.V318.Concrete.Runtime

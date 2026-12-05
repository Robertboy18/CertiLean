/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Box

/-!
# The explicit-boxing pass: input contract, scalar representations and casts

The specifications that the boxing proof starts from. `isScalarForExplicitBoxing` and
`typesEquivalentForExplicitBoxing` are public specifications of the private scalar
classifier and type-equivalence test of Lean's `explicitBoxing` pass.
`ExplicitBoxingLetReady`, `ExplicitBoxingCodeReady` and `ExplicitBoxingDeclReady` state
the pass's input contract: the forms it introduces itself (`box`, `unbox`) and those
added by later passes (`isShared`, object updates, reference counting, tag updates,
deletion) must be absent.

In the runtime model, `ScalarTypePath` and `ScalarRepresentation` describe how a scalar
is held at an impure type, either directly or boxed. `ScalarCastCompatible` and
`ExplicitCastEvaluation` capture the decision made by `castVarIfNeeded`.
`ExplicitCastPlan` and its `Evaluation` give the identity, box and unbox code shapes,
their `Exec` derivations, and the preservation of reads, well-formedness and scalar
representations. The module ends with source-side case typing of values
(`Value.CaseTypeCompatible`, `ValuesCaseTypeCompatible`) and the representations
accepted for a case discriminator (`Value.CaseRepresentation`).
-/

namespace LeanCodegen

open Lean
open Lean.Compiler.LCNF

/--
Public specification of the private scalar classifier used by Lean 4.35's
`explicitBoxing` pass.
-/
def isScalarForExplicitBoxing : Expr → Bool
  | ImpureType.float
  | ImpureType.float32
  | ImpureType.uint8
  | ImpureType.uint16
  | ImpureType.uint32
  | ImpureType.uint64
  | ImpureType.usize => true
  | _ => false

/--
Public specification of the private type-equivalence test used by Lean 4.35's
`explicitBoxing` pass.

Both definitions are pinned to `Lean.Compiler.LCNF.ExplicitBoxing` and
`Lean.Compiler.LCNF.Types` in the upstream revision recorded by this
repository.
-/
def typesEquivalentForExplicitBoxing (sourceType expectedType : Expr) : Bool :=
  (isScalarForExplicitBoxing sourceType ==
      isScalarForExplicitBoxing expectedType) &&
    (!isScalarForExplicitBoxing sourceType || sourceType == expectedType)

/--
The let-value forms accepted as input by Lean 4.35's
`explicitBoxing` pass.

The pass introduces `box` and `unbox` itself and runs before `isShared` is
introduced. Encountering any of those three forms reaches `unreachable!` in
the pinned implementation.
-/
def ExplicitBoxingLetReady : LetValue .impure → Prop
  | .lit _
  | .erased
  | .fvar _ _
  | .ctor _ _
  | .oproj _ _
  | .uproj _ _
  | .sproj _ _ _
  | .fap _ _
  | .pap _ _
  | .reset _ _
  | .reuse _ _ _ _ => True
  | .box _ _
  | .unbox _
  | .isShared _ => False

mutual

  /--
  The recursive syntax contract for `explicitBoxing`.

  Object updates, reference-count instructions, tag updates, and direct
  deletion are introduced by later passes. The pinned transformation treats
  them as unreachable at this point in the pipeline.
  -/
  inductive ExplicitBoxingCodeReady : Code .impure → Prop where
    | letDecl
        (hvalue : ExplicitBoxingLetReady decl.value)
        (hnext : ExplicitBoxingCodeReady next) :
        ExplicitBoxingCodeReady (.let decl next)
    | joinPoint
        (hbody : ExplicitBoxingCodeReady decl.value)
        (hnext : ExplicitBoxingCodeReady next) :
        ExplicitBoxingCodeReady (.jp decl next)
    | jump :
        ExplicitBoxingCodeReady (.jmp fvarId args)
    | cases
        (halts :
          ∀ alt ∈ caseInfo.alts.toList,
            ExplicitBoxingAltReady alt) :
        ExplicitBoxingCodeReady (.cases caseInfo)
    | return :
        ExplicitBoxingCodeReady (.return fvarId)
    | unreachable :
        ExplicitBoxingCodeReady (.unreach type)
    | usizeSet
        (hnext : ExplicitBoxingCodeReady next) :
        ExplicitBoxingCodeReady
          (.uset fvarId index valueId next)
    | scalarSet
        (hnext : ExplicitBoxingCodeReady next) :
        ExplicitBoxingCodeReady
          (.sset fvarId index offset valueId type next)

  inductive ExplicitBoxingAltReady : Alt .impure → Prop where
    | constructor
        (hcode : ExplicitBoxingCodeReady code) :
        ExplicitBoxingAltReady (.ctorAlt info code)
    | default
        (hcode : ExplicitBoxingCodeReady code) :
        ExplicitBoxingAltReady (.default code)

end

/-- The explicit-boxing input contract for a declaration value: `ExplicitBoxingCodeReady` for a code body, and no
condition for an `extern` value. -/
def ExplicitBoxingDeclValueReady : DeclValue .impure → Prop
  | .code code => ExplicitBoxingCodeReady code
  | .extern _ => True

/--
Input contract used by the boxing verification.

`DeclReady` supplies scope, arity, constructor, and accessor obligations.
`DeclValue.ExplicitBoxingInputReady` supplies the exact pass-ordering
contract corresponding to the pinned pass's `unreachable!` branches.
-/
structure ExplicitBoxingDeclReady
    (globals : GlobalInfo) (limits : RuntimeLimits)
    (decl : Decl .impure) : Prop where
  ready : DeclReady globals limits decl
  passOrder : ExplicitBoxingDeclValueReady decl.value

end LeanCodegen

namespace LeanCodegen

open Lean
open Lean.Compiler.LCNF

namespace Runtime

/-- `isScalarForExplicitBoxing` classifies the canonical impure type of every scalar as scalar. -/
@[simp]
theorem Scalar.impureType_isScalar (scalar : Scalar) :
    isScalarForExplicitBoxing scalar.impureType = true := by
  -- The classifier's match is unfolded at a variable name, so no string literal is decided.
  have key : ∀ s : String, (s = "Float" ∨ s = "Float32" ∨ s = "UInt8" ∨ s = "UInt16" ∨
      s = "UInt32" ∨ s = "UInt64" ∨ s = "USize") →
      isScalarForExplicitBoxing (.const (.str .anonymous s) []) = true := by
    intro s hs
    delta isScalarForExplicitBoxing isScalarForExplicitBoxing.match_1
      isScalarForExplicitBoxing._sparseCasesOn_1 isScalarForExplicitBoxing._sparseCasesOn_2
      isScalarForExplicitBoxing._sparseCasesOn_3
    dsimp only
    repeat' split
    all_goals first
      | (subst_vars; rfl)
      | (rcases hs with h | h | h | h | h | h | h <;> contradiction)
  cases scalar <;> exact key _ (by repeat (first | exact Or.inl rfl | refine Or.inr ?_ | rfl))

/--
A checked chain from a scalar's canonical impure type through the exact
type-equivalence decisions used by the pass.

Lean's expression equivalence test is opaque and does not export a theorem
identifying it with propositional equality. Retaining the decisions as
evidence keeps this relation constructive.
-/
inductive ScalarTypePath (scalar : Scalar) : Expr → Prop where
  | impureType :
      ScalarTypePath scalar scalar.impureType
  | equivalent
      (hsource : ScalarTypePath scalar sourceType)
      (hequivalent :
        typesEquivalentForExplicitBoxing sourceType expectedType = true) :
      ScalarTypePath scalar expectedType

/-- `isScalarForExplicitBoxing` classifies every type reached by a `ScalarTypePath` as scalar. -/
theorem ScalarTypePath.isScalar
    (hpath : ScalarTypePath scalar type) :
    isScalarForExplicitBoxing type = true := by
  induction hpath with
  | impureType =>
      exact Scalar.impureType_isScalar scalar
  | equivalent hsource hequivalent ih =>
      cases htarget :
          isScalarForExplicitBoxing _ with
      | false =>
          simp [typesEquivalentForExplicitBoxing, ih, htarget] at hequivalent
      | true =>
          rfl

/--
A scalar value represented at an impure LCNF type.

At a scalar type the value is held directly in a C scalar local. At an object
type it is a tagged value or heap object whose concrete unboxing recovers the
same scalar bit pattern.
-/
inductive ScalarRepresentation (byteOrder : ByteOrder)
    (type : Expr) (scalar : Scalar) (state : State) : Value → Prop where
  | direct
      (htype : ScalarTypePath scalar type) :
      ScalarRepresentation byteOrder type scalar state (.scalar scalar)
  | boxed
      (htype : isScalarForExplicitBoxing type = false)
      (hunbox :
        UnboxEvaluation byteOrder scalar.impureType
          value state state (.scalar scalar)) :
      ScalarRepresentation byteOrder type scalar state value

/--
The scalar-specific compatibility condition required by the cast
helper.

The final two disjuncts are the representation-changing cases. The first is
the exact no-cast test used by the pass.
-/
def ScalarCastCompatible
    (sourceType expectedType : Expr) (scalar : Scalar) : Prop :=
  typesEquivalentForExplicitBoxing sourceType expectedType = true ∨
    (sourceType = scalar.impureType ∧
      isScalarForExplicitBoxing expectedType = false) ∨
    (isScalarForExplicitBoxing sourceType = false ∧
      expectedType = scalar.impureType)

/--
Relational semantics of the decision made by `castVarIfNeeded`.

Fresh local generation and continuation insertion are handled by the later
code-level pass relation; this judgment isolates the value/state effect of the
selected cast.
-/
inductive ExplicitCastEvaluation (byteOrder : ByteOrder)
    (sourceType expectedType : Expr) :
    Value → State → State → Value → Prop where
  | identity
      (hequivalent :
        typesEquivalentForExplicitBoxing sourceType expectedType = true) :
      ExplicitCastEvaluation byteOrder sourceType expectedType
        value state state value
  | box
      (hnotEquivalent :
        typesEquivalentForExplicitBoxing sourceType expectedType = false)
      (hexpected : isScalarForExplicitBoxing expectedType = false)
      (hbox :
        BoxEvaluation byteOrder sourceType input state state' result) :
      ExplicitCastEvaluation byteOrder sourceType expectedType
        input state state' result
  | unbox
      (hnotEquivalent :
        typesEquivalentForExplicitBoxing sourceType expectedType = false)
      (hexpected : isScalarForExplicitBoxing expectedType = true)
      (hunbox :
        UnboxEvaluation byteOrder expectedType
          input state state result) :
      ExplicitCastEvaluation byteOrder sourceType expectedType
        input state state result

/-- A scalar representation at `sourceType` is also one at `expectedType` when
`typesEquivalentForExplicitBoxing sourceType expectedType = true`. -/
theorem ScalarRepresentation.of_typesEqvForBoxing
    (hrepresentation :
      ScalarRepresentation byteOrder sourceType scalar state value)
    (hequivalent :
      typesEquivalentForExplicitBoxing sourceType expectedType = true) :
    ScalarRepresentation byteOrder expectedType scalar state value := by
  cases hrepresentation with
  | direct htype =>
      exact .direct (.equivalent htype hequivalent)
  | boxed hsource hunbox =>
      have hexpected :
          isScalarForExplicitBoxing expectedType = false := by
        simpa [typesEquivalentForExplicitBoxing, hsource] using hequivalent
      exact .boxed hexpected hunbox

/--
Every compatible scalar representation has a concrete execution of the cast
selected by the helper, and the result represents the same scalar.
-/
theorem ScalarRepresentation.cast_exists
    (hrepresentation :
      ScalarRepresentation byteOrder sourceType scalar state input)
    (hcompatible :
      ScalarCastCompatible sourceType expectedType scalar) :
    ∃ state' result,
      ExplicitCastEvaluation byteOrder sourceType expectedType
        input state state' result ∧
      ScalarRepresentation byteOrder expectedType scalar state' result := by
  rcases hcompatible with
    hequivalent | ⟨hsource, hexpected⟩ |
      ⟨hsource, hexpected⟩
  · exact
      ⟨state, input, .identity hequivalent,
        hrepresentation.of_typesEqvForBoxing hequivalent⟩
  · subst sourceType
    cases hrepresentation with
    | direct _ =>
        obtain ⟨state', result, hbox⟩ :=
          BoxEvaluation.total byteOrder scalar state
        have hnotEquivalent :
            typesEquivalentForExplicitBoxing
              scalar.impureType expectedType = false := by
          simp [typesEquivalentForExplicitBoxing, hexpected]
        exact
          ⟨state', result,
            .box hnotEquivalent hexpected hbox,
            .boxed hexpected hbox.unbox⟩
    | boxed hscalar _ =>
        simp at hscalar
  · subst expectedType
    cases hrepresentation with
    | direct htype =>
        have hscalar := htype.isScalar
        rw [hsource] at hscalar
        contradiction
    | boxed _ hunbox =>
        have hnotEquivalent :
            typesEquivalentForExplicitBoxing
              sourceType scalar.impureType = false := by
          simp [typesEquivalentForExplicitBoxing, hsource]
        exact
          ⟨state, .scalar scalar,
            .unbox hnotEquivalent (Scalar.impureType_isScalar scalar)
              hunbox,
            .direct .impureType⟩

/-- A state-preserving `UnboxEvaluation` in `state` remains one in `state.write fvarId value`. -/
theorem UnboxEvaluation.write
    (hunbox :
      UnboxEvaluation byteOrder type input state state result) :
    UnboxEvaluation byteOrder type input
      (state.write fvarId value) (state.write fvarId value) result := by
  cases hunbox with
  | uint8 =>
      exact .uint8
  | uint16 =>
      exact .uint16
  | uint32 =>
      exact .uint32
  | uint64 hlookup htag hpayload hbytes =>
      exact .uint64
        (by simpa [State.write] using hlookup)
        htag hpayload hbytes
  | usize hlookup htag hpayload =>
      exact .usize
        (by simpa [State.write] using hlookup)
        htag hpayload
  | float hlookup htag hpayload hbytes =>
      exact .float
        (by simpa [State.write] using hlookup)
        htag hpayload hbytes
  | float32 hlookup htag hpayload hbytes =>
      exact .float32
        (by simpa [State.write] using hlookup)
        htag hpayload hbytes

/-- A `ScalarRepresentation` in `state` remains one in `state.write fvarId value`. -/
theorem ScalarRepresentation.write
    (hrepresentation :
      ScalarRepresentation byteOrder type scalar state input) :
    ScalarRepresentation byteOrder type scalar
      (state.write fvarId value) input := by
  cases hrepresentation with
  | direct htype =>
      exact .direct htype
  | boxed htype hunbox =>
      exact .boxed htype hunbox.write

/--
An exact heap extension transports every existing scalar representation.

Direct scalar locals are heap-independent. Boxed representations use only
the heap object witnessed by their unboxing derivation.
-/
theorem ScalarRepresentation.transport_heap
    (hrepresentation :
      ScalarRepresentation byteOrder type scalar state input)
    (hheap :
      ∀ address object,
        state.heap address = some object →
          state'.heap address = some object) :
    ScalarRepresentation byteOrder type scalar state' input := by
  cases hrepresentation with
  | direct htype =>
      exact .direct htype
  | boxed htype hunbox =>
      exact .boxed htype (hunbox.transport_heap hheap)

/--
The three code shapes selected by the ordinary branch of
`castVarIfNeeded`.

`castId` is the fresh local allocated by the compiler when a cast is needed.
The expensive-constant auxiliary-declaration path is verified separately.
-/
inductive ExplicitCastPlan
    (sourceId castId : FVarId) (sourceType expectedType : Expr) where
  | identity
      (hequivalent :
        typesEquivalentForExplicitBoxing sourceType expectedType = true)
  | box
      (hnotEquivalent :
        typesEquivalentForExplicitBoxing sourceType expectedType = false)
      (hexpected :
        isScalarForExplicitBoxing expectedType = false)
  | unbox
      (hnotEquivalent :
        typesEquivalentForExplicitBoxing sourceType expectedType = false)
      (hexpected :
        isScalarForExplicitBoxing expectedType = true)

/-- The local holding the cast's output: `sourceId` for the identity plan, `castId` for a box or unbox. -/
def ExplicitCastPlan.outputId :
    ExplicitCastPlan sourceId castId sourceType expectedType → FVarId
  | .identity _ => sourceId
  | .box _ _ | .unbox _ _ => castId

/-- The local written by the cast fragment: none for the identity plan, `castId` for a box or unbox. -/
def ExplicitCastPlan.writeId? :
    ExplicitCastPlan sourceId castId sourceType expectedType →
      Option FVarId
  | .identity _ => none
  | .box _ _ | .unbox _ _ => some castId

/-- Prefix `next` with the plan's cast code: nothing for the identity plan, otherwise a let binding `castId` at type
`expectedType` to a `box` (of type `sourceType`) or an `unbox` of `sourceId`. -/
def ExplicitCastPlan.wrap
    (next : Code .impure) :
    ExplicitCastPlan sourceId castId sourceType expectedType →
      Code .impure
  | .identity _ => next
  | .box _ _ =>
      .let {
        fvarId := castId
        binderName := .anonymous
        type := expectedType
        value := .box sourceType sourceId
      } next
  | .unbox _ _ =>
      .let {
        fvarId := castId
        binderName := .anonymous
        type := expectedType
        value := .unbox sourceId
      } next

/-- Concrete state transition performed by an ordinary cast fragment. -/
inductive ExplicitCastPlan.Evaluation (byteOrder : ByteOrder)
    {sourceId castId : FVarId} {sourceType expectedType : Expr} :
    ExplicitCastPlan sourceId castId sourceType expectedType →
      State → State → Value → Prop where
  | identity
      (hread : state.read sourceId = some input) :
      Evaluation byteOrder (.identity hequivalent) state state input
  | box
      (hread : state.read sourceId = some input)
      (hbox :
        BoxEvaluation byteOrder sourceType input state state' result) :
      Evaluation byteOrder (.box hnotEquivalent hexpected)
        state (state'.write castId result) result
  | unbox
      (hread : state.read sourceId = some input)
      (hunbox :
        UnboxEvaluation byteOrder expectedType
          input state state result) :
      Evaluation byteOrder (.unbox hnotEquivalent hexpected)
        state (state.write castId result) result

/-- After the evaluation of a cast plan, the final state reads the output value at `plan.outputId`. -/
theorem ExplicitCastPlan.Evaluation.output_read
    (hevaluation :
      ExplicitCastPlan.Evaluation byteOrder plan
        state finalState output) :
    finalState.read plan.outputId = some output := by
  cases hevaluation with
  | identity hread =>
      exact hread
  | box _ _ =>
      simp [ExplicitCastPlan.outputId, State.write, State.read]
  | unbox _ _ =>
      simp [ExplicitCastPlan.outputId, State.write, State.read]

/-- The evaluation of a cast plan leaves the read of `candidateId` unchanged when its name differs from the name of the
local in `plan.writeId?`, if any. -/
theorem ExplicitCastPlan.Evaluation.preserves_read
    (hevaluation :
      ExplicitCastPlan.Evaluation byteOrder plan
        state finalState output)
    (havoid :
      ∀ writeId,
        plan.writeId? = some writeId →
          candidateId.name ≠ writeId.name) :
    finalState.read candidateId = state.read candidateId := by
  cases hevaluation with
  | identity =>
      rfl
  | box _ hbox =>
      rw [State.read_write_of_name_ne
        _ _ _ _ (havoid _ rfl)]
      cases hbox <;> rfl
  | unbox =>
      exact State.read_write_of_name_ne
        _ _ _ _ (havoid _ rfl)

/--
Generated casts preserve all scalar representations that existed before the
fragment.

The only heap-changing branch is allocating boxing. Its fresh allocation
preserves every prior heap object, and the final local write does not change
the heap.
-/
theorem ExplicitCastPlan.Evaluation.preserves_scalarRepresentation
    (hevaluation :
      ExplicitCastPlan.Evaluation byteOrder plan
        state finalState output)
    (hstate :
      state.WellFormed RuntimeLimits.lean64)
    (hrepresentation :
      ScalarRepresentation byteOrder type scalar state input) :
    ScalarRepresentation byteOrder type scalar finalState input := by
  cases hevaluation with
  | identity =>
      exact hrepresentation
  | box _ hbox =>
      exact
        (hrepresentation.transport_heap
          (hbox.preserves_heap hstate)).write
  | unbox =>
      exact hrepresentation.write

/-- The evaluation of a cast plan preserves `State.WellFormed RuntimeLimits.lean64`. -/
theorem ExplicitCastPlan.Evaluation.preserves_wellFormed
    (hevaluation :
      ExplicitCastPlan.Evaluation byteOrder plan
        state finalState output)
    (hstate :
      state.WellFormed RuntimeLimits.lean64) :
    finalState.WellFormed RuntimeLimits.lean64 := by
  cases hevaluation with
  | identity =>
      exact hstate
  | box _ hbox =>
      exact (hbox.preserves_wellFormed hstate).write _ _
  | unbox =>
      exact hstate.write _ _

/-- If the cast plan evaluates from `state` to `continuationState` and `next` executes from `continuationState` to
`result`, then `plan.wrap next` executes from `state` to `result` in the concrete-boxing model. -/
theorem ExplicitCastPlan.Evaluation.toExec
    {primitives : Primitives}
    {sourceId castId : FVarId}
    {sourceType expectedType : Expr}
    {plan :
      ExplicitCastPlan sourceId castId sourceType expectedType}
    {state continuationState : State}
    {output : Value}
    {joins : JoinEnv}
    {next : Code .impure}
    {result : ExecResult (model primitives.withConcreteBoxing)}
    (hevaluation :
      ExplicitCastPlan.Evaluation primitives.byteOrder
        plan state continuationState output)
    (hnext :
      Exec (model primitives.withConcreteBoxing) joins
        continuationState next result) :
    Exec (model primitives.withConcreteBoxing) joins state
      (plan.wrap next) result := by
  cases hevaluation with
  | identity hread =>
      exact hnext
  | box hread hbox =>
      exact .letStep (.box hread hbox) hnext
  | unbox hread hunbox =>
      exact .letStep (.unbox hread hunbox) hnext

/-- If the cast plan evaluates from `state` to `finalState` with output `output`, then
`plan.wrap (.return plan.outputId)` returns `output` in `finalState` in the concrete-boxing model. -/
theorem ExplicitCastPlan.Evaluation.toReturnExec
    {primitives : Primitives}
    (hevaluation :
      ExplicitCastPlan.Evaluation primitives.byteOrder
        plan state finalState output) :
    Exec (model primitives.withConcreteBoxing) joins state
      (plan.wrap (.return plan.outputId))
      (.returned output finalState) := by
  apply hevaluation.toExec
  exact .return hevaluation.output_read

/-- If the cast plan evaluates to `valueState` with output `value`, the `usizeSet` of `value` into the object read at
`objectId` there yields `setState`, and `next` executes from `setState` to `result`, then the plan wrapped around
`.uset objectId index plan.outputId next` executes from `state` to `result`. -/
theorem ExplicitCastPlan.Evaluation.toUSizeSetExec
    {primitives : Primitives}
    {result : ExecResult (model primitives.withConcreteBoxing)}
    (hevaluation :
      ExplicitCastPlan.Evaluation primitives.byteOrder
        plan state valueState value)
    (hobject :
      valueState.read objectId = some object)
    (hset :
      (model primitives.withConcreteBoxing).usizeSet
        object index value valueState setState)
    (hnext :
      Exec (model primitives.withConcreteBoxing) joins
        setState next result) :
    Exec (model primitives.withConcreteBoxing) joins state
      (plan.wrap <|
        .uset objectId index plan.outputId next)
      result := by
  apply hevaluation.toExec
  exact .usizeSet hobject hevaluation.output_read hset hnext

/-- If the cast plan evaluates to `valueState` with output `value`, the `scalarSet` of `value` into the object read at
`objectId` there yields `setState`, and `next` executes from `setState` to `result`, then the plan wrapped around
`.sset objectId index offset plan.outputId type next` executes from `state` to `result`. -/
theorem ExplicitCastPlan.Evaluation.toScalarSetExec
    {primitives : Primitives}
    {result : ExecResult (model primitives.withConcreteBoxing)}
    (hevaluation :
      ExplicitCastPlan.Evaluation primitives.byteOrder
        plan state valueState value)
    (hobject :
      valueState.read objectId = some object)
    (hset :
      (model primitives.withConcreteBoxing).scalarSet
        object index offset value type valueState setState)
    (hnext :
      Exec (model primitives.withConcreteBoxing) joins
        setState next result) :
    Exec (model primitives.withConcreteBoxing) joins state
      (plan.wrap <|
        .sset objectId index offset plan.outputId type next)
      result := by
  apply hevaluation.toExec
  exact .scalarSet hobject hevaluation.output_read hset hnext

/--
The scalar typing information required to simulate one fixed cast plan.

The type environment establishes these facts when it constructs
the plan. In particular, an unbox source must use an object representation;
otherwise two distinct scalar C types could reach the same syntactic branch
without representing the same runtime bits.
-/
def ExplicitCastPlan.ScalarCompatible
    {sourceId castId : FVarId}
    {sourceType expectedType : Expr}
    (plan :
      ExplicitCastPlan sourceId castId sourceType expectedType)
    (scalar : Scalar) : Prop :=
  match plan with
  | .identity _ => True
  | .box _ _ => sourceType = scalar.impureType
  | .unbox _ _ =>
      isScalarForExplicitBoxing sourceType = false ∧
        expectedType = scalar.impureType

/--
A fixed cast plan preserves the represented scalar bit pattern.

Unlike `fragment_exists`, this theorem does not choose a plan. It validates
the exact identity, box, or unbox branch already carried by the recursive
transformation certificate.
-/
theorem ExplicitCastPlan.scalar_evaluation_exists
    {sourceId castId : FVarId}
    {sourceType expectedType : Expr}
    {plan :
      ExplicitCastPlan sourceId castId sourceType expectedType}
    (hread : state.read sourceId = some input)
    (hrepresentation :
      ScalarRepresentation byteOrder sourceType scalar state input)
    (hcompatible : plan.ScalarCompatible scalar) :
    ∃ finalState output,
      ExplicitCastPlan.Evaluation byteOrder plan
        state finalState output ∧
      ScalarRepresentation byteOrder expectedType scalar
        finalState output := by
  cases plan with
  | identity hequivalent =>
      exact
        ⟨state, input, .identity hread,
          hrepresentation.of_typesEqvForBoxing hequivalent⟩
  | box hnotEquivalent hexpected =>
      simp only [ExplicitCastPlan.ScalarCompatible] at hcompatible
      subst sourceType
      cases hrepresentation with
      | direct htype =>
          obtain ⟨valueState, output, hbox⟩ :=
            BoxEvaluation.total byteOrder scalar state
          exact
            ⟨valueState.write castId output, output,
              .box hread hbox,
              .boxed hexpected hbox.unbox.write⟩
      | boxed hscalar _ =>
          have hdirect := Scalar.impureType_isScalar scalar
          rw [hscalar] at hdirect
          contradiction
  | unbox hnotEquivalent hexpected =>
      rcases hcompatible with ⟨hsource, htarget⟩
      subst expectedType
      cases hrepresentation with
      | direct htype =>
          have hdirect := htype.isScalar
          rw [hsource] at hdirect
          contradiction
      | boxed _ hunbox =>
          exact
            ⟨state.write castId (.scalar scalar), .scalar scalar,
              .unbox hread hunbox,
              .direct .impureType⟩

/--
Every compatible scalar representation selects an ordinary cast
fragment whose concrete execution preserves the represented scalar.
-/
theorem ScalarRepresentation.fragment_exists
    (hread : state.read sourceId = some input)
    (hrepresentation :
      ScalarRepresentation byteOrder sourceType scalar state input)
    (hcompatible :
      ScalarCastCompatible sourceType expectedType scalar) :
    ∀ castId : FVarId,
      ∃ plan :
          ExplicitCastPlan sourceId castId sourceType expectedType,
        ∃ continuationState output,
        ExplicitCastPlan.Evaluation byteOrder plan
          state continuationState output ∧
        ScalarRepresentation byteOrder expectedType scalar
          continuationState output := by
  intro castId
  obtain ⟨state', output, hevaluation, hrepresentation'⟩ :=
    hrepresentation.cast_exists hcompatible
  cases hevaluation with
  | identity hequivalent =>
      exact
        ⟨.identity hequivalent, state, input,
          .identity hread, hrepresentation'⟩
  | box hnotEquivalent hexpected hbox =>
      exact
        ⟨.box hnotEquivalent hexpected, state'.write castId output, output,
          .box hread hbox, hrepresentation'.write⟩
  | unbox hnotEquivalent hexpected hunbox =>
      exact
        ⟨.unbox hnotEquivalent hexpected, state.write castId output, output,
          .unbox hread hunbox, hrepresentation'.write⟩

end Runtime

end LeanCodegen

namespace LeanCodegen

open Lean

open Lean.Compiler.LCNF

namespace Runtime

/--
The source-side typing fact needed to observe a case tag.

Tagged immediates and heap pointers already use the object observation path.
Direct scalars additionally record the exact scalar/type path used by
explicit boxing. This deliberately states only what case lowering
needs; the generic runtime model does not attempt a whole-language value
typing theorem.
-/
inductive Value.CaseTypeCompatible (type : Expr) : Value → Prop where
  | tagged (payload : Nat) :
      Value.CaseTypeCompatible type (.tagged payload)
  | heap (address : Address) :
      Value.CaseTypeCompatible type (.heap address)
  | scalar
      (value : Scalar)
      (htype : ScalarTypePath value type) :
      Value.CaseTypeCompatible type (.scalar value)

/--
Pointwise source-side case typing for an argument list.

Join entry uses this certificate when the source execution rebinds evaluated
arguments to the join's parameters. Target-side boxing remains tracked by the
separate explicit-value relation.
-/
inductive ValuesCaseTypeCompatible : List Expr → List Value → Prop where
  | nil :
      ValuesCaseTypeCompatible [] []
  | cons
      (hhead :
        sourceHead.CaseTypeCompatible sourceType)
      (htail :
        ValuesCaseTypeCompatible sourceTypes sourceTail) :
      ValuesCaseTypeCompatible
        (sourceType :: sourceTypes)
        (sourceHead :: sourceTail)

/-- A scalar is case-compatible with its canonical impure type. -/
theorem Scalar.caseTypeCompatible
    (scalar : Scalar) :
    (Value.scalar scalar).CaseTypeCompatible scalar.impureType :=
  .scalar scalar .impureType

/-- The pass's no-cast type equivalence preserves source-side case typing. -/
theorem Value.CaseTypeCompatible.of_typesEquivalent
    {sourceType targetType : Expr}
    {value : Value}
    (htyped :
      value.CaseTypeCompatible sourceType)
    (hequivalent :
      typesEquivalentForExplicitBoxing sourceType targetType = true) :
    value.CaseTypeCompatible targetType := by
  cases htyped with
  | tagged payload =>
      exact .tagged payload
  | heap address =>
      exact .heap address
  | scalar scalar htype =>
      exact .scalar scalar (.equivalent htype hequivalent)

/--
The runtime representations accepted for a case discriminator.

Object values use the mapped-heap correspondence. A scalar target type forces
the scalar branch of `ExplicitValueRelation` to be direct, so the source and
target contain the same scalar value.
-/
def Value.CaseRepresentation (targetType : Expr) (value : Value) : Prop :=
  value.IsObject ∨
    isScalarForExplicitBoxing targetType = true

/-- Case typing entails the representation required by case lowering. -/
theorem Value.CaseTypeCompatible.caseRepresentation
    {type : Expr}
    {value : Value}
    (hconforms : Value.CaseTypeCompatible type value) :
    Value.CaseRepresentation type value := by
  cases hconforms with
  | tagged =>
      exact Or.inl trivial
  | heap =>
      exact Or.inl trivial
  | scalar _ htype =>
      exact Or.inr htype.isScalar

/--
A value compatible with a non-scalar type has an object runtime
representation.
-/
theorem Value.CaseTypeCompatible.isObject_of_nonScalar
    {type : Expr}
    {value : Value}
    (hconforms : Value.CaseTypeCompatible type value)
    (hnonScalar :
      isScalarForExplicitBoxing type = false) :
    value.IsObject := by
  cases hconforms with
  | tagged | heap =>
      trivial
  | scalar _ htype =>
      have hscalar := htype.isScalar
      rw [hnonScalar] at hscalar
      contradiction

end Runtime

end LeanCodegen

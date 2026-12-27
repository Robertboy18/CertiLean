/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.ShapedValidate
public import CertiLean.Simulation.Concrete.Heap.Call.BelowNext

import all Lean.Compiler.LCNF.Basic

/-!
# Object `cases` on a field of a parameter

The shaped route (`ShapedBodyReady`) reads the tag of an object `cases` from the shape that the
shape context claims for the discriminant, and the entry premise `ParametersShaped` gives that
shape only to parameters. A body such as `match p.1 with | [] => true | _ => false` projects the
discriminant out of a parameter first (`let y := proj[0] p`), and a projection's destination has
no shape in `ShapedBodyReady`.

This module carries shapes through projections. A claim of a local is a path of object fields and
a shape (`ClaimContext`): following the fields of the path from the local's value through
constructor objects of the heap reaches a value of that shape (`PathShaped`). The invariant
`FieldInvariant shapes claims` is `HeapInvariant shapes` and every local meets its claims
(`LocalsClaimed`). A `let y := proj[i] x` keeps it when the shape claimed for `y` is claimed for
`x` at the path `[i]` and each claim of `y` at a path `q` is one of `x` at `i :: q`
(`projectionClaimed`, `fieldInvariant_letPreserves_projection`): the projection keeps the heap
and reads field `i` of the object of `x`.

* `FieldShapedBodyReady`: projections with such claims and `cases` on bytes lowered to a C `if`
  (`LocatedRecursiveWith.scalarIf`), then bodies of `ShapedBodyReady`;
* `FieldShapedBodyReady.framedLocatedRecursiveOn`: its framed simulation on the states of
  `FieldInvariant` (`LocatedRecursiveWith.of_imp` weakens the simulation of the shaped body);
* `FieldShapedCallRefines` and `FieldShapedBodyReady.fieldShapedCallRefines`: the claim (compiler IR → C refinement,
  refinement) of a call-free body in the model of its closed calls, from typed arguments with the
  parameter shapes, whose fields meet the parameter claims (`ParametersClaimed`);
* `BodyModule.validateFieldShaped` and `BodyModule.validateFieldShaped_sound`: the validator, a
  `value` witness on a projection with `projectionClaimed`, an `objectTag` witness on a `cases` on a
  byte with `checkCases`, and `BodyModule.validateShaped` elsewhere.

All results are for every program, runtime, shape context, claim context and generated callee.
-/

@[expose] public section

namespace CertiLean.Simulation.Concrete.Heap

open Lean
open Lean.Compiler.LCNF
open CertiLean

/-! ## Claims on fields -/

/-- `PathShaped heap shape path value`: following the object fields `path` from `value` through
constructor objects of `heap` reaches a value of the shape `shape`. A step that does not reach an
object of `heap` with a constructor payload and the field imposes nothing. -/
def PathShaped (heap : CertiLean.Runtime.Heap) (shape : ObjectShape) :
    List Nat → CertiLean.Runtime.Value → Prop
  | [], value => shape.Holds heap value
  | index :: path, value =>
      ∀ ⦃address object objectFields usizeFields scalarBytes field⦄,
        value = .heap address → heap address = some object →
        object.payload = .constructor objectFields usizeFields scalarBytes →
        objectFields[index]? = some field → PathShaped heap shape path field

/-- The address of an object of `heap` with a constructor payload whose field `index` follows
`path` to a value of the shape `shape` follows `index :: path` to it. -/
theorem PathShaped.field {heap : CertiLean.Runtime.Heap} {shape : ObjectShape} {path : List Nat}
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    {objectFields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8} {index : Nat} {field : CertiLean.Runtime.Value}
    (lookup : heap address = some object)
    (payload : object.payload = .constructor objectFields usizeFields scalarBytes)
    (found : objectFields[index]? = some field) (shaped : PathShaped heap shape path field) :
    PathShaped heap shape (index :: path) (.heap address) := by
  intro _ _ _ _ _ _ same lookup' payload' found'
  cases same
  rw [lookup] at lookup'
  cases lookup'
  rw [payload] at payload'
  cases payload'
  rw [found] at found'
  cases found'
  exact shaped

/-- A claim context: for each local, paths of object fields from its value and the shapes of the
values they reach. -/
abbrev ClaimContext := FVarId → List (List Nat × ObjectShape)

/-- `Claimed heap claims value`: `value` meets every claim of `claims` in `heap`. -/
def Claimed (heap : CertiLean.Runtime.Heap) (claims : List (List Nat × ObjectShape))
    (value : CertiLean.Runtime.Value) : Prop :=
  ∀ path shape, (path, shape) ∈ claims → PathShaped heap shape path value

/-- `LocalsClaimed claims heap state`: every local of `state` meets, in `heap`, the claims of
`claims` for it. -/
def LocalsClaimed (claims : ClaimContext) (heap : CertiLean.Runtime.Heap)
    (state : CertiLean.Runtime.State) : Prop :=
  ∀ ⦃localId : FVarId⦄ ⦃value : CertiLean.Runtime.Value⦄,
    state.read localId = some value → Claimed heap (claims localId) value

/-- Writing a value that meets the claims of the written local keeps the locals' claims. -/
theorem LocalsClaimed.write {claims : ClaimContext} {heap : CertiLean.Runtime.Heap}
    {state : CertiLean.Runtime.State} {written : FVarId} {value : CertiLean.Runtime.Value}
    (locals : LocalsClaimed claims heap state) (claimed : Claimed heap (claims written) value) :
    LocalsClaimed claims heap (state.write written value) := by
  intro localId found read
  rw [Runtime.State.read_write] at read
  split at read
  · rename_i same
    cases read
    cases CertiLean.EmitC.SemanticBridge.fvarId_eq_of_name_eq same
    exact claimed
  · exact locals read

/-- `ParametersClaimed claims heap parameters arguments`: position by position, each argument
meets the claims of `claims` for its parameter. Extra parameters or arguments impose nothing. -/
def ParametersClaimed (claims : ClaimContext) (heap : CertiLean.Runtime.Heap) :
    List (Param .impure) → List CertiLean.Runtime.Value → Prop
  | parameter :: parameters, argument :: arguments =>
      Claimed heap (claims parameter.fvarId) argument ∧
        ParametersClaimed claims heap parameters arguments
  | _, _ => True

/-- Every argument list meets the claim context without claims. -/
theorem ParametersClaimed.empty (heap : CertiLean.Runtime.Heap) :
    ∀ (parameters : List (Param .impure)) (arguments : List CertiLean.Runtime.Value),
      ParametersClaimed (fun _ => []) heap parameters arguments
  | _ :: parameters, _ :: arguments =>
      ⟨fun _ _ member => (nomatch member), ParametersClaimed.empty heap parameters arguments⟩
  | [], _ | _ :: _, [] => trivial

/-- Binding arguments that meet the parameter claims (`ParametersClaimed`) from a state whose
locals meet their claims gives a state whose locals meet their claims, in the same heap. -/
theorem LocalsClaimed.bindParams {primitives : CertiLean.Runtime.Primitives}
    {claims : ClaimContext} {heap : CertiLean.Runtime.Heap} :
    ∀ {parameters : List (Param .impure)} {arguments : List CertiLean.Runtime.Value}
      {state entryState : CertiLean.Runtime.State},
      CertiLean.bindParams (CertiLean.Runtime.model primitives) parameters arguments state =
        some entryState →
      ParametersClaimed claims heap parameters arguments →
      LocalsClaimed claims heap state → LocalsClaimed claims heap entryState
  | [], [], _, _, bound, _, locals => by
      simp only [CertiLean.bindParams] at bound
      cases bound
      exact locals
  | [], _ :: _, _, _, bound, _, _ => by simp [CertiLean.bindParams] at bound
  | _ :: _, [], _, _, bound, _, _ => by simp [CertiLean.bindParams] at bound
  | _ :: _, _ :: _, _, _, bound, claimed, locals => by
      simp only [CertiLean.bindParams] at bound
      exact LocalsClaimed.bindParams bound claimed.2 (locals.write claimed.1)

/-- `FieldInvariant shapes claims state`: the heap-shape invariant `HeapInvariant shapes`, and
every local of `state` meets the claims of `claims` for it in its heap. -/
structure FieldInvariant (shapes : ShapeContext) (claims : ClaimContext)
    (state : CertiLean.Runtime.State) : Prop where
  /-- The heap-shape invariant. -/
  heapInvariant : HeapInvariant shapes state
  /-- Every local meets its claims. -/
  localsClaimed : LocalsClaimed claims state.heap state

/-- **Entry.** Binding arguments with the parameter shapes (`ParametersShaped`) that meet the
parameter claims (`ParametersClaimed`) in the fresh frame `CertiLean.Source.Model.enter state` of
a state whose objects lie below `next` gives a state with the invariant. -/
theorem FieldInvariant.bindParams_enter {primitives : CertiLean.Runtime.Primitives}
    {shapes : ShapeContext} {claims : ClaimContext} {parameters : List (Param .impure)}
    {arguments : List CertiLean.Runtime.Value} {state entryState : CertiLean.Runtime.State}
    (shaped : ParametersShaped shapes state.heap parameters arguments)
    (claimed : ParametersClaimed claims state.heap parameters arguments)
    (below : state.HeapBelowNext)
    (bound : CertiLean.bindParams (CertiLean.Runtime.model primitives) parameters arguments
      (CertiLean.Source.Model.enter state) = some entryState) :
    FieldInvariant shapes claims entryState := by
  refine ⟨HeapInvariant.bindParams_enter shaped below bound, ?_⟩
  rw [(CertiLean.Runtime.State.heap_next_of_bindParams bound).1]
  exact LocalsClaimed.bindParams (state := CertiLean.Source.Model.enter state) bound claimed
    (fun _ _ read => nomatch read)

/-- `projectionClaimed shapes claims destination index object`: the shape that `shapes` claims for
`destination`, if any, is claimed for `object` at the path `[index]` or follows from the shape of
`object` (`fieldShape`: a tree shape at a recursive position), and every claim of `destination`
at a path `path` is one of `object` at `index :: path`: the claims of a
`let destination := proj[index] object`. -/
def projectionClaimed (shapes : ShapeContext) (claims : ClaimContext) (destination : FVarId)
    (index : Nat) (object : FVarId) : Bool :=
  (match shapes destination with
    | none => true
    | some shape =>
        (claims object).contains ([index], shape) ||
          ShapeImplies (fieldShape (shapes object) index) (some shape)) &&
    (claims destination).all fun claim => (claims object).contains (index :: claim.1, claim.2)

/-- A `let y := proj[index] x` (`oproj`) whose claims follow from those of `x`
(`projectionClaimed`) preserves `FieldInvariant`: the projection keeps the state and reads field
`index` of the constructor object of `x`, which has the shape claimed for `y` and meets the claims
of `y`. -/
theorem fieldInvariant_letPreserves_projection {primitives : CertiLean.Runtime.Primitives}
    {shapes : ShapeContext} {claims : ClaimContext} {declaration : LetDecl .impure} {index : Nat}
    {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (claimed : projectionClaimed shapes claims declaration.fvarId index objectId = true) :
    CertiLean.CompCert.V318.Concrete.Runtime.LetPreserves (FieldInvariant shapes claims)
      primitives declaration := by
  intro state evaluatedState value holds evaluation
  rw [valueShape] at evaluation
  obtain ⟨object, read, projection⟩ :=
    (CertiLean.EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
  simp only [projectionClaimed, Bool.and_eq_true, List.all_eq_true] at claimed
  obtain ⟨destinationShape, destinationClaims⟩ := claimed
  have objectClaimed : Claimed state.heap (claims objectId) object := holds.localsClaimed read
  have fieldShaped := Shaped.field (holds.heapInvariant.localsShaped read) projection
  cases projection with
  | constructor lookup payload field =>
    refine ⟨holds.heapInvariant.write ?_, holds.localsClaimed.write ?_⟩
    · intro required found
      rw [found, Bool.or_eq_true] at destinationShape
      rcases destinationShape with contained | implied
      · exact objectClaimed _ _ (List.mem_of_elem_eq_true contained) rfl lookup payload field
      · exact Shaped.implies implied fieldShaped required rfl
    · intro path shape member
      exact objectClaimed _ _ (List.mem_of_elem_eq_true (destinationClaims _ member)) rfl lookup
        payload field

end CertiLean.Simulation.Concrete.Heap

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.GeneratedMain
open CertiLean.Simulation.Concrete.Heap

/-- A simulation on the source states of `invariant` is one on the states of every stronger
invariant `stronger`. -/
theorem LocatedRecursiveWith.of_imp
    {frame : Option RootFrame} {invariant stronger : Runtime.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (implies : ∀ state, stronger state → invariant state)
    (recursive :
      LocatedRecursiveWith frame (some invariant) program runtime primitives projectionIds
        directContext lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult resultRelation code clightTail root) :
    LocatedRecursiveWith frame (some stronger) program runtime primitives projectionIds
      directContext lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation code clightTail root :=
  LocatedRecursiveWith.intro fun premises located typed holds extension preserved execution =>
    recursive.elim premises located typed (implies _ holds) extension preserved execution

/--
**Bodies with object `cases` on fields of their parameters.** `FieldShapedBodyReady … shapes claims
code` certifies `code` as

* a body certified by `ShapedBodyReady` at the shapes `shapes`;
* or a `let y := proj[i] x` of an object field, with the facts of the `projection` constructor of
  `ShapedBodyReady`, whose shape and claims follow from the claims of `x`
  (`projectionClaimed shapes claims`), followed by a certified body;
* or a `cases` on a local of type `UInt8` that the emitter lowers to a C `if`
  (`caseAlternativesUseSwitch alternatives = false`), each of whose arms is certified.
-/
inductive FieldShapedBodyReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (shapes : ShapeContext)
    (claims : ClaimContext) :
    Code .impure → Prop where
  | shaped
      {code : Code .impure}
      (ready :
        ShapedBodyReady certified program runtime projectionIds P primitives functions callee
          shapes code) :
      FieldShapedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes claims code
  | projection
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {index : Nat}
      {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (claimed : projectionClaimed shapes claims declaration.fvarId index objectId = true)
      (nextReady :
        FieldShapedBodyReady certified program runtime projectionIds P primitives functions
          callee shapes claims next) :
      FieldShapedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes claims (.let declaration next)
  | scalarIf
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        callee.directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alternative ∈ alternatives,
          FieldShapedBodyReady certified program runtime projectionIds P primitives functions
            callee shapes claims alternative.getCode) :
      FieldShapedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes claims (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))

/-- `FieldShapedCallRefines program runtime projectionIds primitives shapes claims function
declaration code`: every run of `code` from the binding of typed arguments that have the
parameter shapes `shapes` claims and meet the parameter claims of `claims`,
in the model of the closed calls of `[declaration]` over `primitives`, gives
a `ClightCallRun` of `function` (compiler IR → C refinement, refinement). -/
def FieldShapedCallRefines
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (shapes : ShapeContext)
    (claims : ClaimContext)
    (function : Clight.Function)
    (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (arguments : List Runtime.Value) (state entryState bodyState : Runtime.State)
    (result : Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    ParametersClaimed claims state.heap declaration.params.toList arguments →
    bindParams (Runtime.model (primitives.closeCalls [declaration])) declaration.params.toList
        arguments (Source.Model.enter state) = some entryState →
    Exec (Runtime.model (primitives.closeCalls [declaration])) JoinEnv.empty entryState code
        (.returned result bodyState) →
    ClightCallRun program runtime projectionIds function (GeneratedValueType · declaration.type)
      arguments state (Source.Model.leave state bodyState) result

namespace FieldShapedBodyReady

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {shapes : ShapeContext} {claims : ClaimContext}

/-- A certified body emits no join point outside the arms of its `cases`. -/
theorem emitJoinPoints_eq
    {callee : GeneratedCallee program runtime}
    {code : Code .impure}
    (ready :
      FieldShapedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes claims code) :
    Direct.emitJoinPoints callee.directContext code = .ok [] := by
  induction ready with
  | shaped ready => exact ready.emitJoinPoints_eq
  | projection _ _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | scalarIf => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]

/--
**The framed simulation of a body with object `cases` on fields of its parameters, on the states of
`FieldInvariant`.** Every body `code` certified by `FieldShapedBodyReady` at the shapes `shapes`
and the claims `claims`, under the hypotheses of `ShapedBodyReady.framedLocatedRecursiveOn`, has a
framed simulation on the source states with `FieldInvariant shapes claims`
(`FramedLocatedRecursiveOn`) in `callee.lowered` at `returnType` over the primitives with calls
`R`.
-/
theorem framedLocatedRecursiveOn
    {code : Code .impure} {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries : CallsRefineEntries program runtime projectionIds P functions R)
    (ready :
      FieldShapedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes claims code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model { primitives with call := R })} :
    FramedLocatedRecursiveOn (FieldInvariant shapes claims) program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult code := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  induction ready generalizing executionContinuation with
  | shaped ready =>
      exact LocatedRecursiveWith.of_imp (fun _ holds => holds.heapInvariant)
        (ready.framedLocatedRecursiveOn checkedProgramInput baseContext_eq closed refined
          entries returnsReady allocated)
  | projection projectionIds_eq certificate composites_eq valueShape objectType claimed _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.projectionLet
          (primitives := { primitives with call := R }) certificate composites_eq
          callee.functionNames compatibility valueShape objectType
          (fieldInvariant_letPreserves_projection valueShape claimed)
          (nextRecursive returnsReady.letDecl_next)
  | scalarIf discriminantType route armsReady armsRecursive =>
      exact
        LocatedRecursiveWith.scalarIf compatibility discriminantType route
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
          (fun alternative member =>
            armsRecursive alternative member (returnsReady.alternative member))

/--
**The claim of a call-free body with object `cases` on fields of its parameters (compiler IR → C refinement).**
A body of the generated function `callee` certified by `FieldShapedBodyReady` for the module
`[callee.declaration]` with the empty call table (`ready`) refines in the model of its closed
calls: `FieldShapedCallRefines` of `callee.lowered.function`. The entry state has
`FieldInvariant` (`FieldInvariant.bindParams_enter`), and the closed calls bound the call relation
of that model, whose typed calls refine the empty table.
-/
theorem fieldShapedCallRefines
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      FieldShapedBodyReady certified program runtime projectionIds [callee.declaration]
        (primitives.withPartialApply (GlobalInfo.ofDecls [callee.declaration])) (fun _ => none)
        callee shapes claims callee.code) :
    FieldShapedCallRefines program runtime projectionIds primitives shapes claims
      callee.lowered.function callee.declaration callee.code :=
  fun _ _ _ _ _ typedArguments shaped claimed bound execution =>
    ClightCallRun.of_heapBelowNext fun below =>
    ClightCallRun.allArguments (bindParams_length_eq_of_some bound) callee.parameters_length
      (ClightCallRun.of_framedLocatedRecursiveOn callee
        (fun _ allocated _ _ _ =>
          ready.framedLocatedRecursiveOn checkedProgramInput baseContext_eq
            (R := (primitives.closeCalls [callee.declaration]).call) (fun _ _ _ _ _ call => call)
            (fun _ _ _ _ _ _ _ mapped => by cases mapped) (fun _ _ _ _ _ _ _ mapped => by cases
              mapped)
            callee.returnTypesReady allocated)
        bound
        (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
          (SourceStateTyped.enter _ _) bound)
        (FieldInvariant.bindParams_enter shaped claimed below bound) execution)

end FieldShapedBodyReady

section

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}

/-- `checkCases` on alternatives that the emitter lowers to a C `if` gives the type `UInt8` of
the discriminant. -/
theorem checkCases_uint8 {callee : GeneratedCallee program runtime} {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    (checked : checkCases callee.toJoinedCallee discriminant alternatives = true)
    (route : caseAlternativesUseSwitch alternatives = false) :
    callee.directContext.localType discriminant = some ImpureType.uint8 := by
  unfold checkCases at checked
  split at checked
  · rename_i type lookup
    rw [route] at checked
    have uint8 := eq_of_isConstType checked
    subst uint8
    exact lookup
  · cases checked

mutual

/-- `module.validateFieldShaped profile layer shapes claims P calls callee witness code`: a `value`
witness on a `let` of an object projection checks `BodyProfile.checkValue` and
`projectionClaimed shapes claims` and continues on the rest of the body; an `objectTag` witness
on a `cases` that passes `checkCases` and that the emitter lowers to a C `if` checks one witness
of its arms for each alternative, in order (`BodyModule.validateFieldShapedArms`), or else passes
`BodyModule.validateShaped`; every other node passes `BodyModule.validateShaped`. -/
def BodyModule.validateFieldShaped
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (shapes : ShapeContext) (claims : ClaimContext) (P : List (Decl .impure))
    (calls : Option (ShapedCalls P primitives)) (callee : GeneratedCallee program runtime) :
    ShapedWitness → Code .impure → Bool
  | .value next, code =>
      match code with
      | .let declaration rest =>
          match declaration.value with
          | .oproj index objectId =>
              profile.checkValue declaration &&
                projectionClaimed shapes claims declaration.fvarId index objectId &&
                BodyModule.validateFieldShaped profile module layer shapes claims P calls callee
                  next rest
          | _ =>
              module.validateShaped profile layer shapes P calls callee (.value next)
                (.let declaration rest)
      | _ => false
  | .body witness, code =>
      module.validateShaped profile layer shapes P calls callee (.body witness) code
  | .objectTag arms, code =>
      match code with
      | .cases (.mk typeName resultType discriminant alternatives) =>
          (checkCases callee.toJoinedCallee discriminant alternatives.toList &&
              !caseAlternativesUseSwitch alternatives.toList &&
              BodyModule.validateFieldShapedArms profile module layer shapes claims P calls callee
                arms alternatives.toList) ||
            module.validateShaped profile layer shapes P calls callee (.objectTag arms)
              (.cases (.mk typeName resultType discriminant alternatives))
      | _ => false
  | .call index next, code =>
      module.validateShaped profile layer shapes P calls callee (.call index next) code
  | .rc next, code => module.validateShaped profile layer shapes P calls callee (.rc next) code
  termination_by structural witness => witness

/-- `module.validateFieldShapedArms profile layer shapes claims P calls callee arms alternatives`:
one witness of `arms` for each alternative of `alternatives`, in order, and each passes
`BodyModule.validateFieldShaped`. -/
def BodyModule.validateFieldShapedArms
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (layer : Option (ObjectTagLayer program runtime))
    (shapes : ShapeContext) (claims : ClaimContext) (P : List (Decl .impure))
    (calls : Option (ShapedCalls P primitives)) (callee : GeneratedCallee program runtime) :
    List ShapedWitness → List (Alt .impure) → Bool
  | [], [] => true
  | arm :: arms, alternative :: alternatives =>
      BodyModule.validateFieldShaped profile module layer shapes claims P calls callee arm
          alternative.getCode &&
        BodyModule.validateFieldShapedArms profile module layer shapes claims P calls callee arms
          alternatives
  | _, _ => false
  termination_by structural arms => arms

end

end

section

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {callee : GeneratedCallee program runtime} {shapes : ShapeContext} {claims : ClaimContext}

mutual

/-- **The soundness of the validator of bodies with object `cases` on fields.** For every profile,
call table, object-tag layer, shape context, claim context, module `P`, shaped calls, generated
callee `callee` and body `code`, a witness that passes `BodyModule.validateFieldShaped` certifies
`code` (`FieldShapedBodyReady`). -/
theorem BodyModule.validateFieldShaped_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {calls : Option (ShapedCalls P primitives)} :
    ∀ (witness : ShapedWitness) (code : Code .impure),
      module.validateFieldShaped profile layer shapes claims P calls callee witness code = true →
      FieldShapedBodyReady certified program runtime projectionIds P primitives functions callee
        shapes claims code
  | .body witness, code, checked =>
      .shaped (BodyModule.validateShaped_sound (.body witness) code checked)
  | .objectTag arms, code, checked => by
      cases code with
      | cases cases =>
          rcases cases with ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩
          simp only [BodyModule.validateFieldShaped, Bool.or_eq_true, Bool.and_eq_true] at checked
          rcases checked with ⟨⟨casesChecked, routeChecked⟩, armsChecked⟩ | shapedChecked
          · have route : caseAlternativesUseSwitch alternatives = false := by
              simpa using routeChecked
            exact .scalarIf (checkCases_uint8 casesChecked route) route
              (BodyModule.validateFieldShapedArms_sound arms alternatives armsChecked)
          · exact .shaped (BodyModule.validateShaped_sound _ _ shapedChecked)
      | _ => simp [BodyModule.validateFieldShaped] at checked
  | .call index next, code, checked =>
      .shaped (BodyModule.validateShaped_sound (.call index next) code checked)
  | .rc next, code, checked => .shaped (BodyModule.validateShaped_sound (.rc next) code checked)
  | .value next, code, checked => by
      cases code with
      | «let» declaration rest =>
          simp only [BodyModule.validateFieldShaped] at checked
          split at checked
          · rename_i index objectId valueShape
            simp only [Bool.and_eq_true] at checked
            obtain ⟨⟨valueChecked, claimed⟩, nextChecked⟩ := checked
            simp only [BodyProfile.checkValue, valueShape, Bool.and_eq_true,
              Option.isSome_iff_exists] at valueChecked
            obtain ⟨⟨⟨⟨⟨projectionIds_eq⟩, _⟩, ⟨⟨certificate⟩, _⟩⟩, ⟨⟨composites_eq⟩, _⟩⟩,
              objectType⟩ := valueChecked
            exact .projection projectionIds_eq certificate composites_eq valueShape objectType
              claimed (BodyModule.validateFieldShaped_sound next rest nextChecked)
          · exact .shaped (BodyModule.validateShaped_sound _ _ checked)
      | _ => simp [BodyModule.validateFieldShaped] at checked
  termination_by structural witness => witness

/-- `BodyModule.validateFieldShapedArms` is sound: alternatives that pass the check against the
witnesses `arms` have certified bodies. -/
theorem BodyModule.validateFieldShapedArms_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {layer : Option (ObjectTagLayer program runtime)}
    {calls : Option (ShapedCalls P primitives)} :
    ∀ (arms : List ShapedWitness) (alternatives : List (Alt .impure)),
      module.validateFieldShapedArms profile layer shapes claims P calls callee arms
          alternatives = true →
      ∀ alternative ∈ alternatives,
        FieldShapedBodyReady certified program runtime projectionIds P primitives functions callee
          shapes claims alternative.getCode
  | [], [], _ => fun _ member => nomatch member
  | [], _ :: _, checked => by simp [BodyModule.validateFieldShapedArms] at checked
  | _ :: _, [], checked => by simp [BodyModule.validateFieldShapedArms] at checked
  | arm :: arms, first :: alternatives, checked => by
      simp only [BodyModule.validateFieldShapedArms, Bool.and_eq_true] at checked
      intro alternative member
      rcases List.mem_cons.mp member with same | member
      · subst same
        exact BodyModule.validateFieldShaped_sound arm alternative.getCode checked.1
      · exact BodyModule.validateFieldShapedArms_sound arms alternatives checked.2 alternative
          member
  termination_by structural arms => arms

end

end

end CertiLean.CompCert.V318.Concrete.Runtime

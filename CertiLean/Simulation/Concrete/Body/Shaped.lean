/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.Callee
import CertiLean.Simulation.Concrete.Body.ObjTag
import CertiLean.Simulation.Concrete.Cases.ObjTagSlice
import CertiLean.Simulation.Concrete.Heap.Shape

/-!
# Bodies with object `cases`, on the states of the heap-shape invariant

`ShapedBodyReady … callee shapes code` certifies a body `code` of the generated function `callee`
whose object `cases` read the heap shape that the shape context `shapes` (`Heap/Shape.lean`)
claims for their discriminant:

* `body`: a body certified by `CalleeBodyReady` (`Body/Ready.lean`);
* `objectTagIf`: a `cases` on a local of object type that the emitter lowers to
  `if (lean_obj_tag(x) == cidx) ... else ...` (the alternatives `[ctor, ctor]` or
  `[ctor, default]`), whose discriminant has a constructor shape in `shapes`, over the
  `lean_obj_tag` header slice of `ObjectTagLayer`, with every arm certified;
* `objectTagSwitch`: the same for a `cases` that the emitter lowers to
  `switch (lean_obj_tag(x)) { ... }` (every other list of alternatives);
* `erased`, `natural`, `scalarLiteral`, `constructor`, `projection`, `unboxUInt32`, `box`,
  `unboxNarrow`: an erased `let`, a `let` of a natural literal below `UInt32.size`, a `let` of an
  unboxed scalar literal, a `let` of a constructor with a field, a `let y := x.i` (`oproj`), a
  `let y : UInt32 := unbox x`, a `let y := box x` and a `let y := unbox x` at `UInt8` or `UInt16`
  (`NarrowUnbox`), with the facts of the `CalleeBodyReady`
  constructor of the same name, whose value has the shape `shapes` claims for the destination
  (`shape`: the shape of the literal, of the constructor or `live` implies the claim;
  `unclaimed`: no claim), followed by a certified body;
* `call`, `externCall`: a `let` of the full application of a declaration of the module or of an
  modeled extern, with the facts of the `CalleeBodyReady` constructor of the same name, under
  a shape signature `signature` whose closed calls of the module are shaped (`callsShaped`,
  given by `Heap.closedCall_callsShaped` for a module checked by `Heap.checkModule`), whose
  arguments fit the parameter shapes of the callee (`fit`) and whose destination claim the result
  shape of the callee implies (`shape`), followed by a certified body;
* `persistentInc`, `persistentDec`: a persistent `inc x n c true` and a persistent
  `dec x n c true k` (with the concrete reference decrement, `DecrementRefinement`), which the
  emitter does not print, followed by a certified body.

`ShapedBodyReady.framedLocatedRecursiveOn` is its framed simulation on the source states with
the heap-shape invariant `HeapInvariant shapes` (`FramedLocatedRecursiveOn`): the discriminant of
each object `cases` is a constructor value in such a state (`HeapInvariant.discriminantShape`),
and `lean_obj_tag` is not shadowed by a local of the callee (`objectTagLocalAbsent`).
`ShapedBodyReady.clightCallRun` is the call of the callee from a source state whose heap lies
below its allocation frontier, on arguments with the parameter shapes of `shapes`: the invariant
holds at entry (`HeapInvariant.bindParams_enter`). `ShapedBodyReady.clightCallRun_of_arguments`
derives its entry premises from conditions on the call: arguments of the parameter types
(`ParametersTyped`) and shapes (`ParametersShaped`) in a caller heap below its frontier bind the
parameters to a typed entry state.

The `let` steps preserve the invariant (`LetPreserves`, `Call/Framed.lean`): the erased value
`lean_box(0)` has every shape (`heapInvariant_letPreserves_erased`), a natural or scalar literal
has its literal shape in the heap after the literal step (`heapInvariant_letPreserves_literal`;
a scalar literal has no shape, so its destination is unclaimed), a constructor allocation keeps
every shape of the heap and gives a value of the constructor's layout when the constructor gets
as many arguments as it has object fields and, for a constructor with no runtime field, its
index is below `2^32` (`heapInvariant_letPreserves_constructor`), and an
object projection and an unbox keep the state and write an unclaimed destination
(`heapInvariant_letPreserves_projection`, `heapInvariant_letPreserves_unbox`), a box gives a
live value (`heapInvariant_letPreserves_box`), and a shaped call is a shape step that returns a
value of the callee's result shape (`heapInvariant_letPreserves_call`). So an object `cases` may
follow these `let`s. The persistent reference-count steps keep the source state, so they keep
every invariant (`persistentIncRecursive`, `persistentDecRecursive`). A join point
and the nonpersistent reference-count instructions before an object `cases` are not covered.

`ObjectTagLayer.header` is the concrete layer of every LP64 program checked against the
replacement runtime header, over every runtime that includes the `lean_is_scalar` layer: the
runtime `IsScalarRuntimeLayer.extend base` of every base runtime, and the data runtime of the
dispatcher (`EndToEnd.dispatcher`).
-/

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
  (HeapInvariant ShapeContext ObjectShape ConstructorLayout ParametersShaped ShapeImplies
    literalShape ShapeSignature CallsShaped callArgumentsFit)

/-- An erased `let` preserves the heap-shape invariant: its value `lean_box(0)` has every shape. -/
theorem heapInvariant_letPreserves_erased {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {declaration : LetDecl .impure}
    (valueShape : declaration.value = .erased) :
    LetPreserves (HeapInvariant shapes) primitives declaration := by
  intro state evaluatedState value holds evaluation
  rw [valueShape] at evaluation
  obtain ⟨rfl, rfl⟩ := (EvalLet.erased_iff _ _ _ _ _).mp evaluation
  exact holds.write (CertiLean.Simulation.Concrete.Heap.Shaped.tagged_zero _ _)

/-- A `let` of the literal `literal` whose literal shape implies the claim for the destination
(`shape`) preserves the heap-shape invariant, when the literal steps of `primitives` are steps of
the concrete literal relation (`literalRefinement`). -/
theorem heapInvariant_letPreserves_literal {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {declaration : LetDecl .impure} {literal : LitValue}
    (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (valueShape : declaration.value = .lit literal)
    (shape : ShapeImplies (literalShape literal) (shapes declaration.fvarId) = true) :
    LetPreserves (HeapInvariant shapes) primitives declaration := by
  intro state evaluatedState value holds evaluation
  rw [valueShape] at evaluation
  obtain ⟨shapeStep, shaped⟩ :=
    CertiLean.Simulation.Concrete.Heap.literalEvaluation_shaped
      (literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation))
      holds.heapBelowNext
  exact (holds.step shapeStep).write
    (CertiLean.Simulation.Concrete.Heap.Shaped.implies shape shaped)

/-- A `let x := ctor info arguments` whose destination has no claim, or a claim that the layout of
`info` implies when the constructor gets as many arguments as it has object fields and, if it has
no runtime field, an index below `UInt32.size` (`shape`), preserves the heap-shape invariant: the
allocation keeps every shape of the heap, and its result is an object of the layout of `info` or,
for a constructor with no runtime field, the boxed scalar of its index. -/
theorem heapInvariant_letPreserves_constructor {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {declaration : LetDecl .impure} {info : CtorInfo}
    {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (shape :
      shapes declaration.fvarId = none ∨
        arguments.size = info.size ∧ (info.isScalar = false ∨ info.cidx < UInt32.size) ∧
          ShapeImplies (some (.constructor [.ofInfo info])) (shapes declaration.fvarId) = true) :
    LetPreserves (HeapInvariant shapes) primitives declaration := by
  intro state evaluatedState value holds evaluation
  rw [valueShape] at evaluation
  obtain ⟨values, evaluated, allocation⟩ :=
    (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
  change
    CertiLean.Runtime.ConstructorAllocation info values state evaluatedState value
      at allocation
  obtain ⟨step, shaped⟩ :=
    CertiLean.Simulation.Concrete.Heap.constructorAllocation_shaped allocation
      holds.heapBelowNext
  refine (holds.step step).write ?_
  rcases shape with unclaimed | ⟨count, fits, implies⟩
  · rw [unclaimed]
    exact CertiLean.Simulation.Concrete.Heap.Shaped.none _ _
  · exact CertiLean.Simulation.Concrete.Heap.Shaped.implies implies
      (shaped (evaluated.length_eq.trans (Array.length_toList.trans count)) fits)

/-- A `let y := x.i` (`oproj`) whose destination has no claim (`unclaimed`) preserves the
heap-shape invariant: the projection keeps the state. -/
theorem heapInvariant_letPreserves_projection {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {declaration : LetDecl .impure} {index : Nat} {objectId : FVarId}
    (valueShape : declaration.value = .oproj index objectId)
    (unclaimed : shapes declaration.fvarId = none) :
    LetPreserves (HeapInvariant shapes) primitives declaration := by
  intro state evaluatedState value holds evaluation
  rw [valueShape] at evaluation
  obtain ⟨_, _, projection⟩ := (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
  have same := CertiLean.Runtime.ObjectProjection.preservesState projection
  subst same
  exact holds.write (by
    rw [unclaimed]
    exact CertiLean.Simulation.Concrete.Heap.Shaped.none _ _)

/-- A `let y := unbox x` whose destination has no claim (`unclaimed`) preserves the heap-shape
invariant, when the unbox steps of `primitives` are steps of the concrete unbox relation
(`boxing`), which keeps the state. -/
theorem heapInvariant_letPreserves_unbox {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {declaration : LetDecl .impure} {valueId : FVarId}
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (valueShape : declaration.value = .unbox valueId)
    (unclaimed : shapes declaration.fvarId = none) :
    LetPreserves (HeapInvariant shapes) primitives declaration := by
  intro state evaluatedState value holds evaluation
  rw [valueShape] at evaluation
  obtain ⟨_, _, unboxStep⟩ := (EvalLet.unbox_iff _ _ _ _ _ _).mp evaluation
  have same := CertiLean.Runtime.UnboxEvaluation.preservesState (boxing.unbox _ _ _ _ _ unboxStep)
  subst same
  exact holds.write (by
    rw [unclaimed]
    exact CertiLean.Simulation.Concrete.Heap.Shaped.none _ _)

/-- A `let y := box x` whose destination has no claim, or a claim that `live` implies (`shape`),
preserves the heap-shape invariant, when the box steps of `primitives` are steps of the concrete
boxing relation (`boxing`): the step keeps every shape of the heap, and its result is a live
value (a tagged payload or a fresh object). -/
theorem heapInvariant_letPreserves_box {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {declaration : LetDecl .impure} {sourceType : Expr} {valueId : FVarId}
    (boxing : CertiLean.Runtime.BoxingRefinement primitives)
    (valueShape : declaration.value = .box sourceType valueId)
    (shape : ShapeImplies (some .live) (shapes declaration.fvarId) = true) :
    LetPreserves (HeapInvariant shapes) primitives declaration := by
  intro state evaluatedState value holds evaluation
  rw [valueShape] at evaluation
  obtain ⟨_, _, boxStep⟩ := (EvalLet.box_iff _ _ _ _ _ _ _).mp evaluation
  obtain ⟨step, shaped⟩ :=
    CertiLean.Simulation.Concrete.Heap.boxEvaluation_shaped (boxing.box _ _ _ _ _ boxStep)
      holds.heapBelowNext
  exact (holds.step step).write (CertiLean.Simulation.Concrete.Heap.Shaped.implies shape shaped)

/-- A `let y := f arguments` (a full application of `name`) whose arguments fit the parameter
shapes the signature `signature` gives the declarations of `P` named `name` (`fit`), and whose
destination claim the result shape of `name` implies (`shape`), preserves the heap-shape
invariant when the calls of `primitives` are shaped (`calls`): the call is a shape step and
returns a value of the result shape of `name`. -/
theorem heapInvariant_letPreserves_call {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : Runtime.Primitives} {shapes : ShapeContext} {declaration : LetDecl .impure}
    {name : Name} {arguments : Array (Arg .impure)}
    (calls : CallsShaped P signature primitives.call)
    (valueShape : declaration.value = .fap name arguments)
    (fit : callArgumentsFit P signature shapes name arguments.toList = true)
    (shape : ShapeImplies (signature.result name) (shapes declaration.fvarId) = true) :
    LetPreserves (HeapInvariant shapes) primitives declaration := by
  intro (state : (Runtime.model primitives).State)
    (evaluatedState : (Runtime.model primitives).State) (value : (Runtime.model primitives).Value)
    holds evaluation
  generalize declaration.type = type at evaluation
  rw [valueShape] at evaluation
  cases evaluation with
  | fullApply evaluated called =>
      obtain ⟨step, shaped⟩ :=
        calls _ _ _ _ _ called
          (CertiLean.Simulation.Concrete.Heap.callArgumentsFit_sound holds fit evaluated)
          holds.heapBelowNext
      exact (holds.step step).write
        (CertiLean.Simulation.Concrete.Heap.Shaped.implies shape shaped)

/--
`ObjectTagLayer program runtime` is the runtime of the object `cases` steps
(`framedObjectTagIfRecursive`): `runtime` includes the `lean_is_scalar` transitions of the
adapted header, `program` contains the Clight1 `lean_obj_tag` header slice at the inline-header
identifiers `ids`, and the LP64 context resolves `lean_obj_tag` to `ids.objectTag` and has the
`lean_object` type of that header.
-/
structure ObjectTagLayer (program : CheckedProgram) (runtime : Runtime.Interface) : Type where
  /-- Every `lean_is_scalar` transition of the adapted header is a call of `runtime`. -/
  includes : IsScalarRuntimeLayer.Includes runtime
  /-- The identifiers of the inline header. -/
  ids : InlineHeaderClight.Identifiers
  /-- The program contains the Clight1 `lean_obj_tag` header slice at `ids`. -/
  slice : IsScalarRuntimeLayer.Clight1ObjectTagSlice program ids
  /-- The LP64 context resolves `lean_obj_tag` to `ids.objectTag`. -/
  identifier : LP64ClightContext.context.identifier "lean_obj_tag" = some ids.objectTag
  /-- The LP64 context's `lean_object` type is the object type of the header at `ids`. -/
  leanObjectType :
    LP64ClightContext.context.leanObjectType =
      LeanObjectTagClight.objectType (IsScalarRuntimeLayer.tagIds ids)

/--
The object-tag layer of every LP64 program `certified.lp64_headerCheckedProgram imports
headerBuilt` checked against the replacement runtime header built by
`InlineRuntimeHeaderClight.build` (`headerBuilt`), over every runtime `runtime` that includes the
`lean_is_scalar` layer, which is then that layer over itself
(`IsScalarRuntimeLayer.extend_eq_of_includes`), at the generated-main inline-header identifiers
(`IsScalarRuntimeLayer.clight1ObjectTagSlice_of_certificate`).
-/
def ObjectTagLayer.header
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {header : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context header main)
    (imports : List String)
    (headerBuilt :
      InlineRuntimeHeaderClight.build LP64ClightContext.context imports = .ok header)
    {runtime : Runtime.Interface} (includes : IsScalarRuntimeLayer.Includes runtime) :
    ObjectTagLayer (certified.lp64_headerCheckedProgram imports headerBuilt) runtime where
  includes := includes
  ids := Program.GeneratedMainInlineHeader.identifiers
  slice := IsScalarRuntimeLayer.clight1ObjectTagSlice_of_certificate certified imports headerBuilt
  identifier := IsScalarRuntimeLayer.objectTag_identifier
  leanObjectType := IsScalarRuntimeLayer.leanObjectType_eq_objectType

/--
`ShapedBodyReadyWith complete program runtime projectionIds P primitives functions callee shapes
tails code` certifies the body `code` of the generated function `callee` of the module `P` (as
`CalleeBodyReady` does) when its object `cases` read the shapes `shapes` claims:

* a body certified by `CalleeBodyReadyWith … false [] [] tails false`: with no nonpersistent reference
  count, ground read or once read, and with self tail calls when `tails = true`
  (`CalleeBodyReadyWith.selfTail`);
* a `cases` on a local of object type that the emitter lowers to a C `if` on `lean_obj_tag`
  (`caseAlternativesUseSwitch alternatives = false`) or to a C `switch` on it (`= true`), whose
  discriminant has a constructor shape in `shapes`, over the object-tag layer `layer` of
  `program` and `runtime`, with every arm certified;
* an erased `let`, a `let` of a natural literal below `UInt32.size`, a `let` of an unboxed scalar
  literal, a `let` of a constructor with a field, an object projection `let`, a `UInt32` unbox
  `let`, a `box` `let` and a `UInt8` or `UInt16` unbox `let` (`NarrowUnbox`), with the facts of the
  `CalleeBodyReady` constructor of the same name and a value of the shape `shapes` claims for the
  destination, followed by a certified body;
* a `let` of a call of a module declaration or of a modeled extern, with the facts of the
  `CalleeBodyReady` constructor of the same name, whose closed calls are shaped under a signature
  whose parameter shapes the arguments fit and whose result shape implies the destination's
  claim, followed by a certified body;
* a persistent `inc x n c true` and, with the concrete reference decrement of `primitives`
  (`DecrementRefinement`), a persistent `dec x n c true k`, followed by a certified body.
-/
inductive ShapedBodyReadyWith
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
    (tails : Bool) :
    Code .impure → Prop where
  | body
      {code : Code .impure}
      (ready :
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          false [] [] tails false code) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails code
  | objectTagIf
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      {discriminantType : Expr}
      {layouts : List ConstructorLayout}
      (layer : ObjectTagLayer program runtime)
      (discriminantLookup :
        callee.directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (shape : ShapeImplies (shapes discriminant) (some (.constructor layouts)) = true)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alternative ∈ alternatives,
          ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
            shapes tails alternative.getCode) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | erased
      {declaration : LetDecl .impure}
      {next : Code .impure}
      (boxHeader :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .erased)
      (objectType : Direct.isObjectType declaration.type = true)
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.let declaration next)
  | natural
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : Nat}
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (shape : ShapeImplies (literalShape (.nat literal)) (shapes declaration.fvarId) = true)
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.let declaration next)
  | scalarLiteral
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : LitValue}
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (shape : ShapeImplies (literalShape literal) (shapes declaration.fvarId) = true)
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.let declaration next)
  | constructor
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {info : CtorInfo}
      {arguments : Array (Arg .impure)}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (valueShape : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (shape :
        shapes declaration.fvarId = none ∨
          arguments.size = info.size ∧
            ShapeImplies (some (.constructor [.ofInfo info])) (shapes declaration.fvarId) = true)
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.let declaration next)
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
      (unclaimed : shapes declaration.fvarId = none)
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.let declaration next)
  | unboxUInt32
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {valueId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxingRefinement : Runtime.BoxingRefinement primitives)
      (valueShape : declaration.value = .unbox valueId)
      (declarationType : declaration.type = ImpureType.uint32)
      (unclaimed : shapes declaration.fvarId = none)
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.let declaration next)

  | box
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {sourceType : Expr}
      {valueId : FVarId}
      (includes : ScalarBoxingRuntimeLayer.Includes runtime)
      (scalarBoxHeader :
        ∀ type : Correspondence.ScalarBoxingType,
          Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
            LP64ClightContext.context runtimeHeader type)
      (boxingRefinement : Runtime.BoxingRefinement primitives)
      (littleEndian : primitives.byteOrder = .little)
      (valueShape : declaration.value = .box sourceType valueId)
      (shape : ShapeImplies (some .live) (shapes declaration.fvarId) = true)
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.let declaration next)
  | call
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {signature : ShapeSignature}
      (call : CallLet program callee.directContext callee.lowered.function functions declaration)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
          true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (resultType : CallResultType.checkModule P call.name declaration.type = true)
      (callsShaped :
        CallsShaped P signature
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave))
      (fit : callArgumentsFit P signature shapes call.name call.arguments.toList = true)
      (shape : ShapeImplies (signature.result call.name) (shapes declaration.fvarId) = true)
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.let declaration next)
  | externCall
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {signature : ShapeSignature}
      (call :
        ExternCallLet program callee.directContext callee.lowered.function functions declaration)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
          true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (externCalls :
        ∀ arguments state finalState result,
          primitives.call call.name arguments state finalState result →
            Source.Model.Prim call.name arguments state finalState result)
      (resultType : CallResultType.checkExtern P call.name declaration.type = true)
      (callsShaped :
        CallsShaped P signature
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave))
      (fit : callArgumentsFit P signature shapes call.name call.arguments.toList = true)
      (shape : ShapeImplies (signature.result call.name) (shapes declaration.fvarId) = true)
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.let declaration next)
  | persistentInc
      {objectId : FVarId}
      {count : Nat}
      {check : Bool}
      {next : Code .impure}
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.inc objectId count check true next)
  | persistentDec
      {objectId : FVarId}
      {count : Nat}
      {check : Bool}
      {objects : Option Nat}
      {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.dec objectId count check true objects next)
  | objectTagSwitch
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      {discriminantType : Expr}
      {layouts : List ConstructorLayout}
      (layer : ObjectTagLayer program runtime)
      (discriminantLookup :
        callee.directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (shape : ShapeImplies (shapes discriminant) (some (.constructor layouts)) = true)
      (route : caseAlternativesUseSwitch alternatives = true)
      (armsReady :
        ∀ alternative ∈ alternatives,
          ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
            shapes tails alternative.getCode) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | unboxNarrow
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {valueId : FVarId}
      {surface : Surface.CType}
      {size : Clight.IntSize}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxingRefinement : Runtime.BoxingRefinement primitives)
      (valueShape : declaration.value = .unbox valueId)
      (narrow : NarrowUnbox declaration.type surface size)
      (unclaimed : shapes declaration.fvarId = none)
      (nextReady :
        ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
          shapes tails next) :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails (.let declaration next)

/--
`ShapedBodyReady complete program runtime projectionIds P primitives functions callee shapes code`
is `ShapedBodyReadyWith … callee shapes false code`: the certified bodies with no self tail call
(the arms of the constructor `body` are certified by `CalleeBodyReady`).
-/
abbrev ShapedBodyReady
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
    (shapes : ShapeContext) :
    Code .impure → Prop :=
  ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee shapes
    false

namespace ShapedBodyReadyWith

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {shapes : ShapeContext} {tails : Bool}

/-- A certified body emits no join point outside the arms of its `cases`. -/
theorem emitJoinPoints_eq
    {callee : GeneratedCallee program runtime}
    {code : Code .impure}
    (ready :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails code) :
    Direct.emitJoinPoints callee.directContext code = .ok [] := by
  induction ready with
  | body ready => exact ready.emitJoinPoints_eq
  | objectTagIf => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | erased _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | natural _ _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | scalarLiteral _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | constructor _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | projection _ _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | unboxUInt32 _ _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | unboxNarrow _ _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | box _ _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | call _ _ _ _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | externCall _ _ _ _ _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | persistentInc _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | persistentDec _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | objectTagSwitch => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]

/--
**The framed simulation of a certified body, on the states of the heap-shape invariant.**

Let `callee` be a generated function of the module `P` in the checked program `program`
assembled from `certified` (`checkedProgramInput`), emitted in the context of the function section
`resolved` (`baseContext_eq`). For every call relation `R` contained in the closed calls of `P`
over `primitives` whose typed calls refine (`CallsRefine P functions R`), every body `code`
certified by `ShapedBodyReadyWith` at the shapes `shapes` whose returns have the representation
of `returnType` has a framed simulation on the source states with `HeapInvariant shapes`
(`FramedLocatedRecursiveOn`) in `callee.lowered` at `returnType` over the primitives with calls
`R`, at every function and execution continuation, entry locals allocated by the function entry
of `callee.lowered.function` (`allocated`), root world, `reserved` blocks, root memory, join
environment and source result, when, if `tails = true`, every self tail call restarts at `_start`
at the root frame `⟨reserved, rootMemory, returnType⟩` at every continuation (`restarts`,
`SelfTailRestart`). The arms of `body` are the framed simulations of `CalleeBodyReadyWith`
(`CalleeBodyReadyWith.framedLocatedRecursive`, with no ground or once table).
-/
theorem framedLocatedRecursiveOn
    {callee : GeneratedCallee program runtime} {R : Source.CallRel (Runtime.model primitives)}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries : CallsRefineEntries program runtime projectionIds P functions R)
    {code : Code .impure}
    (ready :
      ShapedBodyReadyWith certified program runtime projectionIds P primitives functions callee
        shapes tails code)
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
    {sourceResult : ExecResult (Runtime.model { primitives with call := R })}
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestart (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId) :
    FramedLocatedRecursiveOn (HeapInvariant shapes) program runtime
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
  | body ready =>
      exact
        (CalleeBodyReadyWith.framedLocatedRecursive checkedProgramInput baseContext_eq closed
          (refined.warm _) (fun _ _ => entries.warm _) ready returnsReady
          (staticValue := fun _ => .tagged 0)
          (StaticValues.placed_nil _ _ _ _ _) (fun _ member => nomatch member)
          (value := fun _ => .tagged 0) (fun _ member => nomatch member)
          (fun member => nomatch member) (fun _ member => nomatch member) restarts
          (.true _ _ _)).on _
  | objectTagIf layer discriminantLookup objectType shape route armsReady armsRecursive =>
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      exact
        LocatedEntryRelation.framedObjectTagIfRecursive slice identifier
          leanObjectType compatibility
          (callee.functionNames.objectTagLocalAbsent allocated (IsScalarRuntimeLayer.tagIds ids)
            identifier)
          discriminantLookup objectType
          (.of_shape slice (HeapInvariant.discriminantShape shape)) route
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
          (fun alternative member =>
            armsRecursive alternative member (returnsReady.alternative member))
  | erased boxHeader literalRefinement valueShape objectType _ nextRecursive =>
      exact
        LocatedEntryRelation.framedErasedLetRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement valueShape objectType (heapInvariant_letPreserves_erased valueShape)
          (nextRecursive returnsReady.letDecl_next)
  | natural literalHeader literalRefinement valueShape range objectType shape _ nextRecursive =>
      exact
        LocatedRecursiveWith.naturalLet (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
          literalRefinement valueShape range objectType
          (heapInvariant_letPreserves_literal literalRefinement valueShape shape)
          (nextRecursive returnsReady.letDecl_next)
  | scalarLiteral literalRefinement valueShape scalarLiteral shape _ nextRecursive =>
      exact
        LocatedRecursiveWith.scalarLet (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
          valueShape scalarLiteral
          (heapInvariant_letPreserves_literal literalRefinement valueShape shape)
          (nextRecursive returnsReady.letDecl_next)
  | constructor includes setterHeader valueShape reference shape _ nextRecursive =>
      exact
        LocatedEntryRelation.referenceConstructorLetFramedRecursive
          (certified := certified) (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) includes checkedProgramInput
          directContext_eq callee.functionNames setterHeader valueShape reference
          (heapInvariant_letPreserves_constructor valueShape
            (shape.imp_right fun sized =>
              ⟨sized.1,
                .inl (CertiLean.Runtime.ConstructorAllocation.isScalar_eq_false_of_reference
                  reference),
                sized.2⟩))
          (nextRecursive returnsReady.letDecl_next)
  | projection projectionIds_eq certificate composites_eq valueShape objectType unclaimed _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.projectionLet
          (primitives := { primitives with call := R }) certificate composites_eq
          callee.functionNames compatibility valueShape objectType
          (heapInvariant_letPreserves_projection valueShape unclaimed)
          (nextRecursive returnsReady.letDecl_next)
  | unboxUInt32 projectionIds_eq certificate boxingRefinement valueShape declarationType
      unclaimed _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.unboxLet
          (primitives := { primitives with call := R }) certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ .uint32 valueShape declarationType
          (heapInvariant_letPreserves_unbox ⟨boxingRefinement.box, boxingRefinement.unbox⟩
            valueShape unclaimed)
          (nextRecursive returnsReady.letDecl_next)
  | unboxNarrow projectionIds_eq certificate boxingRefinement valueShape narrow unclaimed _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.unboxLet
          (primitives := { primitives with call := R }) certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ (.narrow narrow) valueShape rfl
          (heapInvariant_letPreserves_unbox ⟨boxingRefinement.box, boxingRefinement.unbox⟩
            valueShape unclaimed)
          (nextRecursive returnsReady.letDecl_next)
  | box includes scalarBoxHeader boxingRefinement littleEndian valueShape shape _
      nextRecursive =>
      exact
        LocatedEntryRelation.boxLetFramedRecursive (certified := certified)
          (primitives := { primitives with call := R }) includes scalarBoxHeader
          checkedProgramInput callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian valueShape
          (heapInvariant_letPreserves_box ⟨boxingRefinement.box, boxingRefinement.unbox⟩
            valueShape shape)
          (nextRecursive returnsReady.letDecl_next)
  | call call notTail parameterTypes variables resultType callsShaped fit shape _ nextRecursive =>
      exact
        LocatedRecursiveWith.callLet refined call notTail
          (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun _ _ _ result _ => CallResultType.of_checkModule resultType result)
          (heapInvariant_letPreserves_call (primitives := { primitives with call := R })
            (CertiLean.Simulation.Concrete.Heap.CallsShaped.mono closed callsShaped)
            call.value_eq fit shape)
          (nextRecursive returnsReady.letDecl_next)
  | externCall call notTail parameterTypes variables externCalls resultType callsShaped fit shape
      _ nextRecursive =>
      exact
        LocatedRecursiveWith.externCallLet refined call notTail
          (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun _ _ _ _ called _ =>
            CallResultType.of_checkExtern resultType externCalls (closed _ _ _ _ _ called))
          (heapInvariant_letPreserves_call (primitives := { primitives with call := R })
            (CertiLean.Simulation.Concrete.Heap.CallsShaped.mono closed callsShaped)
            call.value_eq fit shape)
          (nextRecursive returnsReady.letDecl_next)
  | persistentInc _ nextRecursive =>
      exact
        LocatedEntryRelation.persistentIncRecursive
          (nextRecursive returnsReady.increment_next)
  | persistentDec decrementRefinement _ nextRecursive =>
      exact
        LocatedEntryRelation.persistentDecRecursive
          (primitives := { primitives with call := R })
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩
          (nextRecursive returnsReady.decrement_next)
  | objectTagSwitch layer discriminantLookup objectType shape route armsReady armsRecursive =>
      obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
      obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
        ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
      subst runtime_eq
      exact
        LocatedEntryRelation.framedObjectTagSwitchJoinsRecursive slice identifier leanObjectType
          (callee.functionNames.objectTagLocalAbsent allocated (IsScalarRuntimeLayer.tagIds ids)
            identifier)
          discriminantLookup objectType
          (.of_shape slice (HeapInvariant.discriminantShape shape)) route
          (by
            intro alternative member _ _ _ _ lowering armContinuation armCall
            rw [lowering.clightJoins_eq_nil (armsReady alternative member).emitJoinPoints_eq]
            have arm :=
              armsRecursive alternative member (executionContinuation := armContinuation)
                (returnsReady.alternative member)
            unfold FramedLocatedRecursiveOn at arm
            rw [armCall] at arm
            exact arm.mono_invariant fun _ held => held.1)

end ShapedBodyReadyWith

namespace ShapedBodyReady

export ShapedBodyReadyWith (body objectTagIf erased natural scalarLiteral constructor projection
  unboxUInt32 box call externCall persistentInc persistentDec objectTagSwitch unboxNarrow)

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {shapes : ShapeContext}

/-- A certified body emits no join point outside the arms of its `cases`: the case of
`ShapedBodyReadyWith.emitJoinPoints_eq` with no self tail call. -/
theorem emitJoinPoints_eq
    {callee : GeneratedCallee program runtime}
    {code : Code .impure}
    (ready :
      ShapedBodyReady certified program runtime projectionIds P primitives functions callee shapes
        code) :
    Direct.emitJoinPoints callee.directContext code = .ok [] :=
  ShapedBodyReadyWith.emitJoinPoints_eq ready

/--
**The framed simulation of a certified body, on the states of the heap-shape invariant**: the
case of `ShapedBodyReadyWith.framedLocatedRecursiveOn` with no self tail call (`tails = false`), so
with no restart. Every body `code` certified by `ShapedBodyReady` at the shapes `shapes`, under a
call relation `R` contained in the closed calls of `P` whose typed calls refine, has a framed
simulation on the source states with `HeapInvariant shapes` (`FramedLocatedRecursiveOn`) at every
function and execution continuation and entry locals allocated by the function entry of
`callee.lowered.function` (`allocated`).
-/
theorem framedLocatedRecursiveOn
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries : CallsRefineEntries program runtime projectionIds P functions R)
    {code : Code .impure}
    (ready :
      ShapedBodyReady certified program runtime projectionIds P primitives functions callee shapes
        code)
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
    FramedLocatedRecursiveOn (HeapInvariant shapes) program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult code :=
  ShapedBodyReadyWith.framedLocatedRecursiveOn checkedProgramInput baseContext_eq closed refined
    entries ready returnsReady allocated fun allowed => nomatch allowed

/--
**The call of a generated function whose body is certified, from a shaped heap, at the arguments
that its C function takes.**

Let `callee` be a generated function of the module `P` whose body is certified by
`ShapedBodyReady` at the shapes `shapes`, in the checked program `program` assembled from
`certified` and emitted in the context of `resolved`. For every call relation `R` contained in the
closed calls of `P` whose typed calls refine, when the heap of the caller's source state `state`
lies below its allocation frontier (`below`), the arguments `arguments` have the parameter shapes
of `shapes` in that heap (`shaped`), `bindParams` binds the parameters of `callee.declaration` to
them in the frame `Source.Model.enter state`, giving a source state typed by the body's context,
and the body runs from it to `result` in `bodyState` over the primitives with calls `R`, the
Clight function `callee.lowered.function` has a `ClightCallRun` from the non-void entries of
`arguments` (`nonvoidEntries`), from `state` to `Source.Model.leave state bodyState` with `result`,
which has the generated type `callee.declaration.type`.
-/
theorem entriesCallRun
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      ShapedBodyReady certified program runtime projectionIds P primitives functions callee shapes
        callee.code)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries : CallsRefineEntries program runtime projectionIds P functions R)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (shaped : ParametersShaped shapes state.heap callee.declaration.params.toList arguments)
    (below : state.HeapBelowNext)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  ClightCallRun.of_framedLocatedRecursiveOn callee
    (fun _ allocated _ _ _ =>
      ready.framedLocatedRecursiveOn checkedProgramInput baseContext_eq closed refined entries
        callee.returnTypesReady allocated)
    bound typed (HeapInvariant.bindParams_enter shaped below bound) execution

/--
**The call of a generated function whose body is certified, from a shaped heap.**

Let `callee` be a generated function of the module `P` whose body is certified by
`ShapedBodyReady` at the shapes `shapes`, in the checked program `program` assembled from
`certified` and emitted in the context of `resolved`. For every call relation `R` contained in the
closed calls of `P` whose typed calls refine, when the heap of the caller's source state `state`
lies below its allocation frontier (`below`), the arguments `arguments` have the parameter shapes
of `shapes` in that heap (`shaped`), `bindParams` binds the parameters of `callee.declaration` to
them in the frame `Source.Model.enter state`, giving a source state typed by the body's context,
and the body runs from it to `result` in `bodyState` over the primitives with calls `R`, the
Clight function `callee.lowered.function` has a `ClightCallRun` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type
`callee.declaration.type`: `entriesCallRun` from all the arguments (`ClightCallRun.allArguments`).
-/
theorem clightCallRun
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      ShapedBodyReady certified program runtime projectionIds P primitives functions callee shapes
        callee.code)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries : CallsRefineEntries program runtime projectionIds P functions R)
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (shaped : ParametersShaped shapes state.heap callee.declaration.params.toList arguments)
    (below : state.HeapBelowNext)
    (bound :
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
        arguments (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (execution :
      Exec (Runtime.model { primitives with call := R }) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) arguments state
      (Source.Model.leave state bodyState) result :=
  ClightCallRun.allArguments (bindParams_length_eq_of_some bound) callee.parameters_length
    (ready.entriesCallRun callee checkedProgramInput baseContext_eq closed refined entries shaped
      below bound typed execution)

/--
**The call of a generated function whose body is certified, from the caller's side.**

`clightCallRun` with the entry facts derived from conditions on the call: when the arguments
`arguments` have the generated types of the parameters of `callee.declaration`
(`typedArguments`) and the parameter shapes of `shapes` in the heap of the caller's source state
`state` (`shaped`), and that heap lies below its allocation frontier (`below`), `bindParams` binds
the parameters to the arguments in the frame `Source.Model.enter state`, giving a state
`entryState`, and every run of the body from `entryState` to `result` in `bodyState` over the
primitives with calls `R` gives a `ClightCallRun` of `callee.lowered.function` from `state` to
`Source.Model.leave state bodyState` with `result`, which has the generated type
`callee.declaration.type`. The entry state is typed by the body's context because the context
types each parameter at its LCNF type (`GeneratedCallee.parameterTypes`).
-/
theorem clightCallRun_of_arguments
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (ready :
      ShapedBodyReady certified program runtime projectionIds P primitives functions callee shapes
        callee.code)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries : CallsRefineEntries program runtime projectionIds P functions R)
    {arguments : List Runtime.Value} {state : Runtime.State}
    (typedArguments : ParametersTyped callee.declaration.params.toList arguments)
    (shaped : ParametersShaped shapes state.heap callee.declaration.params.toList arguments)
    (below : state.HeapBelowNext) :
    ∃ entryState,
      bindParams (Runtime.model { primitives with call := R }) callee.declaration.params.toList
          arguments (Source.Model.enter state) = some entryState ∧
        ∀ {bodyState : Runtime.State} {result : Runtime.Value},
          Exec (Runtime.model { primitives with call := R }) JoinEnv.empty entryState callee.code
              (.returned result bodyState) →
            ClightCallRun program runtime projectionIds callee.lowered.function
              (GeneratedValueType · callee.declaration.type) arguments state
              (Source.Model.leave state bodyState) result := by
  obtain ⟨entryState, bound⟩ :=
    typedArguments.bindParams_exists (primitives := { primitives with call := R })
      (Source.Model.enter state)
  exact ⟨entryState, bound, fun execution =>
    clightCallRun callee checkedProgramInput baseContext_eq ready closed refined entries shaped
      below
      bound
      (SourceStateTyped.of_bindParams callee.parameterTypes typedArguments
        (SourceStateTyped.enter _ _) bound)
      execution⟩

end ShapedBodyReady

end CertiLean.CompCert.V318.Concrete.Runtime

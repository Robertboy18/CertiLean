/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

import all Lean.Compiler.LCNF.Types
import all CertiLeanExamples.CallChain.Leaf
public import CertiLeanExamples.CallChain.Leaf
public import CertiLean.EndToEnd.Certify.Total
public import CertiLean.Runtime.Concrete.CtorRead

/-!
# `mid` as a framed callee that calls

`midFunction.declaration`, the internalized declaration of `mid` that the pipeline run
`evaluation` records, has the body `midCode`: `let _x.5 := leaf x.4; return _x.5`
(`midValue_eq`, checked by the kernel). `midPlacement`, computed by the kernel from the recorded
module, places that body in its lowered C function `midLowered`.

`chainDeclarations` is the module `[leafDeclaration, midDeclaration]` of the callees, and
`functions` sends `leaf`, `mid` and `top` to their lowered C functions.

`midCallee` is the `GeneratedCallee` of `mid` in `checked`. `midReady` certifies the body
(`CalleeBodyReady`) with `body_ready`: one kernel evaluation of the body validator
`BodyModule.validate` over the call target `leaf` (`CallTarget.ofLookup` at the identifier
`leafIdentifier` under which `checked` defines `leafLowered.function`), and
`BodyModule.validate_sound`.

`leafReadyCallee`, `midReadyCallee` and `chainReadyCallees` make the declarations of
`chainDeclarations` `ReadyCallee`s over `chainPrimitives`, at every runtime interface with the
scalar-boxing and constructor layers.

`top`, the third emitted function, is an input of the closing route (`topInput`), on the line route
by one kernel evaluation of `lineCalleeCheck` (`topInputReady`); `topReady` certifies its body
`let _x.7 := mid x.6; return _x.7` over the call target `mid` (`midIdentifier`, `lookup_mid`), and
`topReadyCallee` is its `ReadyCallee`. At every runtime interface with the scalar-boxing and
constructor layers, every initial memory and every continuation:

* `topExecution_closed` (compiler IR → C refinement): every run of `top`'s body under the closed calls of
  `chainDeclarations` (`closedPrimitives`) is matched by a run of the call of `top`'s lowered
  function, the internal calls of `mid` and `leaf` running their own lowered functions. It is
  `ReadyCallee.execution_closed` (`EndToEnd/Closing/Module.lean`) at `topReadyCallee` and
  `chainReadyCallees`.
* `topReturns_some`: the call returns a pointer to a valid block with `m_rc` 1, the header word
  `0x01010010` of `Option.some`, tag 1 and field 0 `lean_box(x)`. It is `topExecution_closed` at the
  run of the body that the readback denotation computes (`topDenote`,
  `exists_topClosedSourceRun`, by `Readback.denote_sound`).

`lake exe certify` proves `mid` and `top` with total correctness in `GeneratedRuntime base program
EndToEnd.dispatcherIds` for every `base` with `GeneratedRuntime.ExcludesOn base`, so also in the
runtime interface `dispatcher` of the program (`mid.certified.total`, `top.certified.total`); this module is also the fixture of the tests of the body
validator and of `lower_refines` on a module with calls (`tests/CertiLeanTest/Body/Module.lean`,
`ShapedCall.lean`, `Validate.lean`).
-/

@[expose] public section

namespace CertiLean.EndToEnd.CallChain

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-! ## The body of `mid` -/

/-- The internalized declaration of `mid`. -/
abbrev midDeclaration : Decl .impure :=
  midFunction.declaration

/-- The internalized parameter `x.4 : UInt8` of `mid`. -/
abbrev midParameter : Param .impure where
  fvarId := uniqFVarId 4
  binderName := .num `x 4
  type := uint8
  borrow := false

/-- The internalized call `let _x.5 := leaf x.4` of `mid`. -/
abbrev leafCallLet : LetDecl .impure where
  fvarId := uniqFVarId 5
  binderName := .num `_x 5
  type := tobj
  value := .fap `CertiLean.EndToEnd.CallChain.leaf #[.fvar (uniqFVarId 4)]

/-- The impure LCNF body of `mid`. -/
abbrev midCode : Code .impure :=
  .let leafCallLet (.return leafCallLet.fvarId)

certilean_certificate value_eq (name := midValue_eq) (declaration := midDeclaration) (code := midCode)

/-- The parameters of `midDeclaration` are exactly `midParameter`. -/
certilean_certificate params_eq (name := midParams_eq) (declaration := midDeclaration)
    (parameters := #[midParameter])

/-- `midDeclaration` is one of the internalized declarations of `resolved`. -/
certilean_certificate declaration_mem (name := midDeclaration_mem)
    (declaration := midDeclaration) (function := midFunction)

/-- The emitter context inside `mid`. -/
certilean_certificate directContext (name := midContext) (declaration := midDeclaration)

/-- The C names and modes the emitter resolves for `mid`. -/
certilean_certificate information (name := midInformation) (declaration := midDeclaration)

/-- `Direct.requireFunction` resolves the name of `midDeclaration` in the emitter context `resolved.context runtime` to
`midInformation`. -/
certilean_certificate requireFunction_eq (name := midRequireFunction_eq)
    (declaration := midDeclaration) (information := midInformation)

/-- `Direct.emitFunctionDefinition` emits `midFunction.definition` for `midDeclaration` in the emitter context
`resolved.context runtime`. -/
certilean_certificate definition_eq (name := midDefinition_eq) (declaration := midDeclaration)
    (definition := midFunction.definition)

/-- `ToClight.lowerFunction` lowers `midFunction.definition` with its string table to `midLowered`. -/
certilean_certificate lowered_eq (name := midLowered_eq) (function := midFunction)
    (lowered := midLowered)

/-! ## The emitted placement -/

/-- The lowering of `mid`'s parameter list from the string table it is lowered with. -/
certilean_certificate parameterLowering (name := midParameterLowering)
    (definition := midFunction.definition) (stringTable := midFunction.stringTable)

/-- The lowering state at `_start` of `mid`. -/
certilean_certificate startState (name := midStartState) (lowering := midParameterLowering)

/-- The Surface-C body the emitter produces for `mid`. -/
certilean_certificate body (name := midSurfaceBody) (context := midContext) (code := midCode)

/-- The checked Clight lowering of `mid`'s body at `_start`. -/
certilean_certificate bodyLowering (name := midBodyLowering) (body := midSurfaceBody)
    (state := midStartState)

/-- The emitted placement of `mid`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter. -/
certilean_certificate placement (name := midPlacement) (model := clightModel checked)
    (definition := midFunction.definition) (stringTable := midFunction.stringTable)
    (body := midSurfaceBody) (code := midCode) (context := midContext) (lowered := midLowered)
    (lowering := midParameterLowering) (state := midStartState) (statements := midBodyLowering)
    (lowered_eq := midLowered_eq)

/-! ## Facts about the lowered function and the emitter context -/

/-- `Direct.emitJoinPoints` emits no join points for `midCode` in `midContext`. -/
certilean_certificate emitJoinPoints_eq (name := midEmitJoinPoints_eq)
    (context := midContext) (code := midCode)

/-! ## The module of the callees -/

/-- The name of the internalized declaration of `leaf`. -/
theorem leafDeclaration_name : leafDeclaration.name = `CertiLean.EndToEnd.CallChain.leaf := by
  kernel_rfl

/-- The name of the internalized declaration of `mid`. -/
theorem midDeclaration_name : midDeclaration.name = `CertiLean.EndToEnd.CallChain.mid := by
  kernel_rfl

/-- The callees of the module: `leaf` and `mid`, which calls `leaf`. -/
abbrev chainDeclarations : List (Decl .impure) :=
  [leafDeclaration, midDeclaration]

/-- The Clight functions of the module's declarations: the lowered functions of `leaf`, `mid` and
`top`. -/
def functions (name : Name) : Option Clight.Function :=
  if name = `CertiLean.EndToEnd.CallChain.leaf then some leafLowered.function
  else if name = `CertiLean.EndToEnd.CallChain.mid then some midLowered.function
  else if name = `CertiLean.EndToEnd.CallChain.top then some topLowered.function
  else none

/-! ## The compiler readiness of `mid` -/

/-- `mid` calls `leaf`, of arity one, and matches on no constructor. -/
def midGlobals : GlobalInfo where
  functionArity name := if name = `CertiLean.EndToEnd.CallChain.leaf then some 1 else none
  constructorTags _ := []

/-- The emitter context `midContext` covers the global information `midGlobals` (`Readiness.ContextCoversGlobals`). -/
certilean_certificate globalsCovered (name := midGlobalsCovered) (context := midContext)
    (globals := midGlobals) (information := leafInformation)

/-- The compiler readiness of `mid`'s body: the call of `leaf` on the parameter, returned. -/
theorem midCodeReady :
    CodeReady midGlobals RuntimeLimits.lean64
      (Scope.empty.addParams midDeclaration.params.toList) midCode := by
  have members : midDeclaration.params.toList = [midParameter] := by
    rw [midParams_eq]
  rw [members]
  exact
    .letDecl
      ⟨rfl, by
        simp [ArgsReady, Every, ArgReady, Scope.addParams, Scope.addParam,
          Scope.addVariable, Scope.empty]⟩
      (by
        simp [Scope.Fresh, Scope.addParams, Scope.addParam, Scope.addVariable,
          Scope.empty])
      (.return (Or.inl rfl))

/-- The lowering identifiers of `mid`'s locals at `_start` are their source identifiers. -/
certilean_certificate startState_identifiers (name := midLoweringIdentifiers) (state := midStartState)

/-- `mid`'s body calls `leaf`, not `mid`. -/
certilean_certificate selfCallsReady (name := midSelfCallsReady) (context := midContext)
    (code := midCode)

/-! ## The callee -/

/-- `mid` as a generated callee of `checked`: its emitted placement, readiness facts and
parameter origin, each computed by the kernel from the recorded module. -/
certilean_certificate callee (name := midCallee) (code := midCode)
    (context := midContext) (declaration := midDeclaration) (information := midInformation)
    (lowered := midLowered) (placement := midPlacement runtime) (state := midStartState)
    (joinPoints := midEmitJoinPoints_eq) (requireFunction_eq := midRequireFunction_eq)
    (value_eq := midValue_eq) (definition_eq := midDefinition_eq)
    (functionSection := functionSectionCertificate) (declaration_mem := midDeclaration_mem)
    (selfCallsReady := midSelfCallsReady) (globals := midGlobals)
    (globalsCovered := midGlobalsCovered) (ready := midCodeReady)
    (loweringIdentifiers := midLoweringIdentifiers)

/-! ## `mid` as a declaration of its module -/

/--
**The body of `mid` is certified.**

For every runtime interface, projection-helper identifiers and primitive set, the body of `mid` is
certified for its generated callee `midCallee runtime` in the module `chainDeclarations`
(`CalleeBodyReady`): the call let of `leaf`, whose argument is a variable with the parameter type
of `leaf` and whose type is the result type of `leaf`, then the `return`. `body_ready` checks this
by one kernel evaluation of `BodyModule.validate` and concludes by `BodyModule.validate_sound`.
-/
theorem midReady
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} :
    CalleeBodyReady programCertificate checked runtime projectionIds chainDeclarations primitives functions
      (midCallee runtime) midCode := by
  body_ready {} using
    { targets := [CallTarget.ofLookup `CertiLean.EndToEnd.CallChain.leaf leafIdentifier
        leafLowered.function (by simp [functions]) lookup_leaf
        (definitionNamesNodup_of programCertificate checked_input)] }

/-! ## The declarations of the module as ready callees -/

/-- The top-half primitives with the partial applications at the arities of `chainDeclarations`,
the primitives of the bodies of the module. -/
abbrev chainPrimitives : CertiLean.Runtime.Primitives :=
  Source.Model.prims.withPartialApply (GlobalInfo.ofDecls chainDeclarations)

/-- `leaf` as a `ReadyCallee` of `chainDeclarations`, for every runtime with the scalar-boxing and
constructor layers. -/
def leafReadyCallee {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds) :
    ReadyCallee programCertificate checked runtime projectionIds chainDeclarations chainPrimitives
      functions leafDeclaration where
  callee := leafCallee runtime
  declaration_eq := rfl
  baseContext_eq := rfl
  functionLookup := by rw [leafDeclaration_name]; simp [functions]; rfl
  ready :=
    leafReady boxing constructor
      { box := fun _ _ _ _ _ evaluation => evaluation
        unbox := fun _ _ _ _ _ evaluation => evaluation } rfl

/-- `mid` as a `ReadyCallee` of `chainDeclarations`, for every runtime. -/
def midReadyCallee {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    ReadyCallee programCertificate checked runtime projectionIds chainDeclarations chainPrimitives
      functions midDeclaration where
  callee := midCallee runtime
  declaration_eq := rfl
  baseContext_eq := rfl
  functionLookup := by rw [midDeclaration_name]; simp [functions]; rfl
  ready := midReady

open Classical in
/-- Every declaration of `chainDeclarations` is a `ReadyCallee`, for every runtime with the
scalar-boxing and constructor layers. -/
def chainReadyCallees {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds) :
    ∀ d ∈ chainDeclarations,
      ReadyCallee programCertificate checked runtime projectionIds chainDeclarations chainPrimitives
        functions d := fun d member =>
  if isLeaf : d = leafDeclaration then isLeaf ▸ leafReadyCallee boxing constructor
  else
    have isMid : d = midDeclaration := by
      simp only [chainDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
      exact member.resolve_left isLeaf
    isMid ▸ midReadyCallee

/-- The bodies of `chainDeclarations` pass the join-scope check `Guard.scopedOk`. -/
theorem chainJoinsScoped :
    ∀ d ∈ chainDeclarations, ∀ body, d.value = .code body →
      Source.Guard.scopedOk [] body = true := by
  intro d member body value
  simp only [chainDeclarations, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · obtain rfl := DeclValue.code.inj (leafValue_eq.symm.trans value)
    decide +kernel
  · obtain rfl := DeclValue.code.inj (midValue_eq.symm.trans value)
    decide +kernel

/-! ## `top` -/

/-- The internalized declaration of `top`. -/
abbrev topDeclaration : Decl .impure :=
  topFunction.declaration

/-- The internalized parameter `x.6 : UInt8` of `top`. -/
abbrev topParameter : Param .impure where
  fvarId := uniqFVarId 6
  binderName := .num `x 6
  type := uint8
  borrow := false

/-- The internalized call `let _x.7 := mid x.6` of `top`. -/
abbrev midCallLet : LetDecl .impure where
  fvarId := uniqFVarId 7
  binderName := .num `_x 7
  type := tobj
  value := .fap `CertiLean.EndToEnd.CallChain.mid #[.fvar (uniqFVarId 6)]

/-- The impure LCNF body of `top`. -/
abbrev topCode : Code .impure :=
  .let midCallLet (.return midCallLet.fvarId)

certilean_certificate value_eq (name := topValue_eq) (declaration := topDeclaration) (code := topCode)

/-- The parameters of `topDeclaration` are exactly `topParameter`. -/
certilean_certificate params_eq (name := topParams_eq) (declaration := topDeclaration)
    (parameters := #[topParameter])

/-- The name of the internalized declaration of `top`. -/
theorem topDeclaration_name : topDeclaration.name = `CertiLean.EndToEnd.CallChain.top := by
  kernel_rfl

/-- The emitted function of `top`, the third definition of `evaluation`, as an input of the
closing route. -/
noncomputable def topInput : Closing.Input :=
  .ofChecks recording evaluation false valid checks 2 (by decide +kernel)

/-- The readiness of the line route for `topInput`, by one kernel evaluation of
`lineCalleeCheck`. -/
theorem topInputReady : topInput.LineCalleeReady :=
  Closing.Input.of_lineCalleeCheck _ (by decide +kernel)

/-- The CompCert identifier of `mid`'s C function. -/
def midIdentifier : Clight.Ident :=
  LP64ClightContext.sourceIdentifier midFunction.definition.name

/-- The checked program defines `midIdentifier` as the lowered function of `mid`. -/
theorem lookup_mid :
    checked.input.definitions.lookup midIdentifier =
      some (.function (.internal midLowered.function)) := by
  kernel_rfl

/--
**The body of `top` is certified.**

For every runtime interface, projection-helper identifiers and primitive set, the body of `top` is
certified for its generated callee `topInputReady.callee` in the module `chainDeclarations`
(`CalleeBodyReady`): the call let of `mid`, then the `return`. `body_ready` checks this by one
kernel evaluation of `BodyModule.validate` over the call target `mid` and concludes by
`BodyModule.validate_sound`.
-/
theorem topReady {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} :
    CalleeBodyReady programCertificate checked runtime projectionIds chainDeclarations primitives
      functions (topInputReady.callee checked runtime) topInput.code := by
  body_ready {} using
    { targets := [CallTarget.ofLookup `CertiLean.EndToEnd.CallChain.mid midIdentifier
        midLowered.function (by simp [functions]) lookup_mid
        (definitionNamesNodup_of programCertificate checked_input)] }

/-- `functions` maps `top` to its lowered function. -/
theorem topLookup : functions topInput.declaration.name = some topInput.function := by
  rw [show topInput.declaration = topDeclaration from rfl, topDeclaration_name]
  simp [functions]
  rfl

/-- `top` as a `ReadyCallee` of `chainDeclarations`, for every runtime. -/
def topReadyCallee {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} :
    ReadyCallee programCertificate checked runtime projectionIds chainDeclarations chainPrimitives
      functions topDeclaration where
  callee := topInputReady.callee checked runtime
  declaration_eq := rfl
  baseContext_eq := rfl
  functionLookup := topLookup
  ready := topReady

/-! ## The call of `top` in every runtime -/

/-- The primitives of the top half (`Source.Model.prims`: the concrete box relation, no primitive
calls) with the calls answered by the closed call relation of the module `chainDeclarations`. -/
def closedPrimitives : CertiLean.Runtime.Primitives :=
  Source.Model.prims.closeCalls chainDeclarations

/-- The source state at the entry of `top`'s body on `x`: the parameter `x.6` bound to the
`UInt8` scalar `x`. -/
def topEntryState (x : UInt8) : CertiLean.Runtime.State :=
  CertiLean.Runtime.State.empty.write (uniqFVarId 6) (.scalar (.uint8 x))

/--
**The call of `top`'s generated C function runs its body, in every runtime (compiler IR → C refinement).**

For every runtime interface with the scalar-boxing and constructor runtime layers, byte `x`,
memory and continuation, every run of `top`'s body under `closedPrimitives` from
`topEntryState x` is matched by a run of the call of `top`'s lowered function on the `uint8_t`
argument `x` in the concrete Clight model, to a state related to the source result. This is
`ReadyCallee.execution_closed` at `topReadyCallee`, with the declarations of the module ready by
`chainReadyCallees` and the empty source heap related to every memory
(`AllocationStateRelation.ofEmptyHeap`).
-/
theorem topExecution_closed
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {sourceResult : ExecResult (CertiLean.Runtime.model closedPrimitives)}
    (sourceExecution :
      Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty
        (topEntryState x) topCode sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal topLowered.function) [.int x.toUInt32]
            continuation initialMemory)
          traces targetState ∧
        ResultRelation checked runtime closedPrimitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  topReadyCallee.execution_closed (state := CertiLean.Runtime.State.empty)
    (arguments := [.scalar (.uint8 x)])
    (argumentValues := ([.uint8 x] : List CertiLean.Runtime.Scalar).map scalarValue) checked_input
    (chainReadyCallees boxing constructor)
    (fun _ _ _ _ _ primitive => Source.Model.Prim.eq_none (by decide +kernel) primitive)
    topValue_eq topLookup continuation
    (AllocationStateRelation.ofEmptyHeap (reserved := fun _ => False) (digits := .witness) rfl rfl)
    (fun _ reserved => reserved.elim)
    (by rw [topParams_eq]; exact argumentsRelation_scalars _ [.uint8 x])
    (Source.Claim.argumentsCasted_of_entryCheck topInput (by decide +kernel) rfl)
    (by rw [topParams_eq]; exact .cons (.scalar (.uint8 x)) .nil)
    (by rw [topParams_eq]; rfl)
    sourceExecution

/-! ## The return of `top` -/

/-- The readback summaries of the closed calls of `chainDeclarations` at depth `2`, the depth of
the call chain `mid`, `leaf`. -/
abbrev topSummaries :=
  Source.Readback.closedSummaries chainDeclarations
    (Source.Claim.closeCallsSummaries chainDeclarations) Source.Model.enter Source.Model.leave 2

/-- The readback denotation of `top`'s body on `x` returns the heap address `0`, which holds the
`Option.some` object of `lean_box(x)`. -/
theorem topDenote (x : UInt8) :
    (Source.Readback.denote topSummaries topCode Source.Readback.JoinDen.empty
        (topEntryState x)).map (fun outcome => (outcome.1, outcome.2.heap 0)) =
      some (.heap 0,
        some (CertiLean.Runtime.HeapObject.initialConstructor someInfo [.tagged x.toNat])) := by
  rfl

/-- A run of `top`'s body on `x` under `closedPrimitives` returns the heap address `0` in a
state whose heap holds the `Option.some` object of `lean_box(x)` there: `topDenote` by
`Readback.denote_sound`. -/
theorem exists_topClosedSourceRun (x : UInt8) :
    ∃ finalState : CertiLean.Runtime.State,
      finalState.heap 0 =
          some (CertiLean.Runtime.HeapObject.initialConstructor someInfo [.tagged x.toNat]) ∧
        Exec (CertiLean.Runtime.model closedPrimitives) JoinEnv.empty (topEntryState x)
          topCode (.returned (.heap 0) finalState) := by
  obtain ⟨⟨result, finalState⟩, denoted, same⟩ := Option.map_eq_some_iff.1 (topDenote x)
  obtain ⟨rfl, heap⟩ := Prod.mk.inj same
  exact ⟨finalState, heap,
    Source.Readback.denote_sound (σ := topSummaries) (c := closedPrimitives.call)
      (fun _ _ _ _ h =>
        Source.Model.literal?_iff.1 (by erw [Source.Readback.closedSummaries_literal] at h; exact h))
      (fun _ _ _ _ _ h => Source.Claim.closeCallsSummaries_sound chainJoinsScoped 2 h)
      (Source.Guard.scopedOk_sound [] topCode (by decide +kernel))
      (Source.Readback.JoinsRealize.nil _ _ _) denoted⟩

section ReturnedObject

open CertiLean.EmitC.RuntimeRefinement

/--
**The call of `top`'s generated C function returns `some x`.** For every runtime interface
with the scalar-boxing and constructor runtime layers, byte `x`, memory and continuation, the call
of `top`'s function on the `uint8_t` argument `x` in the concrete Clight model, which runs the
internal call of `mid`'s function, returns to `continuation.callContinuation` a pointer to the
start of a valid block whose `int` at byte 0 (`m_rc`) reads `1`, whose 32-bit word at byte 4
reads `0x01010010` (`optionSome_header`), whose packed header tag reads `1`, the constructor
index of `Option.some`, and whose object field `0` holds `lean_box(x)`. This is
`topExecution_closed` at the run `exists_topClosedSourceRun`, read through the heap relation of
the final state.
-/
theorem topReturns_some
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (boxing : ScalarBoxingRuntimeLayer.Includes runtime)
    (constructor : ConstructorRuntimeLayer.Includes runtime checked projectionIds)
    (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ∃ traces finalMemory block,
      ClightSemantics.Steps (clightModel checked runtime)
        (Clight1FunctionEntry checked runtime)
        (.calling (.internal topLowered.function) [.int x.toUInt32] continuation initialMemory)
        traces
        (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      finalMemory.validBlock block ∧
      finalMemory.load .int32 block 0 = some (.int 1) ∧
      finalMemory.load .int32 block 4 = some (.int 0x01010010) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
        block Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int 1) ∧
      Memory.dereference projectionIds.objectPointerType
        finalMemory block (Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord x.toNat)) := by
  obtain ⟨finalState, heap, run⟩ := exists_topClosedSourceRun x
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    topExecution_closed runtime projectionIds boxing constructor x initialMemory continuation run
  cases targetState with
  | returning value finalContinuation finalMemory =>
      obtain ⟨rfl, finalAllocation, _, stateRelated, valueRelated⟩ := related
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp valueRelated
      obtain ⟨valid, rcRead, headerRead, tagRead, fieldRead⟩ :=
        stateRelated.constructors.singleThreadedReads heap rfl rfl
      exact
        ⟨traces, finalMemory, _, steps, valid, rcRead,
          (by rw [← optionSome_header]; exact headerRead), tagRead, fieldRead 0 _ rfl⟩
  | _ => cases related

end ReturnedObject

end

end CertiLean.EndToEnd.CallChain

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Dispatcher
import CertiLeanTest.EndToEnd.ToneOf.Call
import CertiLeanTest.EndToEnd.ToneOf.Callee
import CertiLeanExamples.SingleParameterRoot
import CertiLean.EndToEnd.Closing.Object
import CertiLean.Simulation.Concrete.Reads.Entry

/-!
# The emitted function of `toneOf` and the closed calls of its module

The body of `toneOf` is `let _x.6 := tone c; return _x.6`, and its generated C function calls the
generated C function of `tone`. This module states the facts about that body and its lowering at
the entry of `toneOf`'s Clight function: the emitted placement, the source entry state and the
root invariant `rootInvariant`. `closedPrimitives_callsRefine`: the calls of `closedPrimitives`,
the closed calls of the module `[internalToneDeclaration]` (`Runtime.Primitives.closeCalls`),
refine, by the call knot `callsRefine_closeCalls` and the module theorem
`bodiesRefine_of_moduleCallees` with `toneModuleCallee`, which runs `tone`'s generated function
through the framed located recursive simulation of its body
(`CertiLeanTest.EndToEnd.ToneOf.Callee`). The result of the call of `toneOf`, `toneWord v` on a
constructor index `v < 3` at every runtime interface, is `returns` in `CertiLeanExamples.ToneOf.Certified`,
from `certilean toneOf`.
-/

namespace CertiLean.EndToEnd.ToneOf

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-! ## The body of `toneOf` -/

/-- The impure LCNF body of `toneOf`: the call of `tone`, returned. -/
abbrev code : Code .impure :=
  .let internalCallLet (.return internalCallLet.fvarId)

certilean_certificate value_eq (declaration := internalToneOfDeclaration)

theorem declaration_mem :
    internalToneOfDeclaration ∈ resolved.internalized.declarations.toList := by
  simp [resolved]

/-- The source state at entry: the parameter holds `v`, the heap is empty. -/
def entryState (v : UInt8) : CertiLean.Runtime.State :=
  CertiLean.Runtime.State.empty.write internalToneOfParameter.fvarId
    (.scalar (.uint8 v))

/-- The C name of the parameter of `toneOf`. -/
def parameterName : String := "v_c_5_"

/-- The C name of the local bound to the result of the call. -/
def resultName : String := "v___x_6_"

certilean_certificate parameterBinding

/-! ## The emitted placement -/

/-- The lowering of the parameter list from an empty string table. -/
certilean_certificate parameterLowering (definition := toneOfDefinition)

/-- The lowering state at `_start`: the parameter is the only local. -/
certilean_certificate startState

certilean_certificate startState_locals

/-- The Surface-C body the emitter produces for `toneOf`. -/
certilean_certificate body (context := toneOfContext)

certilean_certificate bodyLowering

/--
The emitted placement of `toneOf`'s body inside its lowered C function: nothing precedes
`_start`, as the parameter is an ordinary C parameter.
-/
certilean_certificate placement (model := clightModel checked) (definition := toneOfDefinition)
    (context := toneOfContext) (lowered := toneOfLowered) (lowered_eq := toneOfLowered_eq)

/-! ## Facts about the lowered function and the emitter context -/

certilean_certificate lowered_parameters (lowered := toneOfLowered)
    (parameters := [(LP64ClightContext.sourceIdentifier parameterName, uint8Type)])

certilean_certificate lowered_variables (lowered := toneOfLowered)
  (variables := [(LP64ClightContext.sourceIdentifier resultName, uint32Type)])

certilean_certificate emitJoinPoints_eq (context := toneOfContext)

certilean_certificate localType (name := toneOfContext_localType) (context := toneOfContext)
    (fvar := internalToneOfParameter.fvarId) (type := uint8)

theorem toneOfContext_local :
    toneOfContext.local internalToneOfParameter.fvarId =
      .ok (.local parameterName .uint8) :=
  context_local_toneOfParameter

/-! ## The source entry state -/

theorem entryState_read {v : UInt8} {fvarId : FVarId}
    {value : CertiLean.Runtime.Value}
    (read : (entryState v).read fvarId = some value) :
    fvarId = internalToneOfParameter.fvarId ∧ value = .scalar (.uint8 v) :=
  CertiLean.Runtime.State.read_write_unbound (fun _ => rfl) read

/-- The entry state is typed by the compiler context. -/
theorem entryState_typed (v : UInt8) :
    SourceStateTyped toneOfContext (entryState v) := by
  intro localId sourceValue read
  obtain ⟨rfl, rfl⟩ := entryState_read read
  exact ⟨uint8, toneOfContext_localType, .scalar (.uint8 v)⟩

/-! ## The root invariant at the function entry -/

/-- `toneOf` calls `tone`, of arity one, and matches on no constructor. -/
def globals : GlobalInfo where
  functionArity name := if name = ``tone then some 1 else none
  constructorTags _ := []

certilean_certificate globalsCovered (context := toneOfContext) (information := toneInformation)

certilean_certificate parameterLookup

certilean_certificate parameterTypeTranslation (type := .uint8)

/-- The checked binding of the parameter at `_start`. -/
def parameterOrigin :
    LocalBindingOrigin toneOfContext LP64ClightContext.context
      startState internalToneOfParameter.fvarId where
  sourceName := parameterName
  sourceSurfaceType := .uint8
  binding := parameterBinding
  localEmission := toneOfContext_local
  bindingLookup := parameterLookup
  typeTranslation := parameterTypeTranslation
  variableKind := rfl

/-- The source parameter is read from its generated local at entry. -/
noncomputable def parameterReads
    {runtime : Concrete.Runtime.Interface}
    (v : UInt8)
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    {entryMemory : Memory.State} {digits : DigitTable}
    (block : Block)
    (lookup :
      entryLocals parameterBinding.identifier =
        some (block, parameterBinding.type))
    (stored :
      Memory.dereference uint8Type entryMemory block Offset.zero .full
        (.int v.toUInt32)) :
    ScopedCapturedReadBoundary checked runtime toneOfContext
      (Scope.empty.addParams [internalToneOfParameter]) startState entryLocals
      entryTemps (BlockAllocation.entry entryMemory.nextBlock digits) entryMemory
      (entryState v) :=
  ScopedCapturedReadBoundary.ofOrigin parameterOrigin entryState_read lookup
    { representation := .uint8 v, allocated := trivial } (fun surface => by cases surface)
    (.lvalue (.local lookup) stored)

/-- The compiler readiness of the body: the call of `tone` on the parameter, returned. -/
theorem codeReady :
    CodeReady globals RuntimeLimits.lean64
      (Scope.empty.addParams [internalToneOfParameter]) code :=
  .letDecl
    ⟨rfl, by
      simp [ArgsReady, Every, ArgReady, Scope.addParams, Scope.addParam,
        Scope.addVariable, Scope.empty, internalToneOfParameter]⟩
    (by
      simp [Scope.Fresh, Scope.addParams, Scope.addParam, Scope.addVariable,
        Scope.empty, internalCallLet, internalToneOfParameter])
    (.return (Or.inl rfl))

/-- The body calls `tone`, not `toneOf`. -/
certilean_certificate selfCallsReady (context := toneOfContext)

/-- The body creates no partial application. -/
def partialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) toneOfContext LP64ClightContext.context
      code :=
  .letDecl () .return

/-- The body creates no partial application in the generated function. -/
def partialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady toneOfContext
      LP64ClightContext.context toneOfLowered.function code :=
  .letDecl () .return

/-- The root runtime invariant of `toneOf` at its function entry. -/
theorem rootInvariant :
    SingleParameterRootInvariant checked toneOfContext toneOfLowered.function startState
      (fun v : UInt8 => .int v.toUInt32) entryState code := fun _ (v : UInt8) _ _ _ _ entry =>
  AllocationRootRuntimeInvariant.ofSingleParameterEntry lowered_parameters rfl
    (by simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits, FixedWidth.zeroExtend, uint8Type])
    rfl rfl globals globalsCovered codeReady (.cons parameterOrigin .nil) (parameterReads v)
    (sourceIdentifiersAgree_of_check (by decide +kernel))
    (localNamesInjective_forDeclaration
      (by decide +kernel))
    entry

certilean_certificate requireFunction_eq (declaration := internalToneOfDeclaration)
    (information := toneOfInformation)

/-! ## With `tone` running its own body -/

/-- The primitives of the top half (`Source.Model.prims`: the concrete literal relation, no
primitive calls) with the calls answered by the closed call relation of the module
`[internalToneDeclaration]`. -/
def closedPrimitives : CertiLean.Runtime.Primitives :=
  Source.Model.prims.closeCalls [internalToneDeclaration]

/-- The calls of `closedPrimitives` refine: each runs the generated function of `tone`. -/
theorem closedPrimitives_callsRefine
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CallsRefine checked runtime projectionIds [internalToneDeclaration] functions
      closedPrimitives.call :=
  callsRefine_closeCalls
    (CallsRefine.of_eq_none fun _ _ _ _ _ primitive =>
      Source.Model.Prim.eq_none (by decide +kernel) primitive)
    (bodiesRefine_of_moduleCallees fun d member => by
      rw [List.mem_singleton] at member
      subst member
      exact toneModuleCallee runtime (fun _ _ _ _ literal => literal) projectionIds
        (by simp [functions]))

end CertiLean.EndToEnd.ToneOf

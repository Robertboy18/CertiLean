/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Claim.ScalarCall
public import CertiLean.EndToEnd.Closing.Module
public import CertiLean.Source.Claim.Image

/-!
# Lean source → C correctness for a closed body with an object result in the final memory

The module route to total correctness (`EndToEnd.Claim.ScalarCall`, `totalCorrect_of_closedBody`) for a
result read from the final memory, over `clightMemorySystem` (outcome: the returned value and the
final memory), on immediate arguments:

* `Immediate`: an argument that is a scalar or a natural number below the small-`Nat` bound as
  the tagged value `lean_box(n)`, with its source value and its Clight value;
  `argumentsRelation_immediates`: every world relates them;
* `ClosedBody`: a declaration of a module `P` with the body `code` whose terminating runs, in the
  model of `Model.prims.closeCalls P`, are `ClightCallRun`s of a Clight function (the refinement
  of a declaration of a module that `lower_refines` gives and `ModuleCallRefines` states), with
  lexically scoped join points in the bodies of `P`; `ClosedBody.ofModuleCallRefinesAt` builds
  one from `ModuleCallRefinesAt` in any runtime interface, and `ClosedBody.ofModuleCallRefines`
  from `ModuleCallRefines`;
* `totalCorrect_of_closedBody_memory`: for a representation `R` of the results at the source that
  transports to a representation `M` in memory (`Represent.Transports`), if for every `a` the
  denotation of the declaration under the closed summaries of `P` (which answer constructor
  allocations and the boxings of small scalars, `closeCallsSummaries`) on the immediate arguments
  `enc a` from the empty state returns a value that represents `f a` in its final state, then
  total correctness holds over `clightMemorySystem` for the outputs `M.outputs`: every outcome represents
  `f a` in the final memory;
* `totalCorrect_of_closedBody_image`: the same for an encoding `E` (`Source.Claim.Image`), from
  the readback equation that the image of the result in the final state (`Image.read?`) is the
  image of `f a`, which a kernel evaluation checks; the outputs are `MemRep.image`;
* `totalCorrect_of_generatedRuntime_image`: the same in the runtime interface
  `GeneratedRuntime base program ids` for every `base` without a transition for a payload
  (`GeneratedRuntime.ExcludesOn base`), with the external functions of the generated runtime
  (`GeneratedRuntime.Payload`: `lean_alloc_ctor`, `lean_ctor_set`, ...), whose calls are
  functional there (`GeneratedRuntime.externalsFunctional`);
  `payloadExternals_of_namedFundefs`: a program
  that defines `lean_alloc_ctor` and `lean_ctor_set` as these external functions;
  `payloadExternals_cons_boxUInt32`: the same with `lean_box_uint32`, the boxing of a `UInt32`
  or a `Char` field;
* `totalCorrect_of_generatedRuntime_image_scalars` and
  `totalCorrect_of_moduleCallRefines_image_scalars`: the same on scalar arguments, the statements
  of `f.certified.total` that `certify` adds for an `Option` or product result, in every
  generated runtime on the module, callee and line routes, and over the dispatcher when that
  statement is not checked.

The first two hold for every runtime interface, the generated-runtime theorems for every base
without a transition for a payload, and the dispatcher theorems at the empty base only.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EndToEnd (scalarValue valueRelation_scalarValue dispatcher dispatcherIds
  excludesOn_empty ModuleCallRefines ModuleCallRefinesAt parametersTyped_of_scalars clightContext)

/-! ## Immediate arguments -/

/-- An immediate argument: a scalar, or a natural number as a tagged value `lean_box(n)`. -/
inductive Immediate where
  /-- The scalar `value`. -/
  | scalar (value : CertiLean.Runtime.Scalar)
  /-- The natural number `payload` as the tagged value `lean_box(payload)`. -/
  | tagged (payload : Nat)

/-- The source value of an immediate argument. -/
def Immediate.source : Immediate → CertiLean.Runtime.Value
  | .scalar value => .scalar value
  | .tagged payload => .tagged payload

/-- The Clight value of an immediate argument: `scalarValue` of a scalar, and the word
`lean_box(n)` of a tagged value. -/
def Immediate.clight : Immediate → Concrete.Value
  | .scalar value => scalarValue value
  | .tagged payload => .long (taggedWord payload)

/-- An immediate argument has a Clight value: a tagged value is below the small-`Nat` bound. -/
def Immediate.Fits : Immediate → Prop
  | .scalar _ => True
  | .tagged payload =>
    payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64

/-- Every world relates immediate arguments that fit to their Clight values. -/
theorem argumentsRelation_immediates (allocation : BlockAllocation) :
    ∀ arguments : List Immediate, (∀ argument ∈ arguments, argument.Fits) →
      allocation.ArgumentsRelation (arguments.map Immediate.source)
        (arguments.map Immediate.clight)
  | [], _ => .nil
  | .scalar value :: arguments, fits =>
    .cons ⟨valueRelation_scalarValue _ value, trivial⟩
      (argumentsRelation_immediates allocation arguments fun argument member =>
        fits argument (List.mem_cons_of_mem _ member))
  | .tagged payload :: arguments, fits =>
    .cons ⟨.tagged payload (fits _ (List.mem_cons_self ..)), trivial⟩
      (argumentsRelation_immediates allocation arguments fun argument member =>
        fits argument (List.mem_cons_of_mem _ member))

/-! ## The payload external functions -/

/-- **The payloads `lean_alloc_ctor` and `lean_ctor_set`.** If `program` defines
`lean_alloc_ctor` as the external function of `ConstructorAllocation` and `lean_ctor_set` as the
external object setter of `ObjectSet`, each of the two names defines an external function of the
generated runtime's payloads `GeneratedRuntime.Payload`: the `external` premise of
`externalCallsClosed_of_names` for these externals (no compilation claim). -/
theorem payloadExternals_of_namedFundefs {program : CheckedProgram}
    (allocCtor : namedFundef program "lean_alloc_ctor" =
      some (.external (ConstructorAllocation.external clightContext)
        ConstructorAllocation.clightParameters
        (RuntimeHeaderClight.objectPointerType clightContext) Clight.defaultCallingConvention))
    (ctorSet : namedFundef program "lean_ctor_set" =
      some (.external (Clight1.ObjectSet.setterExternal clightContext)
        (Clight1.ObjectSet.setterClightParameters clightContext) .void
        Clight.defaultCallingConvention)) :
    ∀ name ∈ ["lean_alloc_ctor", "lean_ctor_set"], ∀ {fundef : Clight.Fundef},
      namedFundef program name = some fundef →
        ∃ function argumentTypes resultType convention,
          fundef = .external function argumentTypes resultType convention ∧
            GeneratedRuntime.Payload function := by
  intro name member fundef hfundef
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · rw [allocCtor] at hfundef
    cases hfundef
    exact ⟨_, _, _, _, rfl, .inr (.inl rfl)⟩
  · rw [ctorSet] at hfundef
    cases hfundef
    exact ⟨_, _, _, _, rfl, .inr (.inr (.inl rfl))⟩

/-- **The payload `lean_box_uint32`.** If `program` defines `lean_box_uint32` as the external
function of the boxing of a `uint32` (`ScalarBoxing.boxExternal`, whose call returns the tagged
word of its argument in the same memory) and every name of `externals` defines an external
function of the generated runtime's payloads `GeneratedRuntime.Payload`, so does every name of
`"lean_box_uint32" :: externals`: the `external` premise of `externalCallsClosed_of_names` for a
body that boxes a `UInt32` or a `Char` (no compilation claim). -/
theorem payloadExternals_cons_boxUInt32 {program : CheckedProgram} {externals : List String}
    (boxUInt32 : namedFundef program "lean_box_uint32" =
      some (.external (ScalarBoxing.boxExternal clightContext .uint32)
        (ScalarBoxing.boxClightParameters clightContext .uint32)
        (ScalarBoxing.boxClightResult clightContext .uint32) Clight.defaultCallingConvention))
    (rest : ∀ name ∈ externals, ∀ {fundef : Clight.Fundef},
      namedFundef program name = some fundef →
        ∃ function argumentTypes resultType convention,
          fundef = .external function argumentTypes resultType convention ∧
            GeneratedRuntime.Payload function) :
    ∀ name ∈ "lean_box_uint32" :: externals, ∀ {fundef : Clight.Fundef},
      namedFundef program name = some fundef →
        ∃ function argumentTypes resultType convention,
          fundef = .external function argumentTypes resultType convention ∧
            GeneratedRuntime.Payload function := by
  intro name member fundef hfundef
  rcases List.mem_cons.mp member with rfl | member
  · rw [boxUInt32] at hfundef
    cases hfundef
    exact ⟨_, _, _, _, rfl, .inr (.inr (.inr (.inr rfl)))⟩
  · exact rest name member hfundef

/-! ## Closed bodies -/

/-- **A declaration of a closed module refined by a Clight function.** The declaration
`declaration` of the module `P` has the body `code`, the bodies of `P` have lexically scoped join
points, and every terminating run of `code` in the model of `Model.prims.closeCalls P`, entered
from a state `state` on arguments of the parameter types of `declaration` bound in the frame
`Model.enter state`, is a `ClightCallRun` of `function` from `state` to
`Model.leave state bodyState` with a result satisfying `resultTyped`. This is the refinement that
`lower_refines` gives for each declaration of a module, and `ModuleCallRefines` states over the
runtime `dispatcher program` (`ClosedBody.ofModuleCallRefines`). -/
structure ClosedBody (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (declaration : Decl .impure) (code : Code .impure) (function : Clight.Function)
    (resultTyped : CertiLean.Runtime.Value → Prop) : Prop where
  /-- Every terminating run of the body is a `ClightCallRun` of `function`. -/
  refines :
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      bindParams (CertiLean.Runtime.model (Model.prims.closeCalls P))
          declaration.params.toList arguments (Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Model.prims.closeCalls P)) .empty entryState code
          (.returned result bodyState) →
      ClightCallRun program runtime projectionIds function resultTyped arguments state
        (Model.leave state bodyState) result
  /-- The declaration is a declaration of the module. -/
  mem : declaration ∈ P
  /-- The declaration has the body `code`. -/
  value : declaration.value = .code code
  /-- The bodies of the module have lexically scoped join points. -/
  joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true

/-- `ModuleCallRefinesAt` in a runtime interface `runtime` at the projection identifiers
`projectionIds` for a declaration of `P` with the body `code` and no void parameter, whose bodies
have lexically scoped join points, is a `ClosedBody` there (`ModuleCallRefinesAt.allArguments`). -/
theorem ClosedBody.ofModuleCallRefinesAt {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    (refines : ModuleCallRefinesAt program runtime projectionIds P function declaration code)
    (mem : declaration ∈ P) (value : declaration.value = .code code)
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
    (nonvoid : declaration.params.toList.all (fun parameter => !parameter.type.isVoid) = true) :
    ClosedBody program runtime projectionIds P declaration code function
      (GeneratedValueType · declaration.type) :=
  ⟨refines.allArguments nonvoid, mem, value, joinsScoped⟩

/-- `ModuleCallRefines` for a declaration of `P` with the body `code` and no void parameter, whose
bodies have lexically scoped join points, is a `ClosedBody` over `dispatcher program`
(`ClosedBody.ofModuleCallRefinesAt` there). -/
theorem ClosedBody.ofModuleCallRefines {program : CheckedProgram} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : ModuleCallRefines program P function declaration code) (mem : declaration ∈ P)
    (value : declaration.value = .code code)
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
    (nonvoid : declaration.params.toList.all (fun parameter => !parameter.type.isVoid) = true) :
    ClosedBody program (dispatcher program) dispatcherIds P declaration code function
      (GeneratedValueType · declaration.type) :=
  ClosedBody.ofModuleCallRefinesAt refines mem value joinsScoped nonvoid

/-- **Lean source → C correctness for a closed body, with the result in the final memory.** Let
`declaration` be a declaration of `P` refined by `function` (`ClosedBody`), the set `S` of Clight
functions be closed under calls into itself and into the external functions of `E` with functional
external calls, and `function` be in `S`. Let `R` transport to `M` (`Represent.Transports`). If
the immediate arguments `enc a` fit and have the parameter types of `declaration`, their Clight
values are fixed by the casts to the parameter types of `function`, and for every `a` the
denotation of `declaration` (`Readback.declDenote`) under the closed summaries of `P` over
`closeCallsSummaries P` at some fuel answers the call on `enc a` from the empty state with a value
that represents `f a` in the final state (the readback), then every execution of
`clightMemorySystem` from a call on the Clight values of `enc a` with a call continuation ends,
and every outcome (returned value and final memory) at which it ends represents `f a` in the
final memory (`M.outputs`). -/
theorem totalCorrect_of_closedBody_memory {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {declaration : Decl .impure} {code : Code .impure}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    (body : ClosedBody program runtime projectionIds P declaration code function resultTyped)
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function) {enc : A → List Immediate}
    (fits : ∀ a, ∀ argument ∈ enc a, argument.Fits) {R : Represent B} {M : MemRep B}
    (transports : R.Transports projectionIds M) {f : A → B}
    (typed : ∀ a, ParametersTyped declaration.params.toList ((enc a).map Immediate.source))
    (casted : ∀ a memory, ArgumentsCasted program runtime memory
      (function.parameters.map Prod.snd) ((enc a).map Immediate.clight))
    (readback : ∀ a, ∃ n finalState result,
      Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          Model.enter Model.leave declaration ((enc a).map Immediate.source)
          CertiLean.Runtime.State.empty = some (finalState, result) ∧
        R.holds finalState (f a) result) :
    TotalCorrect (clightMemorySystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map Immediate.clight)
      (M.outputs program runtime) f :=
  totalCorrect_of_callRuns (projectionIds := projectionIds) closed functional hfunction
    (I := clightInputs program runtime fun a => (enc a).map Immediate.clight) (fun _ _ h => h)
    fun a x hx => by
      obtain ⟨n, finalState, result, answered, holds⟩ := readback a
      erw [Readback.declDenote_code
        (rt := CertiLean.Runtime.model (Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
        (enter := Model.enter) (leave := Model.leave) _ declaration body.value] at answered
      obtain ⟨entryState, bound, hrun⟩ := Option.bind_eq_some_iff.1 answered
      obtain ⟨⟨r, bodyState⟩, hdenote, hpair⟩ := Option.map_eq_some_iff.1 hrun
      cases hpair
      refine ⟨⟨fun _ => False, BlockAllocation.entry x.memory.nextBlock,
          (enc a).map Immediate.source, CertiLean.Runtime.State.empty,
          Model.leave CertiLean.Runtime.State.empty bodyState, r⟩, resultTyped,
        ⟨AllocationStateRelation.ofEmptyHeap rfl rfl, fun _ h => h.elim, ?_, ?_⟩,
        body.refines _ _ _ _ bodyState (typed a)
          ((Source.bindParams_withCall
            (rt := CertiLean.Runtime.model
              (Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
            (Model.prims.closeCalls P).call _ _ _).trans bound) ?_,
        CallSource.readsBack_of_transports transports _ holds x⟩
      · show BlockAllocation.ArgumentsRelation _ _ x.arguments
        rw [show x.arguments = _ from hx]
        exact argumentsRelation_immediates _ _ (fits a)
      · show ArgumentsCasted program runtime x.memory _ x.arguments
        rw [show x.arguments = _ from hx]
        exact casted a x.memory
      · exact Readback.denote_sound
          (σ := Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          (c := (Model.prims.closeCalls P).call)
          (fun _ _ _ _ h =>
            Model.literal?_iff.1 (by erw [Readback.closedSummaries_literal] at h; exact h))
          (fun _ _ _ _ _ h => closeCallsSummaries_sound body.joinsScoped n h)
          (Guard.scopedOk_sound [] code (body.joinsScoped declaration body.mem code body.value))
          (Readback.JoinsRealize.nil _ _ _) hdenote

/-- **Lean source → C correctness for a closed body, with an encoded result in the final memory.**
`totalCorrect_of_closedBody_memory` for the encoding `E` (`Represent.image`, `MemRep.image`,
`image_transports`), from the readback equation: for every `a`, the image at some depth
(`Image.read?`) of the result of the denotation of `declaration` under the closed summaries of `P`
at some fuel, on `enc a` from the empty state, in its final state, is the image of `f a`. Every
outcome at which an execution of `clightMemorySystem` from a call on the Clight values of `enc a`
ends holds the image of `f a` in the final memory. -/
theorem totalCorrect_of_closedBody_image {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {declaration : Decl .impure} {code : Code .impure}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    (body : ClosedBody program runtime projectionIds P declaration code function resultTyped)
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function) {enc : A → List Immediate}
    (fits : ∀ a, ∀ argument ∈ enc a, argument.Fits) (encoding : Encoding B) {f : A → B}
    (typed : ∀ a, ParametersTyped declaration.params.toList ((enc a).map Immediate.source))
    (casted : ∀ a memory, ArgumentsCasted program runtime memory
      (function.parameters.map Prod.snd) ((enc a).map Immediate.clight))
    (readback : ∀ a, ∃ n depth,
      ((Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          Model.enter Model.leave declaration ((enc a).map Immediate.source)
          CertiLean.Runtime.State.empty).bind fun p => Image.read? depth p.1 p.2) =
        some (encoding.image (f a))) :
    TotalCorrect (clightMemorySystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map Immediate.clight)
      ((MemRep.image projectionIds encoding).outputs program runtime) f :=
  totalCorrect_of_closedBody_memory body closed functional hfunction fits
    (image_transports projectionIds encoding) typed casted fun a => by
      obtain ⟨n, depth, answered⟩ := readback a
      obtain ⟨⟨finalState, result⟩, hdenote, hread⟩ := Option.bind_eq_some_iff.1 answered
      exact ⟨n, finalState, result, hdenote, depth, hread⟩

/-- **Lean source → C correctness in a generated runtime, with an encoded result in the final memory.**
`totalCorrect_of_closedBody_image` in the runtime interface `GeneratedRuntime base program ids`
(the data and closure layers over `base`) at the projection identifiers `ids`, for every `base`
without a transition for a payload external function (`GeneratedRuntime.ExcludesOn base`), for a
set `S` of Clight functions closed under calls into itself and into the external functions of the
generated runtime (`GeneratedRuntime.Payload`: `lean_alloc_ctor`, `lean_ctor_set`,
`lean_is_scalar`, `lean_box_uint32` and the reference-count calls), whose calls are functional
there (`GeneratedRuntime.externalsFunctional`). -/
theorem totalCorrect_of_generatedRuntime_image {A B : Type} {base : Concrete.Runtime.Interface}
    (excludes : GeneratedRuntime.ExcludesOn base) {program : CheckedProgram}
    {ids : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {declaration : Decl .impure} {code : Code .impure} {function : Clight.Function}
    (body : ClosedBody program (GeneratedRuntime base program ids) ids P declaration code function
      (GeneratedValueType · declaration.type))
    {S : Clight.Function → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed
      (clightModel program (GeneratedRuntime base program ids))
      (Clight1FunctionEntry program (GeneratedRuntime base program ids)) S GeneratedRuntime.Payload
      callee)
    (hfunction : S function) {enc : A → List Immediate}
    (fits : ∀ a, ∀ argument ∈ enc a, argument.Fits) (encoding : Encoding B) {f : A → B}
    (typed : ∀ a, ParametersTyped declaration.params.toList ((enc a).map Immediate.source))
    (casted : ∀ a memory, ArgumentsCasted program (GeneratedRuntime base program ids) memory
      (function.parameters.map Prod.snd) ((enc a).map Immediate.clight))
    (readback : ∀ a, ∃ n depth,
      ((Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          Model.enter Model.leave declaration ((enc a).map Immediate.source)
          CertiLean.Runtime.State.empty).bind fun p => Image.read? depth p.1 p.2) =
        some (encoding.image (f a))) :
    TotalCorrect (clightMemorySystem program (GeneratedRuntime base program ids) function)
      (clightCallInputs program (GeneratedRuntime base program ids)
        fun a => (enc a).map Immediate.clight)
      ((MemRep.image ids encoding).outputs program (GeneratedRuntime base program ids)) f :=
  totalCorrect_of_closedBody_image body closed (GeneratedRuntime.externalsFunctional excludes)
    hfunction fits encoding typed casted readback

/-- **Lean source → C correctness in a generated runtime on scalar arguments, with an encoded result in the
final memory.** `totalCorrect_of_generatedRuntime_image` for the scalar arguments `enc a` of the
parameter types of `declaration` (`Immediate.scalar`): in `GeneratedRuntime base program ids` for
every `base` without a transition for a payload (`GeneratedRuntime.ExcludesOn base`), every
execution of `clightMemorySystem` from a call on their Clight values (`scalarValue`) ends, and
every outcome at which it ends holds the image of `f a` in the final memory. This is the statement
of `f.certified.total` that `certify` adds on the callee and line routes for an `Option` or product
result (`Tactic.Certify.calleeTotalTheorem?`). -/
theorem totalCorrect_of_generatedRuntime_image_scalars {A B : Type}
    {base : Concrete.Runtime.Interface} (excludes : GeneratedRuntime.ExcludesOn base)
    {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {declaration : Decl .impure} {code : Code .impure}
    {function : Clight.Function}
    (body : ClosedBody program (GeneratedRuntime base program ids) ids P declaration code function
      (GeneratedValueType · declaration.type))
    {S : Clight.Function → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed
      (clightModel program (GeneratedRuntime base program ids))
      (Clight1FunctionEntry program (GeneratedRuntime base program ids)) S GeneratedRuntime.Payload
      callee)
    (hfunction : S function) {enc : A → List CertiLean.Runtime.Scalar} (encoding : Encoding B)
    {f : A → B}
    (typed : ∀ a, (enc a).map CertiLean.Runtime.Scalar.impureType =
      declaration.params.toList.map (·.type))
    (casted : ∀ a memory, ArgumentsCasted program (GeneratedRuntime base program ids) memory
      (function.parameters.map Prod.snd) ((enc a).map scalarValue))
    (readback : ∀ a, ∃ n depth,
      ((Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          Model.enter Model.leave declaration ((enc a).map CertiLean.Runtime.Value.scalar)
          CertiLean.Runtime.State.empty).bind fun p => Image.read? depth p.1 p.2) =
        some (encoding.image (f a))) :
    TotalCorrect (clightMemorySystem program (GeneratedRuntime base program ids) function)
      (clightCallInputs program (GeneratedRuntime base program ids)
        fun a => (enc a).map scalarValue)
      ((MemRep.image ids encoding).outputs program (GeneratedRuntime base program ids)) f := by
  have sourced : ∀ a, ((enc a).map Immediate.scalar).map Immediate.source =
      (enc a).map CertiLean.Runtime.Value.scalar := fun a => by rw [List.map_map]; rfl
  have mappedAt : ∀ a, ((enc a).map Immediate.scalar).map Immediate.clight =
      (enc a).map scalarValue := fun a => by rw [List.map_map]; rfl
  have mapped : (fun a => ((enc a).map Immediate.scalar).map Immediate.clight) =
      fun a => (enc a).map scalarValue := funext mappedAt
  have total := totalCorrect_of_generatedRuntime_image excludes body closed hfunction
    (enc := fun a => (enc a).map Immediate.scalar)
    (fun _ _ member => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 member; trivial) encoding
    (f := f) (fun a => by simp only [sourced]; exact parametersTyped_of_scalars (typed a))
    (fun a memory => by simp only [mappedAt]; exact casted a memory)
    (fun a => (congrArg (fun arguments => ∃ n depth,
      ((Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          Model.enter Model.leave declaration arguments CertiLean.Runtime.State.empty).bind
        fun p => Image.read? depth p.1 p.2) = some (encoding.image (f a))) (sourced a)).mpr
      (readback a))
  rw [mapped] at total
  exact total

/-- **Lean source → C correctness over the dispatcher on scalar arguments, with an encoded result in the
final memory.** `totalCorrect_of_generatedRuntime_image_scalars` at the empty base
(`excludesOn_empty`): the runtime interface `dispatcher program` with the projection identifiers
`dispatcherIds`. This is the statement of `f.certified.total` that `certify` adds for a result of an `Option` or a
product type on the module route (`Tactic.Certify.moduleTotalTheorem?`) and on the callee and
line routes when the statement in every generated runtime is not checked. -/
theorem totalCorrect_of_moduleCallRefines_image_scalars {A B : Type} {program : CheckedProgram}
    {P : List (Decl .impure)} {declaration : Decl .impure} {code : Code .impure}
    {function : Clight.Function}
    (body : ClosedBody program (dispatcher program) dispatcherIds P declaration code function
      (GeneratedValueType · declaration.type))
    {S : Clight.Function → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program (dispatcher program))
      (Clight1FunctionEntry program (dispatcher program)) S GeneratedRuntime.Payload callee)
    (hfunction : S function) {enc : A → List CertiLean.Runtime.Scalar} (encoding : Encoding B)
    {f : A → B}
    (typed : ∀ a, (enc a).map CertiLean.Runtime.Scalar.impureType =
      declaration.params.toList.map (·.type))
    (casted : ∀ a memory, ArgumentsCasted program (dispatcher program) memory
      (function.parameters.map Prod.snd) ((enc a).map scalarValue))
    (readback : ∀ a, ∃ n depth,
      ((Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          Model.enter Model.leave declaration ((enc a).map CertiLean.Runtime.Value.scalar)
          CertiLean.Runtime.State.empty).bind fun p => Image.read? depth p.1 p.2) =
        some (encoding.image (f a))) :
    TotalCorrect (clightMemorySystem program (dispatcher program) function)
      (clightCallInputs program (dispatcher program) fun a => (enc a).map scalarValue)
      ((MemRep.image dispatcherIds encoding).outputs program (dispatcher program)) f :=
  totalCorrect_of_generatedRuntime_image_scalars excludesOn_empty body closed hfunction encoding
    typed casted readback

end CertiLean.Source.Claim

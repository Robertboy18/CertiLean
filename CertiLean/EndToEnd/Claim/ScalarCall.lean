/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.CalleeEntry
public import CertiLean.Source.Claim.ClosedCall

/-!
# Lean source → C correctness for calls on scalar arguments

The closed-call route to total correctness (`Source.Claim.ClosedCall`) for a call of a Clight function on
the Clight values of scalars, entered from the empty source state, with a scalar result:

* `totalCorrect_of_scalarCallRuns`: let the Clight function be in a set closed under calls into
  itself and into external functions with functional calls, and let the Clight values of the
  scalars `enc a` be fixed by the casts to its parameter types. If for every `a` the source call
  on `enc a` from the empty state has a `ClightCallRun` of the function with the result
  `res (f a)`, then total correctness holds over `clightSystem` for the inputs `clightCallInputs` on
  `(enc a).map scalarValue` and the outputs `clightOutputs` on `scalarValue ∘ res`. The source
  call is entered from every Clight call, in the entry world of its memory
  (`AllocationStateRelation.ofEmptyHeap`), and a returned value related to a scalar is the
  Clight value of that scalar;
* `closeCallsSummaries P`: the summaries of the source model (`Model.literal?`, `Model.prim?`
  for the modeled externs and the header rows, the constructor allocations, and the boxings
  of small scalars `boxSmall?`) over the model of the primitives of `Primitives.closeCalls P`.
  `closeCallsSummaries_sound`: a call that the closed summaries of `P` over them
  (`Readback.closedSummaries`) answer at some fuel is a call of
  `(Model.prims.closeCalls P).call`, when the bodies of `P` have lexically scoped join points;
* `totalCorrect_of_closedSummaries`: the same total correctness as `totalCorrect_of_scalarCallRuns`, from
  `CallsRefine` for the calls of `Model.prims.closeCalls P`, the function of `name`, the closed
  set of Clight functions, the parameter types and casts of the scalar arguments, and the readback
  equation: for every `a`, the closed summaries of `P` answer the call of `name` on `enc a` from
  the empty state with the result `res (f a)`;
* `totalCorrect_of_closedBody`: the same total correctness from the refinement of the body of one
  declaration of `P` under the closed calls of `P` (as `lower_refines` gives for each declaration
  of a module and `ModuleCallRefines` states), the closed set of Clight functions, the parameter
  types and casts of the scalar arguments, and the readback equation of the declaration: for every
  `a`, its denotation under the closed summaries of `P` on `enc a` from the empty state returns
  `res (f a)`.

`totalCorrect_of_relatedCallRuns` and `totalCorrect_of_closedBody_related` are the first and the
last for any source and Clight arguments that every world relates (as the immediate arguments of
`EndToEnd.Claim.ImmediateCall` are); the scalar forms are their instances at
`argumentsRelation_scalars`. Each theorem holds for every runtime interface.
-/

@[expose] public section

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EndToEnd (scalarValue valueRelation_scalarValue argumentsRelation_scalars)

/-- **Lean source → C correctness for calls on related arguments, from call runs.** Let the set `S` of
Clight functions be closed under calls into itself and into the external functions of `E`
(`ClightSemantics.ExternalCallsClosed`) with functional external calls, `function` be in `S`,
every world relate the source arguments `source a` to the Clight arguments `clight a`
(`BlockAllocation.ArgumentsRelation`), and the Clight arguments `clight a` be fixed, in every
memory, by the casts to the parameter types of `function`. If for every `a` the source call on
`source a` from the empty state `CertiLean.Runtime.State.empty` has a `ClightCallRun` of
`function` that returns the scalar `res (f a)`, and `scalarValue ∘ res` is injective, then every
execution of `clightSystem` from a call on `clight a` with a call continuation ends, and it ends
with `scalarValue (res (f a))`. -/
theorem totalCorrect_of_relatedCallRuns {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function) {source : A → List CertiLean.Runtime.Value}
    {clight : A → List Concrete.Value}
    (related : ∀ a (allocation : BlockAllocation),
      allocation.ArgumentsRelation (source a) (clight a))
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (casted : ∀ a memory, ArgumentsCasted program runtime memory
      (function.parameters.map Prod.snd) (clight a))
    (runs : ∀ a, ∃ (finalState : CertiLean.Runtime.State)
      (resultTyped : CertiLean.Runtime.Value → Prop),
      ClightCallRun program runtime projectionIds function resultTyped (source a)
        CertiLean.Runtime.State.empty finalState (.scalar (res (f a)))) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime clight)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  (clightSystem_projection program runtime function).totalCorrect
    (totalCorrect_of_callRuns (projectionIds := projectionIds) closed functional hfunction
      (I := clightInputs program runtime clight) (fun _ _ h => h)
      fun a x hx => by
        obtain ⟨finalState, resultTyped, run⟩ := runs a
        refine ⟨⟨fun _ => False, BlockAllocation.entry x.memory.nextBlock, source a,
            CertiLean.Runtime.State.empty, finalState, .scalar (res (f a))⟩, resultTyped,
          ⟨AllocationStateRelation.ofEmptyHeap rfl rfl, fun _ h => h.elim, ?_, ?_⟩, run, ?_⟩
        · show BlockAllocation.ArgumentsRelation _ _ x.arguments
          rw [show x.arguments = _ from hx]
          exact related a _
        · show ArgumentsCasted program runtime x.memory _ x.arguments
          rw [show x.arguments = _ from hx]
          exact casted a x.memory
        · intro _ _ _ _ _ _ related
          exact related.representation.target_unique (valueRelation_scalarValue _ _))

/-- **Lean source → C correctness for scalar calls, from call runs.** Let the set `S` of Clight functions be
closed under calls into itself and into the external functions of `E`
(`ClightSemantics.ExternalCallsClosed`) with functional external calls, `function` be in `S`, and
the Clight values of the scalars `enc a` be fixed, in every memory, by the casts to the parameter
types of `function`. If for every `a` the source call on the scalars `enc a` from the empty state
`CertiLean.Runtime.State.empty` has a `ClightCallRun` of `function` that returns the scalar
`res (f a)`, and `scalarValue ∘ res` is injective, then every execution of `clightSystem` from a
call on `(enc a).map scalarValue` with a call continuation ends, and it ends with
`scalarValue (res (f a))`: `totalCorrect_of_relatedCallRuns` at the scalar arguments, which every
world relates to their Clight values (`argumentsRelation_scalars`). -/
theorem totalCorrect_of_scalarCallRuns {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function) {enc : A → List CertiLean.Runtime.Scalar}
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (casted : ∀ a memory, ArgumentsCasted program runtime memory
      (function.parameters.map Prod.snd) ((enc a).map scalarValue))
    (runs : ∀ a, ∃ (finalState : CertiLean.Runtime.State)
      (resultTyped : CertiLean.Runtime.Value → Prop),
      ClightCallRun program runtime projectionIds function resultTyped ((enc a).map .scalar)
        CertiLean.Runtime.State.empty finalState (.scalar (res (f a)))) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  totalCorrect_of_relatedCallRuns (projectionIds := projectionIds) closed functional hfunction
    (fun a allocation => argumentsRelation_scalars allocation (enc a)) inj casted runs

/-- The boxing of a `uint8`, `uint16` or `uint32` scalar at its own type: the tagged value of the
scalar, in the same state. Every other boxing (of a `uint64`, `usize` or `float`, which allocates
a box, or at another type) is `none`. The supported type is found by the UTF-8 bytes of the name
(`Correspondence.SupportedType.ofExpr?`), so an evaluation compares no strings. -/
def boxSmall? (type : Expr) (value : CertiLean.Runtime.Value) (s : CertiLean.Runtime.State) :
    Option (CertiLean.Runtime.State × CertiLean.Runtime.Value) :=
  match Correspondence.SupportedType.ofExpr? type, value with
  | some .uint8, .scalar (.uint8 x) => some (s, .tagged x.toNat)
  | some .uint16, .scalar (.uint16 x) => some (s, .tagged x.toNat)
  | some .uint32, .scalar (.uint32 x) => some (s, .tagged x.toNat)
  | _, _ => none

/-- `boxSmall?` answers only boxings of the source model (`BoxEvaluation .little`). -/
theorem boxSmall?_sound {type : Expr} {value : CertiLean.Runtime.Value}
    {state state' : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (h : boxSmall? type value state = some (state', result)) :
    CertiLean.Runtime.BoxEvaluation .little type value state state' result := by
  -- Over `boxSmall?`'s own match, not the `ImpureType` patterns, whose match equations stay out of the closure.
  rw [boxSmall?.eq_def] at h
  generalize found : Correspondence.SupportedType.ofExpr? type = supported at h
  split at h <;> cases h
  all_goals
    obtain rfl := Correspondence.SupportedType.ofExpr?_eq_some_iff.mp found
    first | exact .uint8 | exact .uint16 | exact .uint32

/-- The summaries of the source model over the model of the primitives `Model.prims` with the
partial applications at the arities of `P` (the model of `Model.prims.closeCalls P` before its
calls are closed): the literals `Model.literal?`, the calls `Model.prim?`, which answer the
modeled externs and the header rows, the constructor allocations
(`State.constructorAllocation`, every allocation of the model: the boxed scalar `.tagged cidx`
for a constructor with no runtime field, a heap object otherwise) and the boxings of `uint8`,
`uint16` and `uint32` scalars (`boxSmall?`). -/
def closeCallsSummaries (P : List (Decl .impure)) :
    Readback.Summaries
      (CertiLean.Runtime.model (Model.prims.withPartialApply (GlobalInfo.ofDecls P))) where
  literal := Model.literal?
  call := Model.prim?
  ctor info fields state := some (state.constructorAllocation info fields)
  ctor_sound _ _ _ _ _ h :=
    CertiLean.Runtime.ConstructorAllocation.iff_constructorAllocation_eq.mpr (Option.some.inj h)
  box := boxSmall?
  box_sound _ _ _ _ _ h := boxSmall?_sound h

/-- **Soundness of the closed summaries for `closeCalls`.** When the bodies of the module `P` have
lexically scoped join points, a call that the closed summaries of `P` over `closeCallsSummaries P`
answer at some fuel `n` with the final state `finalState` and the result `result` is a call of
`(Model.prims.closeCalls P).call` (`Readback.closedSummaries_sound` with `Model.literal?_iff` and
`Model.prim?_iff`). -/
theorem closeCallsSummaries_sound {P : List (Decl .impure)}
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true) (n : Nat)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (answered :
      (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n).call name
        arguments state = some (finalState, result)) :
    (Model.prims.closeCalls P).call name arguments state finalState result :=
  Readback.closedSummaries_sound
    (rt := CertiLean.Runtime.model (Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
    (base := closeCallsSummaries P) (enter := Model.enter) (leave := Model.leave)
    (prim := Model.prims.call)
    (fun _ _ _ _ h => Model.literal?_iff.1 h) (fun _ _ _ _ _ h => Model.prim?_iff.1 h)
    (fun d hd body hv => Guard.scopedOk_sound [] body (joinsScoped d hd body hv))
    n name arguments state finalState result answered

/-- **Lean source → C correctness for scalar calls of a closed module, from a readback equation.** Let the
typed calls of `Model.prims.closeCalls P` refine over `functions` (`CallsRefine`, for example by
`callsRefine_closeCalls`), `functions` map `name` to `function`, the set `S` of Clight functions be
closed under calls into itself and into the external functions of `E` with functional external
calls, `function` be in `S`, and the bodies of `P` have lexically scoped join points. If the
scalars `enc a` have the parameter types of the declarations of `P` named `name`, their Clight
values are fixed by the casts to the parameter types of `function`, and for every `a` the closed
summaries of `P` over `closeCallsSummaries P` answer the call of `name` on `enc a` from the empty
state with the scalar `res (f a)` at some fuel (the readback equation), and `scalarValue ∘ res` is
injective, then every execution of `clightSystem` from a call on `(enc a).map scalarValue` with a
call continuation ends, and it ends with `scalarValue (res (f a))`. -/
theorem totalCorrect_of_closedSummaries {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (refines :
      CallsRefine program runtime projectionIds P functions (Model.prims.closeCalls P).call)
    {name : Name} {function : Clight.Function} (mapped : functions name = some function)
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function)
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
    {enc : A → List CertiLean.Runtime.Scalar} {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (typed : ∀ a, ModuleArgumentsTyped P name ((enc a).map .scalar))
    (casted : ∀ a memory, ArgumentsCasted program runtime memory
      (function.parameters.map Prod.snd) ((enc a).map scalarValue))
    (readback : ∀ a, ∃ n,
      ((Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n).call name
        ((enc a).map .scalar) CertiLean.Runtime.State.empty).map Prod.snd =
          some (.scalar (res (f a)))) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  totalCorrect_of_scalarCallRuns (projectionIds := projectionIds) closed functional hfunction inj
    casted fun a => by
      obtain ⟨n, answered⟩ := readback a
      obtain ⟨⟨finalState, result⟩, hanswered, hresult⟩ := Option.map_eq_some_iff.1 answered
      obtain rfl : result = .scalar (res (f a)) := hresult
      exact ⟨finalState, _, (refines name _ _ _ _
        ⟨typed a, closeCallsSummaries_sound joinsScoped n hanswered⟩ function mapped).2⟩

/-- **A call run of a body of a closed module, from its readback equation.** Let every
terminating run of the body `code` in the model of `Model.prims.closeCalls P`, entered from a
state `state` on arguments of the parameter types of `declaration` bound in the frame
`Model.enter state`, be a `ClightCallRun` of `function` from `state` to
`Model.leave state bodyState` (the refinement of a declaration of a module), `declaration` be a
declaration of `P` with the body `code`, and the bodies of `P` have lexically scoped join points.
If the source arguments `arguments` have the parameter types of `declaration` and the denotation
of `declaration` (`Readback.declDenote`) under the closed summaries of `P` over
`closeCallsSummaries P` at the fuel `n` answers the call on `arguments` from the empty state with
`result`, then the call has a `ClightCallRun` of `function` from the empty state with the result
`result` (`Readback.denote_sound`). -/
theorem callRun_of_closedBody {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {declaration : Decl .impure} {code : Code .impure}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    (refines :
      ∀ arguments state entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (Model.prims.closeCalls P))
            declaration.params.toList arguments (Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model (Model.prims.closeCalls P)) .empty entryState code
            (.returned result bodyState) →
        ClightCallRun program runtime projectionIds function resultTyped arguments state
          (Model.leave state bodyState) result)
    (mem : declaration ∈ P) (value : declaration.value = .code code)
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
    {arguments : List CertiLean.Runtime.Value}
    (typed : ParametersTyped declaration.params.toList arguments) {n : Nat}
    {result : CertiLean.Runtime.Value}
    (answered :
      (Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          Model.enter Model.leave declaration arguments
          CertiLean.Runtime.State.empty).map Prod.snd = some result) :
    ∃ finalState, ClightCallRun program runtime projectionIds function resultTyped arguments
      CertiLean.Runtime.State.empty finalState result := by
  erw [Readback.declDenote_code
    (rt := CertiLean.Runtime.model (Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
    (enter := Model.enter) (leave := Model.leave) _ declaration value] at answered
  obtain ⟨⟨finalState, returned⟩, hanswered, hresult⟩ := Option.map_eq_some_iff.1 answered
  obtain rfl : returned = result := hresult
  obtain ⟨entryState, bound, hrun⟩ := Option.bind_eq_some_iff.1 hanswered
  obtain ⟨⟨r, bodyState⟩, hdenote, hpair⟩ := Option.map_eq_some_iff.1 hrun
  cases hpair
  refine ⟨_, refines _ _ _ _ bodyState typed
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model (Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
      (Model.prims.closeCalls P).call _ _ _).trans bound) ?_⟩
  exact Readback.denote_sound
    (σ := Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
    (c := (Model.prims.closeCalls P).call)
    (fun _ _ _ _ h =>
      Model.literal?_iff.1 (by erw [Readback.closedSummaries_literal] at h; exact h))
    (fun _ _ _ _ _ h => closeCallsSummaries_sound joinsScoped n h)
    (Guard.scopedOk_sound [] code (joinsScoped declaration mem code value))
    (Readback.JoinsRealize.nil _ _ _) hdenote

/-- **Lean source → C correctness for a body of a closed module on related arguments, from its
refinement.** Let every terminating run of the body `code` in the model of
`Model.prims.closeCalls P`, entered from a state `state` on arguments of the parameter types of
`declaration` bound in the frame `Model.enter state`, be a `ClightCallRun` of `function` from
`state` to `Model.leave state bodyState` (the refinement of a declaration of a module that
`lower_refines` gives, that `ModuleCallRefines` states over the runtime `dispatcher program` and
`ModuleCallRefinesAt` over any runtime). Let `declaration` be a declaration of `P` with the body
`code`, the set `S` of Clight functions be closed under calls into itself and into the external
functions of `E` with functional external calls, `function` be in `S`, and the bodies of `P` have
lexically scoped join points. If every world relates the source arguments `source a` to the Clight
arguments `clight a`, the source arguments have the parameter types of `declaration`, the Clight
arguments are fixed by the casts to the parameter types of `function`, and for every `a` the
denotation of `declaration` (`Readback.declDenote`) under the closed summaries of `P` over
`closeCallsSummaries P` at some fuel answers the call on `source a` from the empty state with the
scalar `res (f a)` (the readback equation), and `scalarValue ∘ res` is injective, then every
execution of `clightSystem` from a call on `clight a` with a call continuation ends, and it ends
with `scalarValue (res (f a))`. -/
theorem totalCorrect_of_closedBody_related {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {declaration : Decl .impure} {code : Code .impure}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    (refines :
      ∀ arguments state entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (Model.prims.closeCalls P))
            declaration.params.toList arguments (Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model (Model.prims.closeCalls P)) .empty entryState code
            (.returned result bodyState) →
        ClightCallRun program runtime projectionIds function resultTyped arguments state
          (Model.leave state bodyState) result)
    (mem : declaration ∈ P) (value : declaration.value = .code code)
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function)
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
    {source : A → List CertiLean.Runtime.Value} {clight : A → List Concrete.Value}
    (related : ∀ a (allocation : BlockAllocation),
      allocation.ArgumentsRelation (source a) (clight a))
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (typed : ∀ a, ParametersTyped declaration.params.toList (source a))
    (casted : ∀ a memory, ArgumentsCasted program runtime memory
      (function.parameters.map Prod.snd) (clight a))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          Model.enter Model.leave declaration (source a)
          CertiLean.Runtime.State.empty).map Prod.snd =
        some (.scalar (res (f a)))) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime clight)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  totalCorrect_of_relatedCallRuns (projectionIds := projectionIds) closed functional hfunction
    related inj casted fun a =>
      let ⟨_, answered⟩ := readback a
      let ⟨finalState, run⟩ := callRun_of_closedBody refines mem value joinsScoped (typed a) answered
      ⟨finalState, _, run⟩

/-- **Lean source → C correctness for a scalar body of a closed module, from its refinement.** Let every
terminating run of the body `code` in the model of `Model.prims.closeCalls P`, entered from a
state `state` on arguments of the parameter types of `declaration` bound in the frame
`Model.enter state`, be a `ClightCallRun` of `function` from `state` to
`Model.leave state bodyState` (the refinement of a declaration of a module that `lower_refines`
gives, and that `ModuleCallRefines` states over the runtime `dispatcher program`). Let
`declaration` be a declaration of `P` with the body `code`, the set `S` of Clight functions be
closed under calls into itself and into the external functions of `E` with functional external
calls, `function` be in `S`, and the bodies of `P` have lexically scoped join points. If the
scalars `enc a` have the parameter types of `declaration`, their Clight values are fixed by the
casts to the parameter types of `function`, and for every `a` the denotation of `declaration`
(`Readback.declDenote`) under the closed summaries of `P` over `closeCallsSummaries P` at some
fuel answers the call on `enc a` from the empty state with the scalar `res (f a)` (the readback
equation), and `scalarValue ∘ res` is injective, then every execution of `clightSystem` from a
call on `(enc a).map scalarValue` with a call continuation ends, and it ends with
`scalarValue (res (f a))`: `totalCorrect_of_closedBody_related` at the scalar arguments
(`argumentsRelation_scalars`). -/
theorem totalCorrect_of_closedBody {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {declaration : Decl .impure} {code : Code .impure}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    (refines :
      ∀ arguments state entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (Model.prims.closeCalls P))
            declaration.params.toList arguments (Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model (Model.prims.closeCalls P)) .empty entryState code
            (.returned result bodyState) →
        ClightCallRun program runtime projectionIds function resultTyped arguments state
          (Model.leave state bodyState) result)
    (mem : declaration ∈ P) (value : declaration.value = .code code)
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function)
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
    {enc : A → List CertiLean.Runtime.Scalar} {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (typed : ∀ a, ParametersTyped declaration.params.toList ((enc a).map .scalar))
    (casted : ∀ a memory, ArgumentsCasted program runtime memory
      (function.parameters.map Prod.snd) ((enc a).map scalarValue))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          Model.enter Model.leave declaration ((enc a).map .scalar)
          CertiLean.Runtime.State.empty).map Prod.snd =
        some (.scalar (res (f a)))) :
    TotalCorrect (clightSystem program runtime function)
      (clightCallInputs program runtime fun a => (enc a).map scalarValue)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  totalCorrect_of_closedBody_related (projectionIds := projectionIds) refines mem value closed
    functional hfunction joinsScoped
    (fun a allocation => argumentsRelation_scalars allocation (enc a)) inj typed casted readback

end CertiLean.Source.Claim

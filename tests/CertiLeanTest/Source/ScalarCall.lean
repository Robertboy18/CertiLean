/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanExamples.FlipLoop.Execution
import CertiLeanTest.EndToEnd.ToneOf.Execution
import CertiLean.EndToEnd.Claim.ScalarCall

/-!
# Total correctness of scalar functions of a closed module from their closed summaries

## `flipLoop`, from the call knot

`flipLoop` (`EndToEnd.FlipLoop`) calls itself on `false` in tail position. The call knot of its
module `[declaration]`, `FlipLoop.closedPrimitives_callsRefine`, is `CallsRefine` for the calls of
`Model.prims.closeCalls [declaration]`: an instance of the refinement premise of
`Source.Claim.totalCorrect_of_closedSummaries`. This file instantiates the other premises:

* `flipClosed`: the C function of `flipLoop` is closed under calls into itself, with no external
  call (`externalCallsClosed_of_names` with `flipNames_check`);
* `flipJoinsScoped`, `flipTyped`, `flipCasted`: the join points of the body are lexically scoped,
  and the bytes of `b` and `x` have the parameter types of `flipLoop` and are fixed by the casts
  to the parameter types of its C function;
* `flipReadback`: the closed summaries of `[declaration]` answer the call of `flipLoop` on the
  bytes of `b` and `x` from the empty state with the byte of `flipLoop b x`, at fuel `2`, by `rfl`
  on each `b`;
* `flipLoop_totalCorrect`: total correctness of `flipLoop` at its Lean definition in every runtime
  interface, by `totalCorrect_of_closedSummaries`. Partial correctness is its `partialCorrect`.

## `tone`, from the refinement of its body

`tone` (`EndToEnd.ToneOf`) maps the three constructors of the enumeration `Color` to `UInt32`
words. `toneBodyRefines` is the refinement of its body under the closed calls of its module
`[internalToneDeclaration]` that `totalCorrect_of_closedBody` takes (the shape of
`ModuleCallRefines`), from the call knot `ToneOf.closedPrimitives_callsRefine` and
`Source.closedCall_body`. `toneClosed`, `toneJoinsScoped`, `toneTyped` and `toneCasted` are the
other premises, and `toneReadback` the readback equation of the declaration on each constructor,
by `kernel_rfl`. `tone_totalCorrect`: total correctness of `tone` at its Lean definition in every runtime
interface, on the byte `colorByte c` of the constructor index of `c`.

## Constructors with no runtime field

The closed summaries answer `Option.none` (`noneInfo`, no object, `usize` or scalar field) with
the boxed scalar `lean_box(0)` and the unchanged state, and `Option.some` (`someInfo`) with the
allocation of its heap object, by `rfl`; `Option.none` is no heap reference in the source model.
-/

namespace CertiLeanTest.Source.ScalarCall

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Source.Claim
open CertiLean.EndToEnd (scalarValue argumentsCasted_of_parametersReady
  parametersTyped_of_scalars dispatcherIds)
noncomputable section

section Flip

open CertiLean.EndToEnd.FlipLoop

/-- The scalar arguments of `flipLoop b x`: the bytes of `b` and `x`. -/
def flipArguments (a : Bool × UInt8) : List CertiLean.Runtime.Scalar :=
  [.uint8 a.1.toUInt8, .uint8 a.2]

/-- The source name of the C function of `flipLoop`. -/
def flipNames : List String := [function.definition.name]

/-- The C function of `flipLoop` calls only itself and its parameters and locals avoid its name,
by `kernel_rfl` (a helper for `flipClosed`, no compilation claim). -/
theorem flipNames_check : namesClosedCheck checked [] flipNames = true := by
  kernel_rfl

/-- The C function of `flipLoop` is closed under calls into itself in
`clightModel checked runtime` with the Clight1 entry, with no external call, by
`externalCallsClosed_of_names`: the `ExternalCallsClosed` premise of total correctness. -/
theorem flipClosed (runtime : Concrete.Runtime.Interface) :
    ClightSemantics.ExternalCallsClosed (clightModel checked runtime)
      (Clight1FunctionEntry checked runtime) (NamedFunctions checked flipNames) (fun _ => False)
      (namedCallee checked ([] ++ flipNames)) :=
  externalCallsClosed_of_names programCertificate.definitionNamesNodup flipNames_check
    fun _ member => (List.not_mem_nil member).elim

/-- The body of `flipLoop` has lexically scoped join points, by `kernel_rfl`. -/
theorem flipJoinsScoped :
    ∀ d ∈ [declaration], ∀ body, d.value = .code body → Source.Guard.scopedOk [] body = true := by
  intro d member body value
  rw [List.mem_singleton.mp member, value_eq] at value
  cases value
  kernel_rfl

/-- The bytes of `b` and `x` have the parameter types of `flipLoop`. -/
theorem flipTyped (a : Bool × UInt8) :
    ModuleArgumentsTyped [declaration] ``flipLoop ((flipArguments a).map .scalar) := by
  intro d member _
  rw [List.mem_singleton.mp member]
  exact parametersTyped_of_scalars (by rw [params_eq]; rfl)

/-- The Clight values of the bytes of `b` and `x` are fixed by the casts to the parameter types of
the C function of `flipLoop`, in every memory. -/
theorem flipCasted (runtime : Concrete.Runtime.Interface) (a : Bool × UInt8)
    (memory : Memory.State) :
    ArgumentsCasted checked runtime memory (lowered.function.parameters.map Prod.snd)
      ((flipArguments a).map scalarValue) :=
  argumentsCasted_of_parametersReady parametersChecked (by rw [params_eq]; rfl)

/-- The answer of the closed summaries of `[declaration]` over `closeCallsSummaries` at fuel `2`
to the call of `flipLoop` on the bytes of `b` and `x` from the empty state: its result. -/
def flipAnswer (b : Bool) (x : UInt8) : Option CertiLean.Runtime.Value :=
  ((Source.Readback.closedSummaries [declaration] (closeCallsSummaries [declaration])
    Source.Model.enter Source.Model.leave 2).call ``flipLoop ((flipArguments (b, x)).map .scalar)
      CertiLean.Runtime.State.empty).map Prod.snd

/-- On `false` the closed summaries answer the byte `x`, by `kernel_rfl` on the functions of `x`
(a helper for `flipReadback`, no compilation claim). -/
theorem flipAnswer_false : flipAnswer false = fun x => some (.scalar (.uint8 x)) := by
  kernel_rfl

/-- On `true` the body calls itself on `false`, and the closed summaries answer the byte `x`, by
`kernel_rfl` on the functions of `x` (a helper for `flipReadback`, no compilation claim). -/
theorem flipAnswer_true : flipAnswer true = fun x => some (.scalar (.uint8 x)) := by
  kernel_rfl

/-- **The readback equation of `flipLoop`.** The closed summaries of `[declaration]` over
`closeCallsSummaries` answer the call of `flipLoop` on the bytes of `b` and `x` from the empty
state with the byte of `flipLoop b x`, at fuel `2` (on `true` the body calls itself on `false`):
`flipAnswer_false` and `flipAnswer_true`. -/
theorem flipReadback (a : Bool × UInt8) :
    ∃ n, ((Source.Readback.closedSummaries [declaration] (closeCallsSummaries [declaration])
      Source.Model.enter Source.Model.leave n).call ``flipLoop ((flipArguments a).map .scalar)
        CertiLean.Runtime.State.empty).map Prod.snd =
      some (.scalar (.uint8 (flipLoop a.1 a.2))) := by
  obtain ⟨b, x⟩ := a
  have result_eq : flipLoop b x = x := by
    cases b <;> simp [flipLoop]
  refine ⟨2, ?_⟩
  rw [result_eq]
  cases b
  · exact congrFun flipAnswer_false x
  · exact congrFun flipAnswer_true x

/-- **Total correctness of `flipLoop` at Lean's spec, from its closed summaries.** For every runtime
interface, every execution of the C function of `flipLoop` from a call on the `int` words of the
bytes of `b` and `x` at a call continuation ends, and every outcome at which it ends is the `int`
word of `flipLoop b x`, by `totalCorrect_of_closedSummaries` with the call knot
`closedPrimitives_callsRefine`, `flipClosed` and `flipReadback`. Partial correctness is its
`partialCorrect`. -/
theorem flipLoop_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem checked runtime lowered.function)
      (clightCallInputs checked runtime fun a => (flipArguments a).map scalarValue)
      (clightOutputs checked runtime (fun b => scalarValue (.uint8 b))
        fun _ _ h => UInt8.toUInt32_inj.1 (by injection h))
      fun a => flipLoop a.1 a.2 :=
  totalCorrect_of_closedSummaries (projectionIds := dispatcherIds) closedPrimitives_callsRefine
    (by simp [functions]) (flipClosed runtime) (fun outside => outside.elim)
    ⟨function.definition.name, List.mem_cons_self .., by kernel_rfl⟩ flipJoinsScoped _
    flipTyped (flipCasted runtime) flipReadback

end Flip

section Tone

open CertiLean.EndToEnd.ToneOf

/-- The byte of the constructor index of a `Color`, the argument of the C function of `tone`. -/
def colorByte : Color → UInt8
  | .red => 0
  | .green => 1
  | .blue => 2

/-- **The body of `tone` refines under the closed calls of its module.** For every runtime
interface, a terminating run of the body of `tone` in the model of
`Source.Model.prims.closeCalls [internalToneDeclaration]`, entered from `state` on arguments of
the parameter types of `tone` bound in the frame `Source.Model.enter state`, is a `ClightCallRun`
of the C function of `tone` from `state` to `Source.Model.leave state bodyState`: the run is a
closed call of `tone` (`Source.closedCall_body`), which the call knot
`closedPrimitives_callsRefine` runs. -/
theorem toneBodyRefines (runtime : Concrete.Runtime.Interface) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped internalToneDeclaration.params.toList arguments →
      bindParams
          (CertiLean.Runtime.model (Source.Model.prims.closeCalls [internalToneDeclaration]))
          internalToneDeclaration.params.toList arguments (Source.Model.enter state) =
        some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls [internalToneDeclaration]))
          .empty entryState toneCode (.returned result bodyState) →
      ClightCallRun checked runtime dispatcherIds toneLowered.function
        (ModuleResultTyped [internalToneDeclaration] ``tone) arguments state
        (Source.Model.leave state bodyState) result := by
  intro arguments state entryState result bodyState typed bound execution
  exact ((closedPrimitives_callsRefine runtime dispatcherIds) ``tone arguments state _ result
    ⟨fun d member _ => by rw [List.mem_singleton.mp member]; exact typed,
      Source.closedCall_body (List.mem_singleton_self _) toneValue_eq
        ((Source.bindParams_withCall
          (rt := CertiLean.Runtime.model (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls [internalToneDeclaration])))
          (Source.Model.prims.closeCalls [internalToneDeclaration]).call _ _ _).symm.trans bound)
        execution⟩
    toneLowered.function (by simp [functions])).2

/-- The source name of the C function of `tone`. -/
def toneNames : List String := [toneDefinition.name]

/-- The C function of `tone` makes no call and its parameters and locals avoid its name, by
`kernel_rfl` (a helper for `toneClosed`, no compilation claim). -/
theorem toneNames_check : namesClosedCheck checked [] toneNames = true := by
  kernel_rfl

/-- The C function of `tone` is closed under calls into itself in `clightModel checked runtime`
with the Clight1 entry, with no external call, by `externalCallsClosed_of_names`. -/
theorem toneClosed (runtime : Concrete.Runtime.Interface) :
    ClightSemantics.ExternalCallsClosed (clightModel checked runtime)
      (Clight1FunctionEntry checked runtime) (NamedFunctions checked toneNames) (fun _ => False)
      (namedCallee checked ([] ++ toneNames)) :=
  externalCallsClosed_of_names
    (by rw [checked_input]; exact programCertificate.definitionNamesNodup) toneNames_check
    fun _ member => (List.not_mem_nil member).elim

/-- The body of `tone` has lexically scoped join points, by `kernel_rfl`. -/
theorem toneJoinsScoped :
    ∀ d ∈ [internalToneDeclaration], ∀ body, d.value = .code body →
      Source.Guard.scopedOk [] body = true := by
  intro d member body value
  rw [List.mem_singleton.mp member, toneValue_eq] at value
  cases value
  kernel_rfl

/-- The byte of a `Color` has the parameter type of `tone`. -/
theorem toneTyped (c : Color) :
    ParametersTyped internalToneDeclaration.params.toList ([CertiLean.Runtime.Scalar.uint8
      (colorByte c)].map .scalar) :=
  parametersTyped_of_scalars rfl

/-- The parameters of `tone` lower to the parameters of its C function, by `decide +kernel`. -/
theorem toneParametersChecked :
    EndToEnd.parametersReady toneContext toneStartState.locals internalToneDeclaration.params.toList
      toneLowered.function.parameters = true := by
  decide +kernel

/-- The Clight value of the byte of a `Color` is fixed by the cast to the parameter type of the C
function of `tone`, in every memory. -/
theorem toneCasted (runtime : Concrete.Runtime.Interface) (c : Color) (memory : Memory.State) :
    ArgumentsCasted checked runtime memory (toneLowered.function.parameters.map Prod.snd)
      ([CertiLean.Runtime.Scalar.uint8 (colorByte c)].map scalarValue) :=
  argumentsCasted_of_parametersReady toneParametersChecked rfl

/-- **The readback equation of `tone`.** The denotation of the declaration of `tone` under the
closed summaries of `[internalToneDeclaration]` over `closeCallsSummaries` at fuel `0` answers
the call on the byte of `c` from the empty state with the word `tone c`, by `kernel_rfl` on each
constructor. -/
theorem toneReadback (c : Color) :
    ∃ n, (Source.Readback.declDenote
        (Source.Readback.closedSummaries [internalToneDeclaration]
          (closeCallsSummaries [internalToneDeclaration]) Source.Model.enter Source.Model.leave n)
        Source.Model.enter Source.Model.leave internalToneDeclaration
        ([CertiLean.Runtime.Scalar.uint8 (colorByte c)].map .scalar)
        CertiLean.Runtime.State.empty).map Prod.snd =
      some (.scalar (.uint32 (tone c))) := by
  refine ⟨0, ?_⟩
  cases c <;> kernel_rfl

/-- **Total correctness of `tone` at Lean's spec, from the refinement of its body.** For every runtime
interface, every execution of the C function of `tone` from a call on the `int` word of the byte
`colorByte c` at a call continuation ends, and every outcome at which it ends is the `int` word
`tone c`, by `totalCorrect_of_closedBody` with `toneBodyRefines`, `toneClosed` and
`toneReadback`. -/
theorem tone_totalCorrect (runtime : Concrete.Runtime.Interface) :
    TotalCorrect (clightSystem checked runtime toneLowered.function)
      (clightCallInputs checked runtime fun c =>
        [CertiLean.Runtime.Scalar.uint8 (colorByte c)].map scalarValue)
      (clightOutputs checked runtime (fun b => scalarValue (.uint32 b)) uint32Value_injective)
      tone :=
  totalCorrect_of_closedBody (toneBodyRefines runtime) (List.mem_singleton_self _) toneValue_eq
    (toneClosed runtime) (fun outside => outside.elim)
    ⟨toneDefinition.name, List.mem_cons_self .., by kernel_rfl⟩ toneJoinsScoped _ toneTyped
    (toneCasted runtime) toneReadback

end Tone

section Nullary

/-- The constructor information of `Option.none` in Lean 4.35's impure LCNF: no object, `usize`
or scalar field. -/
def noneInfo : CtorInfo :=
  { name := ``Option.none, cidx := 0, size := 0, usize := 0, ssize := 0 }

/-- The constructor information of `Option.some` in Lean 4.35's impure LCNF: one object field. -/
def someInfo : CtorInfo :=
  { name := ``Option.some, cidx := 1, size := 1, usize := 0, ssize := 0 }

/-- The closed summaries answer `Option.none` with the boxed scalar `lean_box(0)` and the
unchanged state, as the emitter prints `lean_box(0)` for it. -/
example (state : CertiLean.Runtime.State) :
    (closeCallsSummaries []).ctor noneInfo [] state =
      some (state, CertiLean.Runtime.Value.tagged 0) :=
  rfl

/-- The closed summaries answer `Option.some` with the allocation of its heap object. -/
example (state : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value) :
    (closeCallsSummaries []).ctor someInfo [value] state =
      some (state.allocateConstructor someInfo [value]) :=
  rfl

/-- Negative: `Option.none` is no heap reference in the source model. -/
example (state state' : CertiLean.Runtime.State) (address : CertiLean.Runtime.Address) :
    ¬CertiLean.Runtime.ConstructorAllocation noneInfo [] state state'
      (CertiLean.Runtime.Value.heap address) := by
  rw [CertiLean.Runtime.ConstructorAllocation.scalar_iff rfl]
  rintro ⟨-, ⟨⟩⟩

end Nullary

end

end CertiLeanTest.Source.ScalarCall

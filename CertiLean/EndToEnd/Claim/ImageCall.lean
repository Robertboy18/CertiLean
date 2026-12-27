/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Claim.ObjectCall

/-!
# Lean source → C correctness on arguments read from a heap image, in every runtime interface

The closed-call route to total correctness (`Source.Claim.ClosedCall`) with a scalar result for a call whose
arguments are scalars and values of a heap image (`Concrete.Runtime.HeapImage`: constructor
objects allocated in order in the caller's memory, whose source state has object `i` at the
source address `i`), so that the Lean value of each object argument is read back from the image:

* `ImageArgument`: a scalar, or a value of the image (`Concrete.Runtime.ImageValue`: a tagged
  value `lean_box(n)` or a pointer to one of its objects), with its source value, its Clight value
  given the pointers to the objects, and its well-formedness;
  `argumentsRelation_imageArguments`: a world in which the source value of every well-formed image
  value is represented by its Clight value relates the arguments to their Clight values;
  `ImageValue.generatedValueType_source`: the source value of an image value has every type of
  generated type `lean_object *`; `HeapImage.cast_target`: the cast from `lean_object *` to
  `lean_object *` fixes the Clight value of a well-formed image value;
* `imageInputs`: the inputs that build the image of `a` in the caller's memory, from every memory,
  and pass the Clight values of the arguments of `a`;
* `totalCorrect_of_imageCallRuns`: let the Clight function be in a set closed under calls into
  itself and into external functions with functional calls, the images be well-formed, the
  arguments well-formed among their objects and fixed by the casts to its parameter types. If for
  every `a` the source call on the source values of the arguments from the source state of the
  image has a `ClightCallRun` of the function with the result `res (f a)`, total correctness holds over
  `clightSystem` for `imageInputs` and `clightOutputs` on `scalarValue ∘ res`. The call is entered
  in the world of `HeapImage.exists_stateRelation`;
* `totalCorrect_of_closedBody_images`: the same from the refinement of the body of one
  declaration of a closed module and the readback equation of the declaration from the source
  state of the image;
* `Closing.Input.CalleeEntryReady.totalCorrect_of_images`: the callee route with header-table
  functions or narrow conversions linked to it (`Header.ExternLink`), from the body validation at a
  runtime interface and projection identifiers
  (`Closing.Input.CalleeEntryReady.callRuns_linked_at`), over a set of Clight functions closed
  under calls with no external function. With the body validation of the profile
  `Concrete.Runtime.BodyProfile.everyRuntime` it holds in every runtime interface
  (`Tactic.Certify.calleeImageTotalTheorem?`).

Each theorem holds for every runtime interface.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-! ## Image values at the parameters of a generated function -/

/-- The source value of an image value has every type whose generated type is
`lean_object *`. -/
theorem ImageValue.generatedValueType_source (value : ImageValue) (type : Expr)
    (emission : Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer) :
    GeneratedValueType value.source type := by
  cases value with
  | tagged payload => exact .tagged payload type emission
  | ref index => exact .heap index type emission

/-- The cast from `lean_object *` to `lean_object *` fixes the Clight value of an image value
well-formed among the objects of `image`, at the pointers to the objects of the image built from
any initial memory, in every memory. -/
theorem HeapImage.cast_target {program : CheckedProgram} {runtime : Interface}
    (image : HeapImage) (initialMemory memory : Memory.State) {value : ImageValue}
    (wellFormed : value.WellFormed image.length) :
    (clightModel program runtime).cast (value.target (image.target initialMemory).2)
        (InitializationHeaderClight.objectPointerType LP64ClightContext.context)
        (InitializationHeaderClight.objectPointerType LP64ClightContext.context) memory =
      some (value.target (image.target initialMemory).2) := by
  apply Closure.cast_objectPointer_self
  cases value with
  | tagged payload => exact .inr ⟨_, rfl⟩
  | ref index =>
    have bound : index < (image.target initialMemory).2.length := by
      rw [HeapImage.length_target]
      exact wellFormed
    obtain ⟨block, pointer, -⟩ := HeapImage.writable_target image initialMemory _
      (List.getElem_mem bound)
    refine .inl ⟨block, Offset.zero, ?_⟩
    show (image.target initialMemory).2[index]?.getD .undefined = _
    rw [List.getElem?_eq_getElem bound]
    exact pointer

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Source.Claim

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EndToEnd (scalarValue valueRelation_scalarValue)

/-! ## Arguments read from a heap image -/

/-- An argument of a call on a heap image: a scalar, or a value of the image. -/
inductive ImageArgument where
  /-- The scalar `value`. -/
  | scalar (value : CertiLean.Runtime.Scalar)
  /-- The image value `value`: a tagged value, or a pointer to an object of the image. -/
  | image (value : ImageValue)

/-- The source value of an argument on a heap image. -/
def ImageArgument.source : ImageArgument → CertiLean.Runtime.Value
  | .scalar value => .scalar value
  | .image value => value.source

/-- The Clight value of an argument on a heap image, given the pointers `objects` to the objects
of the image: `scalarValue` of a scalar, and `ImageValue.target` of an image value. -/
def ImageArgument.clight (objects : List Concrete.Value) : ImageArgument → Concrete.Value
  | .scalar value => scalarValue value
  | .image value => value.target objects

/-- An argument on a heap image of `objects` objects is well-formed: an image value is
well-formed among them (`ImageValue.WellFormed`). -/
def ImageArgument.WellFormed (objects : Nat) : ImageArgument → Prop
  | .scalar _ => True
  | .image value => value.WellFormed objects

/-- A world in which the source value of every image value well-formed among `objects` objects is
represented by its Clight value at the pointers `pointers` relates well-formed arguments on the
image to their Clight values. -/
theorem argumentsRelation_imageArguments {allocation : BlockAllocation} {objects : Nat}
    {pointers : List Concrete.Value}
    (values : ∀ value : ImageValue, value.WellFormed objects →
      allocation.ValueRelation value.source (value.target pointers)) :
    ∀ arguments : List ImageArgument, (∀ argument ∈ arguments, argument.WellFormed objects) →
      allocation.ArgumentsRelation (arguments.map ImageArgument.source)
        (arguments.map (ImageArgument.clight pointers))
  | [], _ => .nil
  | argument :: arguments, wellFormed => by
    have rest := argumentsRelation_imageArguments values arguments fun argument member =>
      wellFormed argument (List.mem_cons_of_mem _ member)
    have head := wellFormed argument (List.mem_cons_self ..)
    cases argument with
    | scalar value => exact .cons ⟨valueRelation_scalarValue _ value, trivial⟩ rest
    | image value => exact .cons (values value head) rest

/-- The inputs that build the heap image `image a` in the caller's memory, from every memory, and
pass the Clight values of the arguments `args a` at the pointers to its objects. -/
def imageInputs {A : Type} (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (image : A → HeapImage) (args : A → List ImageArgument) :
    Inputs A (ClightCall program runtime) :=
  clightSetupInputs program runtime fun a memory =>
    (((image a).target memory).1, (args a).map (ImageArgument.clight ((image a).target memory).2))

/-! ## Total correctness -/

/-- **Lean source → C correctness for calls on a heap image, from call runs.** Let the set `S` of Clight
functions be closed under calls into itself and into the external functions of `E`
(`ClightSemantics.ExternalCallsClosed`) with functional external calls, `function` be in `S`,
every image `image a` be well-formed, every argument of `args a` be well-formed among its objects,
and the Clight values of the arguments, at the pointers to the objects of the image built from
every memory, be fixed by the casts to the parameter types of `function` in every memory. If for
every `a` the source call on the source values of `args a` from the source state of `image a`
(`HeapImage.source`) has a `ClightCallRun` of `function` that returns the scalar `res (f a)`, and
`scalarValue ∘ res` is injective, then every execution of `clightSystem` from a call on the image
of `a` built in any memory (`imageInputs`) with a call continuation ends, and it ends with
`scalarValue (res (f a))`. The source call is entered in the world of
`HeapImage.exists_stateRelation`, keeping no caller block. -/
theorem totalCorrect_of_imageCallRuns {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function) {image : A → HeapImage} (wellFormed : ∀ a, (image a).WellFormed)
    {args : A → List ImageArgument}
    (argumentsWellFormed : ∀ a, ∀ argument ∈ args a, argument.WellFormed (image a).length)
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (casted : ∀ a memory initialMemory, ArgumentsCasted program runtime memory
      (function.parameters.map Prod.snd)
      ((args a).map (ImageArgument.clight ((image a).target initialMemory).2)))
    (runs : ∀ a, ∃ (finalState : CertiLean.Runtime.State)
      (resultTyped : CertiLean.Runtime.Value → Prop),
      ClightCallRun program runtime projectionIds function resultTyped
        ((args a).map ImageArgument.source) (image a).source finalState
        (.scalar (res (f a)))) :
    TotalCorrect (clightSystem program runtime function)
      ((imageInputs program runtime image args).atCalls fun _ _ h => h)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  (clightSystem_projection program runtime function).totalCorrect
    (totalCorrect_of_callRuns (projectionIds := projectionIds) closed functional hfunction
      (fun _ _ h => h) fun a x hx => by
        obtain ⟨initialMemory, memory_eq, arguments_eq⟩ := hx
        obtain ⟨finalState, resultTyped, run⟩ := runs a
        obtain ⟨allocation, relation, values⟩ :=
          HeapImage.exists_stateRelation projectionIds (image a) (wellFormed a) initialMemory
        refine ⟨⟨fun _ => False, allocation, (args a).map ImageArgument.source,
            (image a).source, finalState, .scalar (res (f a))⟩, resultTyped,
          ⟨?_, fun _ h => h.elim, ?_, ?_⟩, run, ?_⟩
        · rw [← memory_eq]
          exact { relation with avoidsReserved := fun _ _ h => h }
        · rw [← arguments_eq]
          exact argumentsRelation_imageArguments values (args a) (argumentsWellFormed a)
        · rw [← arguments_eq]
          exact casted a x.memory initialMemory
        · intro _ _ _ _ _ _ related
          exact related.representation.target_unique (valueRelation_scalarValue _ _))

/-- **Lean source → C correctness for a body of a closed module on a heap image, from its refinement.** Let
every terminating run of the body `code` in the model of `Model.prims.closeCalls P`, entered from
a state `state` on arguments of the parameter types of `declaration` bound in the frame
`Model.enter state`, be a `ClightCallRun` of `function` from `state` to
`Model.leave state bodyState` (`ModuleCallRefinesAt.allArguments` gives it without a void
parameter). Let `declaration` be a declaration of `P`
with the body `code`, the set `S` of Clight functions be closed under calls into itself and into
the external functions of `E` with functional external calls, `function` be in `S`, and the
bodies of `P` have lexically scoped join points. If the images `image a` are well-formed, the
arguments `args a` are well-formed among their objects, have the parameter types of
`declaration` and Clight values fixed by the casts to the parameter types of `function`, and for
every `a` the denotation of `declaration` (`Readback.declDenote`) under the closed summaries of
`P` over `closeCallsSummaries P` at some fuel answers the call on the source values of `args a`
from the source state of `image a` with the scalar `res (f a)` (the readback equation), and
`scalarValue ∘ res` is injective, then every execution of `clightSystem` from a call on the image
of `a` built in any memory (`imageInputs`) with a call continuation ends, and it ends with
`scalarValue (res (f a))`. -/
theorem totalCorrect_of_closedBody_images {A B : Type} {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {declaration : Decl .impure} {code : Code .impure}
    {function : Clight.Function}
    (refines :
      ∀ arguments state entryState result bodyState,
        ParametersTyped declaration.params.toList arguments →
        bindParams (CertiLean.Runtime.model (Model.prims.closeCalls P))
            declaration.params.toList arguments (Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model (Model.prims.closeCalls P)) .empty entryState code
            (.returned result bodyState) →
        ClightCallRun program runtime projectionIds function
          (GeneratedValueType · declaration.type) arguments state
          (Model.leave state bodyState) result)
    (mem : declaration ∈ P) (value : declaration.value = .code code)
    {S : Clight.Function → Prop} {E : Clight.ExternalFunction → Prop}
    {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel program runtime)
      (Clight1FunctionEntry program runtime) S E callee)
    (functional : ClightSemantics.ExternalsFunctional (clightModel program runtime) E)
    (hfunction : S function)
    (joinsScoped : ∀ d ∈ P, ∀ body, d.value = .code body → Guard.scopedOk [] body = true)
    {image : A → HeapImage} (wellFormed : ∀ a, (image a).WellFormed)
    {args : A → List ImageArgument}
    (argumentsWellFormed : ∀ a, ∀ argument ∈ args a, argument.WellFormed (image a).length)
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (typed : ∀ a, ParametersTyped declaration.params.toList ((args a).map ImageArgument.source))
    (casted : ∀ a memory initialMemory, ArgumentsCasted program runtime memory
      (function.parameters.map Prod.snd)
      ((args a).map (ImageArgument.clight ((image a).target initialMemory).2)))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries P (closeCallsSummaries P) Model.enter Model.leave n)
          Model.enter Model.leave declaration ((args a).map ImageArgument.source)
          (image a).source).map Prod.snd =
        some (.scalar (res (f a)))) :
    TotalCorrect (clightSystem program runtime function)
      ((imageInputs program runtime image args).atCalls fun _ _ h => h)
      (clightOutputs program runtime (fun b => scalarValue (res b)) inj) f :=
  totalCorrect_of_imageCallRuns (projectionIds := projectionIds) closed functional hfunction
    wellFormed argumentsWellFormed inj casted fun a => by
      obtain ⟨n, answered⟩ := readback a
      erw [Readback.declDenote_code
        (rt := CertiLean.Runtime.model (Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
        (enter := Model.enter) (leave := Model.leave) _ declaration value] at answered
      obtain ⟨⟨finalState, result⟩, hanswered, hresult⟩ := Option.map_eq_some_iff.1 answered
      obtain rfl : result = .scalar (res (f a)) := hresult
      obtain ⟨entryState, bound, hrun⟩ := Option.bind_eq_some_iff.1 hanswered
      obtain ⟨⟨r, bodyState⟩, hdenote, hpair⟩ := Option.map_eq_some_iff.1 hrun
      cases hpair
      refine ⟨_, _, refines _ _ _ _ bodyState (typed a)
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

end CertiLean.Source.Claim

namespace CertiLean.EndToEnd.Closing.Input

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.Source CertiLean.Source.Claim

variable {input : Closing.Input}

/-- **Lean source → C correctness for the callee route on a heap image, at a runtime interface.** For an
input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a list `links`
of extern names with Clight functions, each the function of the table body of its name
or of its narrow conversion (`Header.ExternLink`), a set `S` of Clight functions that holds
`input.function` (`hfunction`) and is closed under the calls of the callee predicate `callee` with
no external function (`closed`), and a body with lexically scoped join points (`bodyScoped`), the
body validation at the runtime interface `runtime` and the projection identifiers `projectionIds`
over the function map `input.linkedFunctions links` (`bodyReady`) gives the refinement there
(`CalleeEntryReady.callRuns_linked_at`), and with well-formed images `image a`, arguments
`args a` well-formed among their objects, of the parameter types of the declaration and with Clight
values fixed by the casts, and the readback equation of the declaration from the source state of the
image, total correctness in `runtime` on the image of `a` built in any memory
(`totalCorrect_of_closedBody_images`). -/
theorem CalleeEntryReady.totalCorrect_of_images {A B : Type} (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (bodyReady :
      CalleeBodyReady input.programCertificate input.program runtime projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (input.linkedFunctions links) (ready.callee body input.program runtime) input.code)
    {S : Clight.Function → Prop} {callee : Clight.Expr → Bool}
    (closed : ClightSemantics.ExternalCallsClosed (clightModel input.program runtime)
      (Clight1FunctionEntry input.program runtime) S (fun _ => False) callee)
    (hfunction : S input.function)
    (bodyScoped : Guard.scopedOk [] input.code = true)
    {image : A → HeapImage} (wellFormed : ∀ a, (image a).WellFormed)
    {args : A → List ImageArgument}
    (argumentsWellFormed : ∀ a, ∀ argument ∈ args a, argument.WellFormed (image a).length)
    {res : B → CertiLean.Runtime.Scalar}
    (inj : ∀ b b', scalarValue (res b) = scalarValue (res b') → b = b') {f : A → B}
    (typed : ∀ a,
      ParametersTyped input.declaration.params.toList ((args a).map ImageArgument.source))
    (casted : ∀ a memory initialMemory, ArgumentsCasted input.program runtime memory
      (input.function.parameters.map Prod.snd)
      ((args a).map (ImageArgument.clight ((image a).target initialMemory).2)))
    (readback : ∀ a, ∃ n,
      (Readback.declDenote
          (Readback.closedSummaries [input.declaration] (closeCallsSummaries [input.declaration])
            Source.Model.enter Source.Model.leave n)
          Source.Model.enter Source.Model.leave input.declaration
          ((args a).map ImageArgument.source) (image a).source).map Prod.snd =
        some (.scalar (res (f a)))) :
    TotalCorrect (clightSystem input.program runtime input.function)
      ((imageInputs input.program runtime image args).atCalls fun _ _ h => h)
      (clightOutputs input.program runtime (fun b => scalarValue (res b)) inj) f :=
  totalCorrect_of_closedBody_images (P := [input.declaration])
    (ready.callRuns_linked_at body links linked runtime projectionIds bodyReady)
    (List.mem_singleton_self _) ready.value closed (fun h => h.elim) hfunction
    (by
      intro d member body value
      rw [List.mem_singleton] at member
      subst member
      rw [ready.value] at value
      cases value
      exact bodyScoped)
    wellFormed argumentsWellFormed inj typed casted readback

end CertiLean.EndToEnd.Closing.Input

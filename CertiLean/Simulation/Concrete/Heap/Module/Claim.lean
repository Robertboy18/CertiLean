/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Module.Boundary

/-!
# Counted modules with scalar results as Clight claims

The top-level counted call run of `CountedModule.returning_of_imageArguments` in the form of
`Source.Claim.ReturnsCorrectly`, for a generated function with a scalar result:

* `BlockAllocation.ValueRelation.eq_scalarValue`: the Clight value related to a scalar is its
  `scalarValue`.
* `CountedSignature.PlacedInputs`: inputs of a counted signature placed as `ImageArguments`, typed,
  at the parameter floors and cast to the parameter types in every memory; its `inputs` are the
  calls from the placed memories and arguments at every call continuation.
* `CountedModule.returnsCorrectly_of_imageArguments`: if the closed call of the source function on
  the placed arguments of every input `a` returns the scalar `result (spec a)`, the generated
  function returns `scalarValue (result (spec a))` from every placed input.

Proof scope: `ReturnsCorrectly`, the existential form, neither partial correctness nor total correctness. The source
calls are the closed calls of `Source.closedCall` over `Runtime.model primitives`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EndToEnd
open CertiLean.Source.Claim
open CertiLean.Simulation.Concrete.Heap

/-- The Clight value that an allocation relates to a scalar is the scalar's `scalarValue`. -/
theorem BlockAllocation.ValueRelation.eq_scalarValue {allocation : BlockAllocation}
    {scalar : CertiLean.Runtime.Scalar} {value : Concrete.Value}
    (related : allocation.ValueRelation (.scalar scalar) value) : value = scalarValue scalar :=
  related.representation.target_unique (valueRelation_scalarValue _ scalar)

/-- Inputs `A` of the counted signature `signature`, placed as the `ImageArguments` `arguments a`:
the source arguments have the parameter types (`typed`) and meet the parameter floors (`meets`),
and the Clight arguments are cast to the parameter types in every memory (`casted`). -/
structure CountedSignature.PlacedInputs
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified : Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    (signature : CountedSignature certified program runtime) (A : Type) where
  /-- The placed arguments of every input. -/
  arguments : A → ImageArguments
  /-- The source arguments have the parameter types. -/
  typed : ∀ a, ParametersTyped signature.callee.declaration.params.toList (arguments a).sources
  /-- The source arguments meet the parameter floors in the image heap. -/
  meets : ∀ a, ParametersAtLeast signature.floor (arguments a).image.source.heap
    signature.callee.declaration.params.toList (arguments a).sources
  /-- The Clight arguments are cast to the parameter types in every memory. -/
  casted : ∀ a initialMemory, ArgumentsCasted program runtime
    ((arguments a).image.target initialMemory).1
    (signature.callee.lowered.function.parameters.map Prod.snd)
    ((arguments a).targets initialMemory)

/-- The calls of the placed inputs: the memory and arguments of `arguments a` placed in some
memory, at every call continuation. -/
def CountedSignature.PlacedInputs.inputs
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified : Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {signature : CountedSignature certified program runtime} {A : Type}
    (placed : signature.PlacedInputs A) : Inputs A (ClightCall program runtime) :=
  (clightSetupInputs program runtime fun a initialMemory =>
      (((placed.arguments a).image.target initialMemory).1,
        (placed.arguments a).targets initialMemory)).atCalls
    fun _ _ represented => represented

/-- **`ReturnsCorrectly`, neither partial correctness nor total correctness.** If the closed call of `name` on the placed
source arguments of every input `a` returns the scalar `result (spec a)`, the generated function of
`name` in a `CountedModule` returns `scalarValue (result (spec a))` from every placed input
(`CountedModule.returning_of_imageArguments`, `BlockAllocation.ValueRelation.eq_scalarValue`). -/
theorem CountedModule.returnsCorrectly_of_imageArguments
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified : Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CountedModule projectionIds primitives P signatures)
    {name : Name} {signature : CountedSignature certified program runtime}
    (signature_eq : signatures name = some signature) {A B : Type}
    (placed : signature.PlacedInputs A) {headroom : Nat}
    (room : 1 + (headroom + signature.cost) < 2 ^ 31)
    (result : B → CertiLean.Runtime.Scalar)
    (injective : ∀ b b', scalarValue (result b) = scalarValue (result b') → b = b')
    (spec : A → B)
    (source : ∀ a, ∃ finalState,
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name (placed.arguments a).sources (placed.arguments a).image.source
        finalState (.scalar (result (spec a)))) :
    ReturnsCorrectly (clightRun program runtime signature.callee.lowered.function) placed.inputs
      (clightOutputs program runtime (fun b => scalarValue (result b)) injective) spec := by
  rintro a ⟨arguments, memory, continuation⟩ ⟨⟨initialMemory, memory_eq, arguments_eq⟩, isCall⟩
  obtain ⟨_, -, returns⟩ := module.returning_of_imageArguments signature_eq
    (placed.arguments a) initialMemory room (placed.typed a) (placed.meets a)
    (placed.casted a initialMemory)
  obtain ⟨_, call⟩ := source a
  obtain ⟨value, finalMemory, _, traces, steps, -, related⟩ := returns call isCall
  dsimp only at memory_eq arguments_eq
  subst memory_eq arguments_eq
  exact ⟨value, ⟨traces, finalMemory, steps⟩, related.eq_scalarValue⟩

end CertiLean.CompCert.V318.Concrete.Runtime

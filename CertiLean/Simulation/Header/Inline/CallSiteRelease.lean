/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.CallSiteFrom
public import CertiLean.Simulation.Claim.ArrayToList

/-!
# Calls that release their argument and build a heap image, as owned-call steps

* `CallsReturnOwned.release`: at every runtime interface, a call of an external function on one
  owned object whose count the drop of `lean_dec_ref` keeps (`RcModel.decRef rc = some rc'`: a
  persistent count, a count above 1, a thread-shared count other than `-1`) is a step of
  `CallsReturnOwned` when every memory `released` of that release (`DecRefRuntimeLayer.Release`,
  a store of its count or no write) has a call of the function that returns some value in the
  memory of some heap image built from `released` (`HeapImage.target`), for every function, every
  object and every image. The call preserves the blocks of the calling memory outside `owned`: the
  release writes only the count of the owned object, and the image adds new blocks.
* `CallsReturnOwned.arrayToList`: at the `lean_array_to_list` model runtime
  `externalUnion base (ArrayToListRuntimeLayer.Call base)`, a call of `lean_array_to_list`
  (`Array.toList`) on an owned array of the boxes `lean_box(index a)` of the entries of `xs`
  (`BoxedArray`) whose count the drop keeps is a step of `CallsReturnOwned`, for every element type
  with an injective `index` and every list `xs`. The state after the call has the release of the
  array and the list of `xs` built from the memory of the release
  (`ArrayToListRuntimeLayer.arrayToListMemory`, `arrayToListValue`), held by
  `Encoding.list (Encoding.tagged index injective)` (`ArrayToListRuntimeLayer.holds_toList`) and
  fresh (`MemRep.Fresh`, `ArrayToListRuntimeLayer.fresh_toList`) when `xs` is not empty. An array
  whose release frees it (count 1, or a thread-shared `-1`) or that has a pointer element has no
  model call (`ArrayToListRuntimeLayer.Call`), so the step does not cover it.

`CallsReturnOwned.stringData` (`CertiLean/Simulation/Header/Inline/CallSiteString.lean`) is the
step of `CallsReturnOwned.release` at `lean_string_data`. Neither step states anything about the
machine code of the runtime function: its model is the layer of the call
(`ArrayToListRuntimeLayer.Call`, `CertiLean/Simulation/Claim/ArrayToList.lean`, in docs/TRUST.md).
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim

/-- **The call of a function that releases its argument and builds a heap image.** At every
runtime interface `runtime`, let `identifier` name the external definition of `external`. When
from every state of `S` the arguments `args` evaluate to `[.pointer block 0]` for an owned object
at `block` whose count `rc` the drop of `lean_dec_ref` keeps (`RcModel.decRef rc = some rc'`) and
whose count word is writable, and every memory `released` of that release
(`DecRefRuntimeLayer.Release`) has a heap image `image`, a trace and a value `v` such that
`external` called on `[.pointer block 0]` returns `v` in the memory of `image` built from
`released` and that memory with `v` in `result` is a state of `S'`, from which the pending
statements return `w`, then the call followed by `pending` returns `w` from every state of `S`. -/
theorem CallsReturnOwned.release {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment (clightModel program runtime)}
    {owned : Concrete.Block → Prop} {result : Option Clight.Ident}
    {identifier : Clight.Ident} {external : Clight.ExternalFunction}
    {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program runtime).Value) →
        TempEnvironment (clightModel program runtime) → Prop}
    {w : (clightModel program runtime).Value}
    (target : ExternalTarget program function identifier external argumentTypes resultType
      convention)
    (hargs : ∀ memory var temps, S memory var temps →
      ∃ (block : Concrete.Block) (rc rc' : Int32),
        evalArgs? (clightModel program runtime) var temps memory args argumentTypes =
            some [.pointer block Concrete.Offset.zero] ∧
          owned block ∧
          DecRef.CountAt memory block Concrete.Offset.zero rc ∧
          CertiLean.Runtime.RcModel.decRef rc = some rc' ∧
          memory.validAccess .int32 block 0 .writable = true ∧
          ∀ released, DecRefRuntimeLayer.Release memory block released →
            ∃ (image : HeapImage) (trace : runtime.Trace) (v : Concrete.Value),
              (clightModel program runtime).externalCall external
                  [.pointer block Concrete.Offset.zero] memory trace v
                  (image.target released).1 ∧
                S' (image.target released).1 var (setOptionalTemp result v temps))
    (hrest : CallsReturnOwned program runtime function locals owned .skip pending S' w) :
    CallsReturnOwned program runtime function locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  .external target (fun memory var temps hS => by
    obtain ⟨block, rc, rc', evaluated, inside, count, dropped, writable, next⟩ :=
      hargs memory var temps hS
    obtain ⟨released, release, effect⟩ :=
      DecRefRuntimeLayer.exists_release_of_decRef count writable dropped
    have kept : memory.PreservesBlocksOutside owned released := by
      rcases effect with stored | ⟨-, rfl⟩
      · exact (Memory.State.PreservesBlocksOutside.refl owned memory).store (.inr inside) stored
      · exact Memory.State.PreservesBlocksOutside.refl owned _
    obtain ⟨image, trace, v, call, state⟩ := next released release
    exact ⟨_, evaluated, trace, _, v,
      kept.trans ((HeapImage.preservesExistingBlocks_target image released).outside owned),
      call, state⟩) hrest

/-- **The call of `lean_array_to_list` over its model layer, on a boxed array that the drop
keeps.** At the runtime `externalUnion base (ArrayToListRuntimeLayer.Call base)`, let
`identifier` name the external definition of `lean_array_to_list`, and let `index` be injective.
When from every state of `S` the arguments `args` evaluate to `[.pointer block 0]` for an owned
array at `block` of the boxes `lean_box(index a)` of the entries of a list `xs` (`BoxedArray`)
whose count `rc` the drop of `lean_dec_ref` keeps and whose count word is writable, and every
memory `released` of that release gives, with the list of `xs` built from it in `result` (held by
`Encoding.list (Encoding.tagged index injective)`, and fresh from `released` when `xs` is not
empty), a state of `S'`, from which the pending statements return `w`, then the call followed by
`pending` returns `w` from every state of `S`. -/
theorem CallsReturnOwned.arrayToList {program : CheckedProgram}
    {base : Concrete.Runtime.Interface} {function : Clight.Function}
    {locals : LocalEnvironment
      (clightModel program (externalUnion base (ArrayToListRuntimeLayer.Call base)))}
    {owned : Concrete.Block → Prop} {result : Option Clight.Ident}
    {identifier : Clight.Ident} {argumentTypes : List Clight.CType} {resultType : Clight.CType}
    {convention : Clight.CallingConvention} {args : List Clight.Expr}
    {pending : List Clight.Statement}
    {S S' : Memory.State →
      (Clight.Ident → Clight.CType → Option (clightModel program
        (externalUnion base (ArrayToListRuntimeLayer.Call base))).Value) →
        TempEnvironment
          (clightModel program (externalUnion base (ArrayToListRuntimeLayer.Call base))) →
          Prop}
    {w : (clightModel program (externalUnion base (ArrayToListRuntimeLayer.Call base))).Value}
    (projectionIds : ProjectionHeaderClight.Identifiers) {B : Type} (index : B → Nat)
    (injective : ∀ b b', index b = index b' → b = b')
    (target : ExternalTarget program function identifier
      (ArrayToListRuntimeLayer.arrayToListExternal LP64ClightContext.context)
      argumentTypes resultType convention)
    (hargs : ∀ memory var temps, S memory var temps →
      ∃ (block : Concrete.Block) (xs : List B) (rc rc' : Int32),
        evalArgs? (clightModel program (externalUnion base (ArrayToListRuntimeLayer.Call base)))
            var temps memory args argumentTypes = some [.pointer block Concrete.Offset.zero] ∧
          owned block ∧
          BoxedArray memory block (xs.map index) ∧
          DecRef.CountAt memory block Concrete.Offset.zero rc ∧
          CertiLean.Runtime.RcModel.decRef rc = some rc' ∧
          memory.validAccess .int32 block 0 .writable = true ∧
          ∀ released, DecRefRuntimeLayer.Release memory block released →
            (MemRep.image projectionIds (Encoding.list (Encoding.tagged index injective))).holds
                (ArrayToListRuntimeLayer.arrayToListMemory (xs.map index) released) xs
                (ArrayToListRuntimeLayer.arrayToListValue (xs.map index) released) →
            (xs ≠ [] →
              (MemRep.image projectionIds (Encoding.list (Encoding.tagged index injective))).Fresh
                released (ArrayToListRuntimeLayer.arrayToListMemory (xs.map index) released) xs
                (ArrayToListRuntimeLayer.arrayToListValue (xs.map index) released)) →
            S' (ArrayToListRuntimeLayer.arrayToListMemory (xs.map index) released) var
              (setOptionalTemp result
                (ArrayToListRuntimeLayer.arrayToListValue (xs.map index) released) temps))
    (hrest : CallsReturnOwned program (externalUnion base (ArrayToListRuntimeLayer.Call base))
      function locals owned .skip pending S' w) :
    CallsReturnOwned program (externalUnion base (ArrayToListRuntimeLayer.Call base)) function
      locals owned
      (.call result (.variable identifier (.function argumentTypes resultType convention)) args)
      pending S w :=
  .release target (fun memory var temps hS => by
    obtain ⟨block, xs, rc, rc', evaluated, inside, array, count, dropped, writable, next⟩ :=
      hargs memory var temps hS
    exact ⟨block, rc, rc', evaluated, inside, count, dropped, writable, fun released release =>
      ⟨HeapImage.ofList id (xs.map index), _, _, Or.inr (.toList array release),
        next released release
          (ArrayToListRuntimeLayer.holds_toList projectionIds index injective array.small released)
          (fun nonempty => ArrayToListRuntimeLayer.fresh_toList projectionIds index injective
            nonempty array.small released)⟩⟩) hrest

end CertiLean.Runtime.Header.Inline

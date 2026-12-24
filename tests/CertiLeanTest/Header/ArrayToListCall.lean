/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.Header.ExternalCallTotal
import CertiLean.Simulation.Header.Inline.CallSiteRelease

/-!
# NON-VACUITY of the call of `lean_array_to_list` as an owned-call step

* `toListFunction_callsReturnOwned`: the body `t = lean_array_to_list(a); return t;` returns the
  list of the boxed entries `[3, 4]` built from the memory after the release
  (`ArrayToListRuntimeLayer.arrayToListValue`) at `externalUnion base
  (ArrayToListRuntimeLayer.Call base)` (`CallsReturnOwned`, at every base interface, frame and
  owned set that contains the array's block) from the state whose memory `shared` holds an array
  of `lean_box(3)`, `lean_box(4)` (`BoxedArray`) with count 2 at the pointer in `a`:
  `CallsReturnOwned.arrayToList` on `[a]`, whose release stores the count 1, and the state after
  the call holds a fresh list `[3, 4]` (`MemRep.Fresh`, by `Encoding.list (Encoding.tagged id _)`)
  at the pointer in `t`. This is one example; the step covers every boxed array and every
  injective `index`. `CertiLeanTest.Source.ArrayToList.replicate_boxedArray` is an instance of
  the premise `BoxedArray` (the arrays of `lean_mk_array`).
-/

namespace CertiLeanTest.Header.ArrayToListCall

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim

/-- The temporaries of `toList`: the array `a` and the list `t`. -/
abbrev sourceTemp : Clight.Ident := .one
@[inherit_doc sourceTemp] abbrev listTemp : Clight.Ident := .bit0 .one
/-- The global definitions: `lean_array_to_list` and `toList`. -/
abbrev arrayToListId : Clight.Ident := .bit1 .one
@[inherit_doc arrayToListId] abbrev toListId : Clight.Ident := .bit0 (.bit0 .one)

/-- `lean_object *toList() { t = lean_array_to_list(a); return t; }`, with the array `a` a
temporary. -/
def toListFunction : Clight.Function where
  returnType := ExternalCallTotal.objectType
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := [(sourceTemp, ExternalCallTotal.objectType),
    (listTemp, ExternalCallTotal.objectType)]
  body := .sequence
    (.call (some listTemp)
      (.variable arrayToListId (.function [ExternalCallTotal.objectType]
        ExternalCallTotal.objectType Clight.defaultCallingConvention))
      [.tempVariable sourceTemp ExternalCallTotal.objectType])
    (.return (some (.tempVariable listTemp ExternalCallTotal.objectType)))

/-- The program of `toList` and the header declaration of `lean_array_to_list`. -/
def toListInput : Clight.ProgramInput where
  compositeTypes := []
  definitions :=
    [(arrayToListId, .function (.external
        (ArrayToListRuntimeLayer.arrayToListExternal LP64ClightContext.context)
        [ExternalCallTotal.objectType] ExternalCallTotal.objectType
        Clight.defaultCallingConvention)),
      (toListId, .function (.internal toListFunction))]
  publicNames := []
  main := toListId

/-- The checked program of `toListInput`. -/
def toListProgram : CheckedProgram where
  input := toListInput
  composites := CompositeEnvironment.empty
  compositeCheck := rfl

/-- The runtime of `toList`: a base interface with the model calls of `lean_array_to_list`. -/
abbrev runtime (base : Runtime.Interface) : Runtime.Interface :=
  externalUnion base (ArrayToListRuntimeLayer.Call base)

/-- The boxes of natural numbers. -/
abbrev boxes : Encoding Nat := Encoding.tagged id fun _ _ h => h

/-- **The satisfiability instance of `CallsReturnOwned.arrayToList`.** When `shared` holds the
array of `lean_box(3)`, `lean_box(4)` with count 2 at `.pointer block 0`, `block` is owned, `a`
holds that pointer and the store of the count 1 gives `released`, the body of `toList` returns the
list of `[3, 4]` built from `released`, at every frame `locals`: the call of `lean_array_to_list`
on `[a]` is the step `CallsReturnOwned.arrayToList`, whose next state holds a fresh list `[3, 4]`
at the pointer in `t`, and `return t` returns it. -/
theorem toListFunction_callsReturnOwned (base : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (locals : LocalEnvironment (clightModel toListProgram (runtime base)))
    (owned : Block → Prop) {shared released : Memory.State} {block : Block}
    (inside : owned block)
    (array : BoxedArray shared block [3, 4])
    (count : DecRef.CountAt shared block Offset.zero 2)
    (stored : shared.store .int32 block 0 (.int (1 : Int32).toUInt32) = some released)
    (var : Clight.Ident → Clight.CType →
      Option (clightModel toListProgram (runtime base)).Value)
    (temps : TempEnvironment (clightModel toListProgram (runtime base))) :
    CallsReturnOwned toListProgram (runtime base) toListFunction locals
      owned toListFunction.body []
      (fun memory var' temps' => memory = shared ∧ var' = var ∧
        temps' = temps.set sourceTemp (.pointer block Offset.zero))
      (ArrayToListRuntimeLayer.arrayToListValue [3, 4] released) := by
  exact .sequence (CallsReturnOwned.arrayToList projectionIds id (fun _ _ h => h)
    (S' := fun memory var' temps' => var' = var ∧
      temps' = (temps.set sourceTemp (.pointer block Offset.zero)).set listTemp
        (ArrayToListRuntimeLayer.arrayToListValue [3, 4] released) ∧
      (MemRep.image projectionIds (Encoding.list boxes)).Fresh released memory
        [3, 4] (ArrayToListRuntimeLayer.arrayToListValue [3, 4] released))
    ⟨by decide, .head _, by decide⟩
    (fun _ _ _ hS => by
      obtain ⟨rfl, rfl, rfl⟩ := hS
      refine ⟨block, [3, 4], 2, 1, rfl, inside, array, count, by decide,
        Memory.State.validAccess_of_store stored, fun released' release _ fresh => ?_⟩
      have same : released' = released := by
        cases release with
        | decrement count' _ store =>
          cases DecRef.CountAt.unique count count'
          exact Option.some.inj (store.symm.trans stored)
        | cold count' notAbove _ _ =>
          cases DecRef.CountAt.unique count count'
          exact absurd (by decide) notAbove
        | persistent count' =>
          exact absurd (DecRef.CountAt.unique count count') (by decide)
      subst same
      exact ⟨rfl, rfl, fresh (by decide)⟩)
    (.next (.tail fun _ _ _ hS => by obtain ⟨rfl, rfl, -⟩ := hS; rfl)))

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms toListFunction_callsReturnOwned CallsReturnOwned.arrayToList
  CallsReturnOwned.release

end CertiLeanTest.Header.ArrayToListCall

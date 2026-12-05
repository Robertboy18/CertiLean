/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Passes.ElimDead.Primitive
import LeanCodegen.Simulation.Concrete.SelfTail.Let

/-!
# The parameters bound by a self tail call

A self tail call `f args` of the function being emitted assigns only the pairs
`selfTailAssignedPairs directContext args`: the non-`void` parameters whose argument is not the
parameter itself. The source call of `f` instead binds every parameter to its argument value in
the callee frame. When the parameter names are distinct, the two agree on every non-`void`
parameter:

* `exists_mem_zip_of_length_eq`: every parameter is paired with an argument;
* `bindParams_read_of_forall_ne`, `bindParams_read_of_read_eq_some`: binding leaves every variable
  outside the parameters unchanged;
* `bindParams_read_of_mem_zip`: binding parameters with distinct names reads each parameter as
  its value;
* `bindParams_filter_read`: binding a filter of the parameter and argument pairs from one state,
  against binding all parameters from another, at each pair;
* `selfTailAssignedPairs_bindParams_read`: the frame after the assignments of a self tail call
  agrees on every non-`void` parameter with the callee frame of the call.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen
open LeanCodegen.EmitC

variable {primitives : LeanCodegen.Runtime.Primitives}

/-- Every member of a list is paired with a member of a list of the same length. -/
theorem exists_mem_zip_of_length_eq {α β : Type} :
    ∀ {left : List α} {right : List β} {value : α},
      left.length = right.length → value ∈ left → ∃ other, (value, other) ∈ left.zip right
  | [], _, _, _, member => by cases member
  | _ :: _, [], _, length, _ => by simp at length
  | head :: left, other :: right, value, length, member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨other, List.mem_cons_self⟩
      · obtain ⟨found, zipped⟩ :=
          exists_mem_zip_of_length_eq (by simpa using length) member
        exact ⟨found, List.mem_cons_of_mem _ zipped⟩

/-- Binding parameters leaves every variable whose name is not a parameter name unchanged. -/
theorem bindParams_read_of_forall_ne :
    ∀ {parameters : List (Param .impure)} {values : List LeanCodegen.Runtime.Value}
      {state bound : LeanCodegen.Runtime.State} {fvarId : FVarId},
      bindParams (LeanCodegen.Runtime.model primitives) parameters values state = some bound →
      (∀ parameter ∈ parameters, parameter.fvarId.name ≠ fvarId.name) →
        bound.read fvarId = state.read fvarId
  | [], [], _, _, _, binding, _ => by
      cases binding
      rfl
  | [], _ :: _, _, _, _, binding, _ => by simp [bindParams] at binding
  | _ :: _, [], _, _, _, binding, _ => by simp [bindParams] at binding
  | parameter :: parameters, value :: values, state, bound, fvarId, binding, distinct => by
      simp only [bindParams] at binding
      rw [bindParams_read_of_forall_ne binding
        (fun other member => distinct other (List.mem_cons.mpr (Or.inr member)))]
      exact LeanCodegen.Runtime.State.read_write_of_name_ne _ _ _ _
        (Ne.symm (distinct parameter List.mem_cons_self))

/-- A variable bound after binding parameters is named by a parameter or was bound before. -/
theorem bindParams_read_of_read_eq_some {parameters : List (Param .impure)}
    {values : List LeanCodegen.Runtime.Value} {state bound : LeanCodegen.Runtime.State}
    {fvarId : FVarId} {value : LeanCodegen.Runtime.Value}
    (binding :
      bindParams (LeanCodegen.Runtime.model primitives) parameters values state = some bound)
    (found : bound.read fvarId = some value) :
    (∃ parameter ∈ parameters, parameter.fvarId.name = fvarId.name) ∨
      state.read fvarId = some value := by
  by_cases named : ∃ parameter ∈ parameters, parameter.fvarId.name = fvarId.name
  · exact Or.inl named
  · right
    rw [← bindParams_read_of_forall_ne binding
      (fun parameter member same => named ⟨parameter, member, same⟩)]
    exact found

/-- Binding parameters with distinct names reads each parameter as its value. -/
theorem bindParams_read_of_mem_zip :
    ∀ {parameters : List (Param .impure)} {values : List LeanCodegen.Runtime.Value}
      {state bound : LeanCodegen.Runtime.State} {parameter : Param .impure}
      {value : LeanCodegen.Runtime.Value},
      (parameters.map fun parameter => parameter.fvarId.name).Nodup →
      bindParams (LeanCodegen.Runtime.model primitives) parameters values state = some bound →
      (parameter, value) ∈ parameters.zip values →
        bound.read parameter.fvarId = some value
  | [], _, _, _, _, _, _, _, member => by simp at member
  | _ :: _, [], _, _, _, _, _, _, member => by simp at member
  | head :: parameters, headValue :: values, state, bound, parameter, value, nodup, binding,
      member => by
      simp only [bindParams] at binding
      rw [List.map_cons, List.nodup_cons] at nodup
      rw [List.zip_cons_cons, List.mem_cons] at member
      rcases member with same | member
      · simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        rw [bindParams_read_of_forall_ne binding
          (fun other otherMember sameName => nodup.1 (List.mem_map.mpr ⟨other, otherMember,
            sameName⟩))]
        exact ite_eq_left rfl
      · exact bindParams_read_of_mem_zip nodup.2 binding member

/-- The parameters of a filter of the pairs of parameters and arguments are parameters. -/
theorem mem_of_mem_filter_zip_fst {keep : Param .impure × Arg .impure → Bool}
    {parameters : List (Param .impure)} {arguments : List (Arg .impure)}
    {parameter : Param .impure}
    (member : parameter ∈ ((parameters.zip arguments).filter keep).map Prod.fst) :
    parameter ∈ parameters := by
  obtain ⟨pair, pairMember, rfl⟩ := List.mem_map.mp member
  exact (List.of_mem_zip (List.mem_filter.mp pairMember).1).1

/--
Binding a filter `keep` of the pairs of parameters and arguments from `state`, and binding all
parameters from `entryFrame`, with the argument values in `sourceState` and distinct parameter
names: at each pair, the argument has a value, the parameter of the second frame reads it, and
the parameter of the first frame reads it when `keep` keeps the pair and is unchanged otherwise.
-/
theorem bindParams_filter_read {sourceState : LeanCodegen.Runtime.State}
    (keep : Param .impure × Arg .impure → Bool) :
    ∀ {parameters : List (Param .impure)} {arguments : List (Arg .impure)}
      {values keptValues : List LeanCodegen.Runtime.Value}
      {state entryFrame bound entry : LeanCodegen.Runtime.State},
      (parameters.map fun parameter => parameter.fvarId.name).Nodup →
      EvalArgs (LeanCodegen.Runtime.model primitives) sourceState arguments values →
      EvalArgs (LeanCodegen.Runtime.model primitives) sourceState
        (((parameters.zip arguments).filter keep).map Prod.snd) keptValues →
      bindParams (LeanCodegen.Runtime.model primitives)
          (((parameters.zip arguments).filter keep).map Prod.fst) keptValues state =
        some bound →
      bindParams (LeanCodegen.Runtime.model primitives) parameters values entryFrame =
        some entry →
      ∀ {parameter : Param .impure} {argument : Arg .impure},
        (parameter, argument) ∈ parameters.zip arguments →
          ∃ value,
            EvalArg (LeanCodegen.Runtime.model primitives) sourceState argument value ∧
              entry.read parameter.fvarId = some value ∧
                bound.read parameter.fvarId =
                  if keep (parameter, argument) then some value else state.read parameter.fvarId
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, member => by simp at member
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, member => by simp at member
  | head :: parameters, headArgument :: arguments, _, keptValues, state, entryFrame, bound,
      entry, nodup, evaluated, keptEvaluated, binding, entryBinding, parameter, argument,
      member => by
      obtain ⟨headValue, values, rfl, headEvaluated, evaluated⟩ :=
        LeanCodegen.Runtime.EvalArgs.cons_values evaluated
      simp only [bindParams] at entryBinding
      rw [List.map_cons, List.nodup_cons] at nodup
      have distinctHead :
          ∀ other ∈ parameters, other.fvarId.name ≠ head.fvarId.name :=
        fun other otherMember sameName =>
          nodup.1 (List.mem_map.mpr ⟨other, otherMember, sameName⟩)
      have entryHead : entry.read head.fvarId = some headValue := by
        rw [bindParams_read_of_forall_ne entryBinding distinctHead]
        exact ite_eq_left rfl
      rw [List.zip_cons_cons, List.mem_cons] at member
      rw [List.zip_cons_cons, List.filter_cons] at keptEvaluated binding
      cases keepHead : keep (head, headArgument) with
      | true =>
          simp only [keepHead, ite_true, List.map_cons] at keptEvaluated binding
          obtain ⟨keptValue, keptValues, rfl, keptHead, keptEvaluated⟩ :=
            LeanCodegen.Runtime.EvalArgs.cons_values keptEvaluated
          simp only [bindParams] at binding
          rcases member with same | member
          · simp only [Prod.mk.injEq] at same
            obtain ⟨rfl, rfl⟩ := same
            refine ⟨headValue, headEvaluated, entryHead, ?_⟩
            simp only [keepHead, ↓reduceIte]
            rw [bindParams_read_of_forall_ne binding
              (fun other otherMember => distinctHead other
                (mem_of_mem_filter_zip_fst otherMember)),
              EvalArg.value_eq keptHead headEvaluated]
            exact ite_eq_left rfl
          · obtain ⟨value, argumentEvaluated, entryRead, boundRead⟩ :=
              bindParams_filter_read keep nodup.2 evaluated keptEvaluated binding entryBinding
                member
            refine ⟨value, argumentEvaluated, entryRead, ?_⟩
            have unchanged :
                ((LeanCodegen.Runtime.model primitives).write state head.fvarId
                    keptValue).read parameter.fvarId =
                  state.read parameter.fvarId :=
              LeanCodegen.Runtime.State.read_write_of_name_ne _ _ _ _
                (distinctHead parameter (List.of_mem_zip member).1)
            rw [boundRead, unchanged]
      | false =>
          simp only [keepHead, Bool.false_eq_true, ite_false] at keptEvaluated binding
          rcases member with same | member
          · simp only [Prod.mk.injEq] at same
            obtain ⟨rfl, rfl⟩ := same
            refine ⟨headValue, headEvaluated, entryHead, ?_⟩
            simp only [keepHead, Bool.false_eq_true, ↓reduceIte]
            exact bindParams_read_of_forall_ne binding
              (fun other otherMember => distinctHead other
                (mem_of_mem_filter_zip_fst otherMember))
          · exact bindParams_filter_read keep nodup.2 evaluated keptEvaluated binding
              entryBinding member

/--
**The frame after the assignments of a self tail call.** A self tail call `f args` of the
function being emitted, with distinct parameter names, assigns the pairs
`selfTailAssignedPairs directContext args` in place in the caller frame `sourceState`, giving
`bound`; the source call binds every parameter to its argument value from `entryFrame`, giving
`entry`. At every non-`void` parameter the two frames agree: an assigned parameter reads its
argument value in both, and an unassigned one is its own argument.
-/
theorem selfTailAssignedPairs_bindParams_read
    {directContext : Direct.Context} {argumentArray : Array (Arg .impure)}
    {sourceState entryFrame bound entry : LeanCodegen.Runtime.State}
    {values assignedValues : List LeanCodegen.Runtime.Value}
    (nodup :
      (directContext.currentParameters.toList.map fun parameter => parameter.fvarId.name).Nodup)
    (evaluated :
      EvalArgs (LeanCodegen.Runtime.model primitives) sourceState argumentArray.toList values)
    (assignedEvaluated :
      EvalArgs (LeanCodegen.Runtime.model primitives) sourceState
        ((selfTailAssignedPairs directContext argumentArray).map Prod.snd) assignedValues)
    (assigned :
      bindParams (LeanCodegen.Runtime.model primitives)
          ((selfTailAssignedPairs directContext argumentArray).map Prod.fst) assignedValues
          sourceState =
        some bound)
    (entryBound :
      bindParams (LeanCodegen.Runtime.model primitives) directContext.currentParameters.toList
          values entryFrame =
        some entry)
    {parameter : Param .impure} {argument : Arg .impure}
    (member :
      (parameter, argument) ∈ directContext.currentParameters.toList.zip argumentArray.toList)
    (nonvoid : parameter.type.isVoid = false) :
    entry.read parameter.fvarId = bound.read parameter.fvarId := by
  unfold selfTailAssignedPairs selfTailNonvoidPairs at assignedEvaluated assigned
  rw [List.filter_filter] at assignedEvaluated assigned
  obtain ⟨value, argumentEvaluated, entryRead, boundRead⟩ :=
    bindParams_filter_read _ nodup evaluated assignedEvaluated assigned entryBound member
  rw [entryRead, boundRead]
  cases equal : Direct.parameterEqualsArgument parameter argument with
  | false =>
      simp only [equal, nonvoid, Bool.not_false, Bool.and_self, ↓reduceIte]
      exact rfl
  | true =>
      simp only [equal, nonvoid, Bool.not_true, Bool.not_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      cases argument with
      | erased => simp [Direct.parameterEqualsArgument] at equal
      | type _ impure => cases impure
      | fvar fvarId =>
          obtain rfl : parameter.fvarId = fvarId :=
            @LawfulBEq.eq_of_beq _ Utf8.FVarId.bytesBEq Utf8.FVarId.bytesLawfulBEq _ _ equal
          exact (EvalArg.fvar_read argumentEvaluated).symm

end LeanCodegen.CompCert.V318.Concrete.Runtime

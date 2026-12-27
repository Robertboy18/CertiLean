/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Evaluation.ObjectIndex

/-! # Object-index callers with leading ignored parameters

This generalizes `Prepared.refines` of the object-index caller to declarations with any number of
parameters before the object parameter. `bindParams_read_last` shows that binding
`earlier ++ [input]` succeeds only on argument lists `front ++ [value]` with
`earlier.length = front.length`, and that `input` then reads `value`. `Prepared.PrefixClosure`
records the caller layout, the lookups and a body that returns `getObjTagNat` of the last
parameter; `Prepared.PrefixClosure.refines` proves `ShapedModuleCallRefines` at the source-model
primitives `Source.Model.prims` and the empty module, for every shape context.
-/

@[expose] public section

namespace CertiLean.EndToEnd.ObjectIndex

open Lean Compiler.LCNF EmitC CompCert.V318 Concrete Concrete.Runtime Source.Model
open CertiLean.Simulation.Concrete.Heap (ShapeContext)
open CertiLean.Runtime (closurePartialApply)

/-- Binding the parameters `earlier ++ [input]` to `arguments` succeeds only when `arguments` is
`front ++ [value]` with `earlier.length = front.length`, and the resulting state reads `value` at
`input`. -/
theorem bindParams_read_last {primitives : CertiLean.Runtime.Primitives}
    (earlier : List (Param .impure)) (input : Param .impure)
    {arguments : List CertiLean.Runtime.Value} {state entry : CertiLean.Runtime.State}
    (bound : bindParams (CertiLean.Runtime.model primitives) (earlier ++ [input]) arguments state = some entry) :
    ∃ front value, arguments = front ++ [value] ∧ earlier.length = front.length ∧
      entry.read input.fvarId = some value := by
  induction earlier generalizing arguments state with
  | nil =>
    cases arguments with
    | nil => cases bound
    | cons arg rest =>
      cases rest with
      | nil =>
        obtain rfl := Option.some.inj bound
        exact ⟨[], arg, rfl, rfl, read_write_same ..⟩
      | cons => cases bound
  | cons param params induction =>
    cases arguments with
    | nil => cases bound
    | cons arg args =>
      obtain ⟨front, value, rfl, size, read⟩ := induction (state := state.write param.fvarId arg) bound
      exact ⟨arg :: front, value, rfl, congrArg Nat.succ size, read⟩

/-- The impure caller reads only its last parameter. The checked lowered caller has one
object-pointer argument for each source parameter and calls the linked tag wrapper. -/
structure Prepared.PrefixClosure {recording root} (prepared : Prepared recording root) where
  layout : ObjectIndexTarget.Layout
  matched : layout.Matches prepared.entryFunction
  checks : ObjectIndexTarget.Lookups prepared.evaluation.lowered prepared.symbol prepared.entryFunction
  earlier : List (Param .impure)
  input : Param .impure
  result : LetDecl .impure
  arity : layout.ignored.length = earlier.length
  params_eq : prepared.entryDeclaration.params.toList = earlier ++ [input]
  call_eq : result.value = .fap ``getObjTagNat #[.erased, .fvar input.fvarId]
  value_eq : prepared.entryDeclaration.value = .code (.let result (.return result.fvarId))
  returnType : Direct.ofImpureType prepared.entryDeclaration.type = .ok Surface.CType.leanObjectPointer

variable {recording : Recording} {root : Name} {prepared : Prepared recording root}
  (closure : prepared.PrefixClosure)

/-- The prefix affects the calling convention but not the tag read by the wrapper. -/
theorem Prepared.PrefixClosure.callRun (front : List CertiLean.Runtime.Value)
    (size : closure.earlier.length = front.length) {state value tag} (read : objectTag? state value = some tag) :
    ClightCallRun prepared.entryProgram prepared.runtime ObjectIndexTarget.headerIds.projection
      prepared.entryFunction (GeneratedValueType · prepared.entryDeclaration.type)
      (front ++ [value]) state state (.tagged tag) :=
  (ObjectIndexTarget.linkedRun prepared.linked (evaluate_valid prepared.evaluated) closure.checks closure.matched
    (DataRuntimeIncludes.dataRuntime _ _ _).isScalar front (closure.arity.trans size) read
    (GeneratedValueType.tagged _ _ closure.returnType)).2

include closure in
/-- Every returning source execution is a read of the last argument's tag. There is no
assumption on the layouts of earlier arguments, and leaving the frame restores its state. -/
theorem Prepared.PrefixClosure.refines (shapes : ShapeContext) {code}
    (actual : prepared.entryDeclaration.value = .code code) :
    ShapedModuleCallRefines prepared.entryProgram prepared.runtime ObjectIndexTarget.headerIds.projection
      prims shapes [] prepared.entryFunction prepared.entryDeclaration code := by
  intro arguments state entry last result _ _ bound run
  have ⟨heap, frontier⟩ := CertiLean.Runtime.State.heap_next_of_bindParams bound
  change entry.heap = state.heap at heap
  change entry.next = state.next at frontier
  rw [closure.params_eq] at bound
  obtain ⟨front, value, rfl, size, found⟩ := bindParams_read_last _ _ bound
  obtain rfl := DeclValue.code.inj (actual.symm.trans closure.value_eq)
  rw [CertiLean.Runtime.Primitives.closeCalls_nil] at run
  obtain ⟨tag, read, returned⟩ := (exec_objectIndex_iff (closurePartialApply (GlobalInfo.ofDecls []))
    found closure.call_eq .empty (.returned result last)).mp run
  cases returned
  have read' : objectTag? state value = some tag := by
    cases value <;> simpa only [objectTag?, heap] using read
  have restored : leave state (entry.write closure.result.fvarId (.tagged tag)) = state := by
    change CertiLean.Runtime.State.mk state.locals entry.heap entry.next = state
    rw [heap, frontier]
  rw [restored]
  exact closure.callRun front size read'


end CertiLean.EndToEnd.ObjectIndex

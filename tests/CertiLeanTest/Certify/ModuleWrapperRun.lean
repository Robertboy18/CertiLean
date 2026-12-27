/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Certify.Certify

/-!
# A constructor index on the two representations of `Box`

The recording is local because the imported inductive's impure declarations are not retained.
On Lean 4.37 the implementation takes an erased argument and a borrowed object, calls
`getObjTagNat` on the object and returns immediately. There is no `_redArg` callee. Both
the source denotations and the Clight runs below refer to this same recorded function.

`emptyEntry` and `fullEntry` check the two constructor layouts before execution. The generic
refinement needs no shape assumption, but `shapedRun` also instantiates it with those layouts.
The physical runs fix the entire final state, even for a full box with arbitrary payloads.
The last examples check the source tag reader's boundaries; a missing source run is not a
claim that the target traps. For `Syntax.isMissing` the final check also identifies the Boolean
returned by the compiled function with the original Lean definition.
-/

namespace CertiLeanTest.Certify.ModuleWrapperRun

open Lean Compiler.LCNF CertiLean CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.EndToEnd CertiLean.Source.Model CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

inductive Box (α : Type) where
  | empty
  | full (a : α) (n : Nat)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Box.ctorIdx

noncomputable abbrev body := Box.ctorIdx.certified.objectIndexClosure.body

theorem abi : body.ignored.type = erasedExpr ∧ body.ignored.borrow = false ∧
    body.input.type = tobj ∧ body.input.borrow = true ∧ Box.ctorIdx.certified.declaration.type = tobj := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

example : ShapedModuleCallRefines Box.ctorIdx.certified.program Box.ctorIdx.certified.runtime
    ObjectIndexTarget.headerIds.projection prims (fun _ => none) [] Box.ctorIdx.certified.function
    Box.ctorIdx.certified.declaration Box.ctorIdx.certified.code := Box.ctorIdx.certified.refines

def fullState (first second : CertiLean.Runtime.Value) : CertiLean.Runtime.State :=
  (CertiLean.Runtime.State.empty.allocateConstructor
    { name := ``Box.full, cidx := 1, size := 2, usize := 0, ssize := 0 } [first, second]).1

theorem emptyCallRun (ignored : CertiLean.Runtime.Value) :
    ClightCallRun Box.ctorIdx.certified.program Box.ctorIdx.certified.runtime ObjectIndexTarget.headerIds.projection
      Box.ctorIdx.certified.function (GeneratedValueType · Box.ctorIdx.certified.declaration.type)
      [ignored, .tagged 0] .empty .empty (.tagged 0) := Box.ctorIdx.certified.objectIndexCallRun ignored rfl

theorem fullCallRun (first second ignored : CertiLean.Runtime.Value) :
    ClightCallRun Box.ctorIdx.certified.program Box.ctorIdx.certified.runtime ObjectIndexTarget.headerIds.projection
      Box.ctorIdx.certified.function (GeneratedValueType · Box.ctorIdx.certified.declaration.type)
      [ignored, .heap 0] (fullState first second) (fullState first second) (.tagged 1) :=
  Box.ctorIdx.certified.objectIndexCallRun ignored rfl

example : (Box.empty : Box Nat).ctorIdx = 0 := rfl
example (value count : Nat) : (Box.full value count).ctorIdx = 1 := rfl

noncomputable abbrev summaries :=
  Source.Readback.closedSummaries ([] : List (Decl .impure)) (Source.Claim.closeCallsSummaries ([] : List (Decl .impure)))
    Source.Model.enter Source.Model.leave 0

/-- On `lean_box(0)` for the erased parameter and `Box.empty` (the tagged value `0`), the
parameters of the generated declaration bind in the frame `Source.Model.enter` of the empty state,
and the readback denotation of the generated body from there returns the tagged value `0`. -/
theorem emptyDenote :
    ((bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls ([] : List (Decl .impure))))
          Box.ctorIdx.certified.declaration.params.toList [.tagged 0, .tagged 0]
          (Source.Model.enter CertiLean.Runtime.State.empty)).bind fun entryState =>
        (Source.Readback.denote summaries Box.ctorIdx.certified.code
          Source.Readback.JoinDen.empty entryState).map (·.1)) =
      some (.tagged 0) := by
  rfl

/-- On `lean_box(0)` for the erased parameter and the address `0` of the `Box.full` object of
`fullState a n`, the parameters of the generated declaration bind in the frame
`Source.Model.enter` of that state, and the readback denotation of the generated body from there
returns the tagged value `1`. -/
theorem fullDenote (a n : CertiLean.Runtime.Value) :
    ((bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls ([] : List (Decl .impure))))
          Box.ctorIdx.certified.declaration.params.toList [.tagged 0, .heap 0]
          (Source.Model.enter (fullState a n))).bind fun entryState =>
        (Source.Readback.denote summaries Box.ctorIdx.certified.code
          Source.Readback.JoinDen.empty entryState).map (·.1)) =
      some (.tagged 1) := by
  rfl

/-- There are no local callees to inspect for join points. -/
theorem emptyJoinsScoped :
    ∀ d ∈ ([] : List (Decl .impure)), ∀ body, d.value = .code body → Source.Guard.scopedOk [] body = true :=
  fun _ absent => nomatch absent

/-- A readback denotation of `Box.ctorIdx.certified.code` under `summaries` is a run of the body in
the model of the closed primitive calls (`Readback.denote_sound`). -/
theorem exec_of_denote {entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (denoted :
      Source.Readback.denote summaries Box.ctorIdx.certified.code Source.Readback.JoinDen.empty
        entryState = some (result, bodyState)) :
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls ([] : List (Decl .impure)))) JoinEnv.empty
      entryState Box.ctorIdx.certified.code (.returned result bodyState) :=
  Source.Readback.denote_sound (σ := summaries)
    (c := (Source.Model.prims.closeCalls ([] : List (Decl .impure))).call)
    (fun _ _ _ _ h =>
      Source.Model.literal?_iff.1 (by erw [Source.Readback.closedSummaries_literal] at h; exact h))
    (fun _ _ _ _ _ h => Source.Claim.closeCallsSummaries_sound emptyJoinsScoped 0 h)
    (Source.Guard.scopedOk_sound [] _ (by decide +kernel))
    (Source.Readback.JoinsRealize.nil _ _ _) denoted

theorem params_eq : Box.ctorIdx.certified.declaration.params.toList = [body.ignored, body.input] :=
  body.params_eq

noncomputable def boxShapes (localId : FVarId) : Option ObjectShape :=
  if localId == body.input.fvarId then some (.constructor [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩]) else none

/-- Typed and shaped arguments, the heap frontier, and successful binding in every module. -/
def Entry (state : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value) : Prop :=
  ParametersTyped Box.ctorIdx.certified.declaration.params.toList [.tagged 0, value] ∧
  ParametersShaped boxShapes state.heap Box.ctorIdx.certified.declaration.params.toList [.tagged 0, value] ∧
  state.HeapBelowNext ∧ ∀ module : List (Decl .impure), ∃ entry,
    bindParams (CertiLean.Runtime.model (prims.closeCalls module)) Box.ctorIdx.certified.declaration.params.toList
      [.tagged 0, value] (enter state) = some entry

theorem emptyEntry : Entry .empty (.tagged 0) := by
  unfold Entry
  have typed : ParametersTyped Box.ctorIdx.certified.declaration.params.toList [.tagged 0, .tagged 0] := by
    rw [params_eq]; exact .cons (.tagged _ _ rfl) (.cons (.tagged _ _ rfl) .nil)
  refine ⟨typed, ?_, (fun _ _ absent => nomatch absent), (fun _ => typed.bindParams_exists _)⟩
  rw [params_eq]
  exact ⟨Shaped.tagged_zero _ _, Shaped.tagged_zero _ _, trivial⟩

theorem fullEntry (first second : CertiLean.Runtime.Value) : Entry (fullState first second) (.heap 0) := by
  unfold Entry
  have typed : ParametersTyped Box.ctorIdx.certified.declaration.params.toList [.tagged 0, .heap 0] := by
    rw [params_eq]; exact .cons (.tagged _ _ rfl) (.cons (.heap _ _ rfl) .nil)
  refine ⟨typed, ?_, CertiLean.Runtime.State.empty.allocate_heapBelowNext _ (fun _ _ absent => nomatch absent),
    fun _ => typed.bindParams_exists _⟩
  rw [params_eq]
  refine ⟨Shaped.tagged_zero _ _, ?_, trivial⟩
  have shape : boxShapes body.input.fvarId = some (.constructor [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩]) := by
    simp [boxShapes]
  rw [shape]
  exact Shaped.of_holds (.constructorHeap _ 0 _ rfl ⟨1, 2, 0, 0⟩ (.tail _ (.head _))
    ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩)

/-- A source execution of the recorded declaration from entry to the restored caller frame. -/
def Runs (state : CertiLean.Runtime.State) (ignored value result : CertiLean.Runtime.Value)
    (final : CertiLean.Runtime.State) : Prop :=
  ∃ entry last, bindParams (CertiLean.Runtime.model (prims.closeCalls [])) Box.ctorIdx.certified.declaration.params.toList
      [ignored, value] (enter state) = some entry ∧
    Exec (CertiLean.Runtime.model (prims.closeCalls [])) JoinEnv.empty entry Box.ctorIdx.certified.code
      (.returned result last) ∧ leave state last = final

theorem runs_iff (state : CertiLean.Runtime.State) (ignored value result : CertiLean.Runtime.Value)
    (final : CertiLean.Runtime.State) : Runs state ignored value result final ↔
      ∃ tag, objectTag? state value = some tag ∧ result = .tagged tag ∧ final = state := by
  unfold Runs
  have bound := body.bind_eq state ignored value (prims.closeCalls [])
  change bindParams _ Box.ctorIdx.certified.declaration.params.toList _ _ = _ at bound
  rw [bound]
  constructor
  · rintro ⟨_, last, same, run, rfl⟩
    cases same
    obtain ⟨tag, found, rfl, rfl⟩ := (body.closed_exec_iff body.value_eq ..).mp run
    exact ⟨tag, found, rfl, body.leave_eq ..⟩
  · rintro ⟨tag, found, rfl, rfl⟩
    exact ⟨_, _, rfl, (body.closed_exec_iff body.value_eq ..).mpr ⟨tag, found, rfl, rfl⟩, body.leave_eq ..⟩

theorem shapedRun {state final value result} (facts : Entry state value)
    (run : Runs state (.tagged 0) value result final) :
    ClightCallRun Box.ctorIdx.certified.program Box.ctorIdx.certified.runtime ObjectIndexTarget.headerIds.projection
      Box.ctorIdx.certified.function (GeneratedValueType · Box.ctorIdx.certified.declaration.type)
      [.tagged 0, value] state final result := by
  obtain ⟨entry, last, bound, execution, rfl⟩ := run
  exact Box.ctorIdx.certified.objectIndex.refines Box.ctorIdx.certified.objectIndexClosure boxShapes
    _ _ _ _ _ facts.1 facts.2.1 bound execution

theorem emptyShapedRun :
    ClightCallRun Box.ctorIdx.certified.program Box.ctorIdx.certified.runtime ObjectIndexTarget.headerIds.projection
      Box.ctorIdx.certified.function (GeneratedValueType · Box.ctorIdx.certified.declaration.type)
      [.tagged 0, .tagged 0] .empty .empty (.tagged 0) :=
  shapedRun emptyEntry ((runs_iff ..).mpr ⟨0, rfl, rfl, rfl⟩)

theorem fullShapedRun (first second : CertiLean.Runtime.Value) :
    ClightCallRun Box.ctorIdx.certified.program Box.ctorIdx.certified.runtime ObjectIndexTarget.headerIds.projection
      Box.ctorIdx.certified.function (GeneratedValueType · Box.ctorIdx.certified.declaration.type)
      [.tagged 0, .heap 0] (fullState first second) (fullState first second) (.tagged 1) :=
  shapedRun (fullEntry first second) ((runs_iff ..).mpr ⟨1, rfl, rfl, rfl⟩)

theorem dangling (ignored result : CertiLean.Runtime.Value) (final : CertiLean.Runtime.State) :
    ¬ Runs .empty ignored (.heap 0) result final := by
  rintro run
  obtain ⟨_, absent, _⟩ := (runs_iff ..).mp run
  nomatch absent

theorem lastImmediate (ignored : CertiLean.Runtime.Value) :
    Runs .empty ignored (.tagged (UInt32.size - 1)) (.tagged (UInt32.size - 1)) .empty :=
  (runs_iff ..).mpr ⟨_, rfl, rfl, rfl⟩

theorem tooLarge (ignored result : CertiLean.Runtime.Value) (final : CertiLean.Runtime.State) :
    ¬ Runs .empty ignored (.tagged UInt32.size) result final := by
  rintro run
  obtain ⟨_, absent, _⟩ := (runs_iff ..).mp run
  nomatch absent

/-- info: #assert_axioms: checked 19, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Box.ctorIdx.certified.refines Box.ctorIdx.certified.objectIndexCallRun abi params_eq
  emptyDenote fullDenote emptyJoinsScoped exec_of_denote emptyEntry fullEntry runs_iff shapedRun
  emptyCallRun fullCallRun emptyShapedRun fullShapedRun dangling lastImmediate tooLarge

inductive Payload where
  | empty
  | full (value : Nat)

inductive Choice (α β : Type) where
  | left (value : α)
  | right (value : β)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Payload.ctorIdx

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Choice.ctorIdx

theorem payloadEmptyRun :
    ClightCallRun Payload.ctorIdx.certified.program Payload.ctorIdx.certified.runtime
      ObjectIndexTarget.headerIds.projection Payload.ctorIdx.certified.function
      (GeneratedValueType · Payload.ctorIdx.certified.declaration.type)
      [.tagged 0] .empty .empty (.tagged 0) :=
  Payload.ctorIdx.certified.objectIndexCallRun [] rfl rfl

theorem choiceRightRun (leftType rightType payload : CertiLean.Runtime.Value) :
    let state := (CertiLean.Runtime.State.empty.allocateConstructor
      { name := ``Choice.right, cidx := 1, size := 1, usize := 0, ssize := 0 } [payload]).1
    ClightCallRun Choice.ctorIdx.certified.program Choice.ctorIdx.certified.runtime
      ObjectIndexTarget.headerIds.projection Choice.ctorIdx.certified.function
      (GeneratedValueType · Choice.ctorIdx.certified.declaration.type)
      [leftType, rightType, .heap 0] state state (.tagged 1) :=
  Choice.ctorIdx.certified.objectIndexCallRun [leftType, rightType] rfl rfl

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms payloadEmptyRun choiceRightRun Payload.ctorIdx.certified.refines Choice.ctorIdx.certified.refines

inductive Direction where | incoming | outgoing

inductive Message (dir : Direction) where
  | empty
  | data (size : Nat)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Message.ctorIdx

example : (Message.ctorIdx.certified.objectIndexLayout.ignored.map Prod.snd) =
    [.int .i8 .unsigned Clight.noAttr] := rfl

example (direction : CertiLean.Runtime.Value) :
    ClightCallRun Message.ctorIdx.certified.program Message.ctorIdx.certified.runtime
      ObjectIndexTarget.headerIds.projection Message.ctorIdx.certified.function
      (GeneratedValueType · Message.ctorIdx.certified.declaration.type)
      [direction, .tagged 0] .empty .empty (.tagged 0) :=
  Message.ctorIdx.certified.objectIndexCallRun direction rfl

example : let layout := Message.ctorIdx.certified.objectIndexLayout
    let aggregate := { layout with ignored := layout.ignored.map fun (param : Clight.Ident × Clight.CType) =>
      (param.1, .struct (ObjectIndexTarget.ident "payload") Clight.noAttr) }
    (ObjectIndexTarget.layout? aggregate.function).isNone := by decide +kernel

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean Lean.Syntax.isMissing

/-- The input uses the source ordinals in declaration order, even for
constructors with different field counts. Every represented value is covered. -/
example : ∃ layout, TagTest.Computes Lean.Syntax.isMissing.certified.input.program
    Lean.Syntax.isMissing.certified.function layout (fun x : Lean.Syntax =>
      x.casesOn ⟨0, by decide⟩ (fun _ _ _ => ⟨1, by decide⟩)
        (fun _ _ => ⟨2, by decide⟩) (fun _ _ _ _ => ⟨3, by decide⟩)) Lean.Syntax.isMissing :=
  ⟨_, Lean.Syntax.isMissing.certified.total⟩

/-- A constant body cannot supply the branch required by the call theorem. -/
example : (TagTest.caller? { Lean.Syntax.isMissing.certified.function with
    body := .return none }).isNone := by decide +kernel

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
certilean List.isEmpty

/-- The result holds at the public entry, through the call that drops
the type argument, for lists of any length and in any universe. -/
example {α : Type u} (xs : List α) : ∃ layout,
    TagTest.Computes List.isEmpty.certified.input.program List.isEmpty.certified.function layout
      (fun _ : Unit => xs.casesOn ⟨0, by decide⟩ (fun _ _ => ⟨1, by decide⟩))
      (fun _ => xs.isEmpty) :=
  ⟨_, List.isEmpty.certified.total xs⟩

end CertiLeanTest.Certify.ModuleWrapperRun

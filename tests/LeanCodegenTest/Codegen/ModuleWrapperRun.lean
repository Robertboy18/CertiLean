/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Tactic.Codegen.Certify

/-!
# The generated closing theorem of the wrapper `Box.ctorIdx`, on both constructors

`Box` here is a copy of the inductive `ModuleWrapper.Box`. Lean keeps no impure LCNF of imported
modules, so `certify_codegen` records the copy in this module. The Lean 4.35 compiler emits
`Box.ctorIdx` as the wrapper `let _x.6 := Box.ctorIdx._redArg x.5; return _x.6` over the erased
type parameter `α.4` and the borrowed object `x.5`, and its callee `Box.ctorIdx._redArg` as an
object `cases` on its parameter. On the wrapper route (`Tactic.Codegen.Wrapper`) `certify_codegen`
gives the closing theorem `Box.ctorIdx.codegen.refines : ShapedModuleCallRefines …` over the
declaration of `Box.ctorIdx._redArg` (`Closing.Input.wrapperCallRefines`) and the data it is
stated over. Every statement below is over that generated data: the declaration
`Box.ctorIdx.codegen.declaration` and its parameters, the shape context
`Box.ctorIdx.codegen.shapes`, the body `Box.ctorIdx.codegen.code`, the Clight function
`Box.ctorIdx.codegen.function`, and the program and runtime of the inline-closure header.

The generated data, by kernel evaluation:

* `params_eq`: the parameters are `α.4`, of the erased type, and `x.5`, a borrowed `tobj`;
* `shapes_eq`: the shape context claims, for `_uniq.5`, the constructor shape with the layouts of
  `Box.empty` and `Box.full`, and no shape for any other local.

Each constructor has a theorem that the entry premises hold, with no execution, and a theorem
that the call runs:

* on `Box.empty` (the tagged value `lean_box(0)`): `emptyEntry` gives the premises; `emptyCallRun`
  gives a `ClightCallRun` of the function returning the tagged value `0` (claim level 1);
* on a `Box.full` object at heap address `0` (with any two fields): `fullEntry` gives the premises;
  `fullCallRun` gives a `ClightCallRun` returning the tagged value `1` (claim level 1).

The argument of the erased parameter is `lean_box(0)` in both. Neither run is at claim level 3:
no theorem relates the C result to the Lean value. The `example`s at the end check the Lean
values, `0` on `Box.empty` and `1` on `Box.full`.

The `#guard_msgs` around `certify_codegen` pins that the command logs no error.
-/

open Lean Lean.Compiler.LCNF
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegen.Simulation.Concrete.Heap

namespace LeanCodegenTest.Codegen.ModuleWrapperRun

/-- The copy of `ModuleWrapper.Box`: an empty box, or a box holding a value and a count. -/
inductive Box (α : Type) where
  | empty
  | full (a : α) (n : Nat)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certify_codegen Box.ctorIdx

/-- The program of the C file of `Box.ctorIdx`, checked against the inline-closure header. -/
noncomputable abbrev program : CheckedProgram :=
  Box.ctorIdx.codegen.input.headerProgram Box.ctorIdx.codegen.inline_closure

/-- The runtime interface of the inline-closure header over `program`. -/
noncomputable abbrev runtime : Concrete.Runtime.Interface :=
  Box.ctorIdx.codegen.input.headerRuntime Box.ctorIdx.codegen.inline_closure

/-- The module of the closed calls of `Box.ctorIdx.codegen.refines`: the recorded declaration of
`Box.ctorIdx._redArg`. -/
noncomputable abbrev calleeModule : List (Decl .impure) :=
  [Box.ctorIdx.codegen.callee.LeanCodegenTest.Codegen.ModuleWrapperRun.Box.ctorIdx._redArg.declaration]

/-! ## The generated data -/

/-- The parameters of the generated declaration of `Box.ctorIdx`: `α.4`, of the erased type, and
the borrowed object `x.5`. -/
theorem params_eq :
    Box.ctorIdx.codegen.declaration.params.toList =
      [{ fvarId := uniqFVarId 4, binderName := .num `α 4, type := erasedExpr, borrow := false },
        { fvarId := uniqFVarId 5, binderName := .num `x 5, type := tobj, borrow := true }] := by
  kernel_rfl

/-- The generated shape context of `Box.ctorIdx` claims, for `x.5`, the constructor shape with the
layouts (tag, object fields, machine-word fields, scalar bytes) of `Box.empty` and `Box.full`, and
no shape for any other local. -/
theorem shapes_eq :
    Box.ctorIdx.codegen.shapes = fun localId =>
      cond (localId == uniqFVarId 5) (some (.constructor [⟨0, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩])) none := by
  kernel_rfl

/-! ## The source runs -/

/-- `Box.full`: the constructor with tag 1 and two object fields. -/
def fullInfo : CtorInfo :=
  { name := ``Box.full, cidx := 1, size := 2, usize := 0, ssize := 0 }

/-- The source state of the `Box.full` branch: the `Box.full` object with the object fields `a`
and `n` at address 0 of the empty state. -/
def fullState (a n : LeanCodegen.Runtime.Value) : LeanCodegen.Runtime.State :=
  (LeanCodegen.Runtime.State.empty.allocateConstructor fullInfo [a, n]).1

/-- The readback summaries of the closed calls of `calleeModule` at depth 1, the depth of the call
of `Box.ctorIdx._redArg`. -/
noncomputable abbrev summaries :=
  Source.Readback.closedSummaries calleeModule (Source.Claim.closeCallsSummaries calleeModule)
    Source.Model.enter Source.Model.leave 1

/-- On `lean_box(0)` for the erased parameter and `Box.empty` (the tagged value `0`), the
parameters of the generated declaration bind in the frame `Source.Model.enter` of the empty state,
and the readback denotation of the generated body from there returns the tagged value `0`. -/
theorem emptyDenote :
    ((bindParams (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls calleeModule))
          Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .tagged 0]
          (Source.Model.enter LeanCodegen.Runtime.State.empty)).bind fun entryState =>
        (Source.Readback.denote summaries Box.ctorIdx.codegen.code
          Source.Readback.JoinDen.empty entryState).map (·.1)) =
      some (.tagged 0) := by
  rfl

/-- On `lean_box(0)` for the erased parameter and the address `0` of the `Box.full` object of
`fullState a n`, the parameters of the generated declaration bind in the frame
`Source.Model.enter` of that state, and the readback denotation of the generated body from there
returns the tagged value `1`. -/
theorem fullDenote (a n : LeanCodegen.Runtime.Value) :
    ((bindParams (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls calleeModule))
          Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .heap 0]
          (Source.Model.enter (fullState a n))).bind fun entryState =>
        (Source.Readback.denote summaries Box.ctorIdx.codegen.code
          Source.Readback.JoinDen.empty entryState).map (·.1)) =
      some (.tagged 1) := by
  rfl

/-- The body of the declaration of `calleeModule` has lexically scoped join points. -/
theorem calleeJoinsScoped :
    ∀ d ∈ calleeModule, ∀ body, d.value = .code body → Source.Guard.scopedOk [] body = true :=
  Source.Claim.joinsScoped_of_bodiesScopedCheck (by decide +kernel)

/-- A readback denotation of `Box.ctorIdx.codegen.code` under `summaries` is a run of the body in
the model of the closed calls of `calleeModule` (`Readback.denote_sound`). -/
theorem exec_of_denote {entryState bodyState : LeanCodegen.Runtime.State}
    {result : LeanCodegen.Runtime.Value}
    (denoted :
      Source.Readback.denote summaries Box.ctorIdx.codegen.code Source.Readback.JoinDen.empty
        entryState = some (result, bodyState)) :
    Exec (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls calleeModule)) JoinEnv.empty
      entryState Box.ctorIdx.codegen.code (.returned result bodyState) :=
  Source.Readback.denote_sound (σ := summaries)
    (c := (Source.Model.prims.closeCalls calleeModule).call)
    (fun _ _ _ _ h =>
      Source.Model.literal?_iff.1 (by erw [Source.Readback.closedSummaries_literal] at h; exact h))
    (fun _ _ _ _ _ h => Source.Claim.closeCallsSummaries_sound calleeJoinsScoped 1 h)
    (Source.Guard.scopedOk_sound [] _ (by decide +kernel))
    (Source.Readback.JoinsRealize.nil _ _ _) denoted

/-! ## The entry premises -/

/-- **The entry premises of `Box.ctorIdx.codegen.refines` hold on `Box.empty` (no execution).**
The arguments `lean_box(0)` (for the erased parameter) and `lean_box(0)` (the tagged value `0` of
`Box.empty`) have the generated types of the parameters of `Box.ctorIdx.codegen.declaration`, and
the shapes that `Box.ctorIdx.codegen.shapes` claims in the empty heap; the objects of the empty
state lie below its allocation frontier; and the parameters bind to the arguments in the frame
`Source.Model.enter` of the empty state, in the model of the closed calls of every module `P`. -/
theorem emptyEntry :
    ParametersTyped Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .tagged 0] ∧
      ParametersShaped Box.ctorIdx.codegen.shapes LeanCodegen.Runtime.State.empty.heap
        Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .tagged 0] ∧
      LeanCodegen.Runtime.State.empty.HeapBelowNext ∧
      ∀ P : List (Decl .impure), ∃ entryState,
        bindParams (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls P))
          Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .tagged 0]
          (Source.Model.enter LeanCodegen.Runtime.State.empty) = some entryState := by
  have typed :
      ParametersTyped Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .tagged 0] := by
    rw [params_eq]
    exact .cons (.tagged _ _ rfl) (.cons (.tagged _ _ rfl) .nil)
  have shaped : ParametersShaped Box.ctorIdx.codegen.shapes LeanCodegen.Runtime.State.empty.heap
      Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .tagged 0] := by
    rw [params_eq, shapes_eq]
    exact ⟨Shaped.none _ _, Shaped.tagged_zero _ _, trivial⟩
  exact ⟨typed, shaped, (fun _ _ found => nomatch found), fun _ => typed.bindParams_exists _⟩

/-- **The entry premises of `Box.ctorIdx.codegen.refines` hold on a `Box.full` object of the heap
(no execution).** The arguments `lean_box(0)` (for the erased parameter) and `.heap 0` (the address
of the `Box.full` object of `fullState a n`) have the generated types of the parameters of
`Box.ctorIdx.codegen.declaration`, and the shapes that `Box.ctorIdx.codegen.shapes` claims in the
heap of `fullState a n`, the object matching the layout of `Box.full`; the objects of that state
lie below its allocation frontier; and the parameters bind to the arguments in the frame
`Source.Model.enter (fullState a n)`, in the model of the closed calls of every module `P`. -/
theorem fullEntry (a n : LeanCodegen.Runtime.Value) :
    ParametersTyped Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .heap 0] ∧
      ParametersShaped Box.ctorIdx.codegen.shapes (fullState a n).heap
        Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .heap 0] ∧
      (fullState a n).HeapBelowNext ∧
      ∀ P : List (Decl .impure), ∃ entryState,
        bindParams (LeanCodegen.Runtime.model (Source.Model.prims.closeCalls P))
          Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .heap 0]
          (Source.Model.enter (fullState a n)) = some entryState := by
  have typed :
      ParametersTyped Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .heap 0] := by
    rw [params_eq]
    exact .cons (.tagged _ _ rfl) (.cons (.heap _ _ rfl) .nil)
  have shaped : ParametersShaped Box.ctorIdx.codegen.shapes (fullState a n).heap
      Box.ctorIdx.codegen.declaration.params.toList [.tagged 0, .heap 0] := by
    rw [params_eq, shapes_eq]
    refine ⟨Shaped.none _ _, ?_, trivial⟩
    exact Shaped.of_holds
      (.constructorHeap _ 0 _ rfl ⟨1, 2, 0, 0⟩ (.tail _ (.head _))
        ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩)
  exact ⟨typed, shaped,
    LeanCodegen.Runtime.State.empty.allocate_heapBelowNext _ (fun _ _ found => nomatch found),
    fun _ => typed.bindParams_exists _⟩

/-! ## The runs of the generated C function -/

/-- **The call of the generated C function of `Box.ctorIdx` on `Box.empty` returns `0` (claim
level 1).** There is a final source state `bodyState` with a `ClightCallRun` of
`Box.ctorIdx.codegen.function` on the arguments `lean_box(0)` and `lean_box(0)` from the empty
source state to `Source.Model.leave` of it, returning the tagged value `0`, in the concrete Clight
model of the program and runtime of the inline-closure header: `Box.ctorIdx.codegen.refines` at
the entry premises `emptyEntry` and the run of the body that `emptyDenote` reads back. -/
theorem emptyCallRun :
    ∃ bodyState : LeanCodegen.Runtime.State,
      ClightCallRun program runtime Program.GeneratedMainInlineHeader.identifiers.projection
        Box.ctorIdx.codegen.function (GeneratedValueType · Box.ctorIdx.codegen.declaration.type)
        [.tagged 0, .tagged 0] LeanCodegen.Runtime.State.empty
        (Source.Model.leave LeanCodegen.Runtime.State.empty bodyState) (.tagged 0) := by
  obtain ⟨entryState, bound, denoted⟩ := Option.bind_eq_some_iff.1 emptyDenote
  obtain ⟨⟨result, bodyState⟩, denoted, same⟩ := Option.map_eq_some_iff.1 denoted
  cases same
  obtain ⟨typed, shaped, below, _⟩ := emptyEntry
  exact ⟨bodyState,
    Box.ctorIdx.codegen.refines _ _ _ _ _ typed shaped below bound (exec_of_denote denoted)⟩

/-- **The call of the generated C function of `Box.ctorIdx` on a `Box.full` object returns `1`
(claim level 1).** For every pair of fields `a`, `n`, there is a final source state `bodyState`
with a `ClightCallRun` of `Box.ctorIdx.codegen.function` on `lean_box(0)` and the address `0` of
the `Box.full` object of `fullState a n`, from that state to `Source.Model.leave` of it, returning
the tagged value `1`, in the concrete Clight model of the program and runtime of the inline-closure
header: `Box.ctorIdx.codegen.refines` at the entry premises `fullEntry` and the run of the body
that `fullDenote` reads back. -/
theorem fullCallRun (a n : LeanCodegen.Runtime.Value) :
    ∃ bodyState : LeanCodegen.Runtime.State,
      ClightCallRun program runtime Program.GeneratedMainInlineHeader.identifiers.projection
        Box.ctorIdx.codegen.function (GeneratedValueType · Box.ctorIdx.codegen.declaration.type)
        [.tagged 0, .heap 0] (fullState a n)
        (Source.Model.leave (fullState a n) bodyState) (.tagged 1) := by
  obtain ⟨entryState, bound, denoted⟩ := Option.bind_eq_some_iff.1 (fullDenote a n)
  obtain ⟨⟨result, bodyState⟩, denoted, same⟩ := Option.map_eq_some_iff.1 denoted
  cases same
  obtain ⟨typed, shaped, below, _⟩ := fullEntry a n
  exact ⟨bodyState,
    Box.ctorIdx.codegen.refines _ _ _ _ _ typed shaped below bound (exec_of_denote denoted)⟩

/-! ## The Lean values -/

example : (Box.empty : Box Nat).ctorIdx = 0 := rfl

example (a n : Nat) : (Box.full a n).ctorIdx = 1 := rfl

/--
info: #assert_axioms: checked 11, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#assert_axioms params_eq shapes_eq emptyDenote fullDenote calleeJoinsScoped exec_of_denote
  emptyEntry fullEntry emptyCallRun fullCallRun Box.ctorIdx.codegen.refines

end LeanCodegenTest.Codegen.ModuleWrapperRun

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Layout
public import CertiLean.Contract.Counted.Cover

/-!
# Selecting ordinary families alongside a covering table
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

namespace CheckedTable

namespace File

variable {input : Closing.Input} {file : File input}
  {value : Name → SourceValue} {apply : Application} {gives : Source.Model.ForeignAnswers}
  {Op : Type} {T : Source.Model.CallTable Op} {bindings : Bindings Op}
  {runtime : Runtime.Interface} {ghost : MpzGhost}

open CertiLean.Source.Model (CallFamily)

variable {A : Type} {O : Source.Model.CallTable A}
  {ids : ProjectionHeaderClight.Identifiers} {header : Program.HeaderBoundary}
  {primitives : CertiLean.Runtime.Primitives} {keep : CallFamily → Bool}

/-- All new names are either disjoint operations of O, or operations of
ordinary families excluded from ordinary witness dispatch. This restriction
is only on the checker. A separate proof must cover every source step. -/
structure Selection (O : Source.Model.CallTable A) (T : Source.Model.CallTable Op)
    (keep : CallFamily → Bool) : Prop where
  names : ∀ op, (∃ x, T.name op = O.name x) ∨
    (T.name op ∈ CertiLean.Runtime.Primitives.tableNames ∧ T.name op ∉ intrinsic ∧
      ∀ kind, keep kind = true → ∀ x, T.name op ≠ kind.name x)

/-- The profile retains the exact ordinary signatures and listings of
the selected families. -/
def selected (profile : RouteProfile input.program runtime ids header primitives)
    (keep : CallFamily → Bool) : RouteProfile input.program runtime ids header primitives :=
  { profile with tableCalls := profile.tableCalls.map fun ⟨kinds, listing⟩ =>
    (kinds.filter keep, listing) }

/-- The ordinary checker cannot dispatch to an operation of the new
table after the selected family restriction. -/
theorem Selection.available (choice : Selection O T keep) (layout : file.Layout O value)
    {profile : RouteProfile input.program runtime ids header primitives} (apply : Application) :
    Available (selected (input := input) profile keep)
      (((file.base value apply).withPartialApply file.globals).withTable T) := by
  intro name picked args s t v called
  have listed := Available.listed picked
  rcases called with old | ⟨op, rfl, _⟩
  · change ((Source.Model.primsAt file.smallTags).withWarmCells
      (file.stored value)).call name args s t v at old
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.unstored name listed)] at old
    exact Source.Model.Prim.not_of_not_mem
      (CertiLean.Runtime.Primitives.notMem_primNames_of_mem_tableNames listed)
      (vs := args) (s := s) (s' := t) (r := v) old
  · rcases choice.names op with ⟨x, same⟩ | ⟨_, other, apart⟩
    · exact layout.outside x (same ▸ listed)
    rcases picked with direct | ⟨pair, profileEq, kind, inKinds, x, same⟩
    · exact other direct
    obtain ⟨⟨kinds, listing⟩, _, rfl⟩ := Option.map_eq_some_iff.mp profileEq
    exact apart kind (List.mem_filter.mp inKinds).2 x same

/-- The same fact includes the family-only call checker used for the
prefix, with the same program and selected operations. -/
theorem Selection.separate (choice : Selection O T keep) (layout : file.Layout O value)
    {inline : input.inlineClosure = true} {layers : RouteLayers input.program runtime ghost true} :
    BodyFrame.Separate (selected (input := input) (file.profile T value apply inline layers) keep) :=
  fun pair found kind member op =>
    choice.available (profile := file.profile T value apply inline layers) layout apply _
      (.inr ⟨pair, found, kind, member, op, rfl⟩)

/-- The checked layout keeps both dispatch classes out of warm storage. -/
theorem Selection.fresh (choice : Selection O T keep) (layout : file.Layout O value)
    (op : Op) : file.stored value (T.name op) = none := by
  rcases choice.names op with ⟨x, same⟩ | ⟨listed, _⟩
  · rw [same]
    exact layout.fresh x
  · exact layout.unstored _ listed

/-- Neither dispatch class can be mistaken for a generated or inline
function when the function map excludes ordinary table names. -/
theorem Selection.extra (choice : Selection O T keep) (layout : file.Layout O value)
    (outside : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, file.functions name = none)
    (op : Op) : file.functions (T.name op) = none := by
  rcases choice.names op with ⟨x, same⟩ | ⟨listed, _⟩
  · rw [same]
    exact layout.extra x
  · exact outside _ listed

/-- Check the same callee facts and complete body witnesses with both
ordinary profiles restricted to the supported families. -/
def SelectedBodies (file : File input) (T : Source.Model.CallTable Op)
    (bindings : Bindings Op) (value : Name → SourceValue) (apply : Application)
    (inline : input.inlineClosure = true) (layers : RouteLayers input.program runtime ghost true)
    (keep : CallFamily → Bool) : Prop :=
  file.BodiesWith T bindings
    (selected (input := input) (file.profile T value apply inline layers) keep)
    (selected (input := input) (file.standardProfile inline layers) keep)

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime

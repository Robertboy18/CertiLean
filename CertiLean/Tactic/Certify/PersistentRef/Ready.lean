/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Calls
public import CertiLean.Tactic.Certify.PersistentRef.Endpoint

import all Init.Meta.Defs
import all Init.Prelude

/-!
# Checking every member of a persistent reader

The two operations have ordinary runtime names. No declaration is added to
the list of disjoint names in a file layout. The checker handles both names
explicitly with the selected persistent rules. Ordinary primitive and internal
calls, including the arithmetic headers, keep their original checks.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd
open CertiLean.Source.Model.PersistentRef

namespace CertiLean.Tactic.Certify.PersistentRef

open CheckedTable CheckedTable.File

/-- There are no names outside the standard list. This table is used only
by the layout checker for additional names. -/
def disjoint : Source.Model.CallTable Empty where
  name x := nomatch x
  symbol x := nomatch x
  dropped x := nomatch x
  Step x := nomatch x
  name_inj := by intro x; cases x

/-- The list of nonstandard operations is complete. -/
theorem complete : ∀ x : Empty, x ∈ ([] : List Empty) := fun x => nomatch x

/-- Standard names are already checked by the stored-values layout. -/
theorem outside : ∀ op, disjoint.name op ∉ CertiLean.Runtime.Primitives.tableNames :=
  fun op => nomatch op

/-- All family operations in the supported fragment use explicit bindings. -/
def keep : Source.Model.CallFamily → Bool := fun _ => false

/-- Both reference operations have existing runtime names. -/
theorem listed (op : Op) : table.name op ∈ CertiLean.Runtime.Primitives.tableNames :=
  BodyFrame.family_mem (.fixed .refs) op.base

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- No arithmetic or array call can be mistaken for one of these operations. -/
theorem choice : Selection disjoint table keep := by
  constructor
  intro op
  exact .inr ⟨listed op, by cases op <;> decide +kernel, fun _ h => nomatch h⟩

variable {input : Closing.Input} {file : CheckedTable.File input} {value : Name → SourceValue}
  {apply : Application} {inline : input.inlineClosure = true} {codes : Name → Value}
  {ghost : MpzGhost} {rt : Runtime.Interface} {base : BlockAllocation}
  {gives : Source.Model.ForeignAnswers}

/-- Neither warm storage nor the ordinary primitive relation supplies these names. -/
theorem absent (layout : file.Layout disjoint value) (apply : Application) (op : Op)
    (args s t v) :
    ¬ ((file.base value apply).withPartialApply file.globals).call (table.name op) args s t v := by
  intro h
  change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
    (table.name op) args s t v at h
  rw [CertiLean.Runtime.Primitives.withWarmCells_call_other
    (layout.unstored _ (listed op))] at h
  exact Source.Model.Prim.not_of_not_mem
    (CertiLean.Runtime.Primitives.notMem_primNames_of_mem_tableNames (listed op))
    (vs := args) (s := s) (s' := t) (r := v) h

/-- Provide each callee to module recursion at the original closed-call bound.
Module recursion discharges the closed-call premise of every frame. -/
theorem ready
    {layers : RouteLayers input.program rt ghost.headed true}
    (layout : file.Layout disjoint value)
    (noTag : file.tag = none) (survives : file.need.survives = true)
    (bodies : file.SelectedBodies table (bindings input.program) value apply inline layers keep)
    (outsideMap : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, file.functions name = none)
    (framed : ghost.Framed) (defined : TablesDefined file.need input.program file.excluded)
    (contracts : ContractLayer.IncludesOf entries rt ghost.headed) :
    ∀ d ∈ file.declarations, ∃ callee : JoinedCallee input.program rt,
      callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
      file.functions d.name = some callee.lowered.function ∧
      (∀ ⦃reserved allocation memory⦄, file.warm value reserved allocation memory →
        (StaticValues.mk file.module.statics value).PlacedAt callee.directContext
          input.program.input reserved allocation memory) ∧
      ∀ frame : BodyFrame input.programCertificate input.program rt
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
        (((file.base value apply).withTable table).withPartialApply file.globals)
        file.functions callee file.module.statics file.module.cells true (joinsOf d)
        file.need.drops file.need.tags file.need.scalars file.need.closures
        file.excluded file.checked gives codes
        (Along (RouteTie file.need codes (RouteStrings input.program) ghost.headed base)),
        BodyFrame.WithCalls false
          (((file.base value apply).withTable table).withPartialApply file.globals)
          file.declarations frame.R (frame.Runs file.fieldReads callee.code) := by
  intro d found
  obtain ⟨m, member, rfl⟩ := List.mem_map.mp found
  obtain ⟨g, named, checkedBase, lookup, same, witness, checked⟩ := bodies m member
  refine ⟨g, named, checkedBase, lookup, ?_, fun frame => ?_⟩
  · rw [same]
    exact fun _ _ _ warm => warm.1 m member
  · let ordinary := selected (input := input) (file.standardProfile inline layers) keep
    have presented : PreservesPresented ordinary
        (((file.base value apply).withPartialApply file.globals).withTable table) := by
      intro target found
      simp [ordinary, selected, standardProfile, noTag] at found
    intro closed _ _ typed
    exact Witness.checkAt_sound (frame := frame) (ambient := JoinEnv.empty) (base := ordinary)
      (provides (frame := frame) (p := (file.base value apply).withPartialApply file.globals)
        framed survives defined contracts (absent layout apply) fun _ _ _ _ _ called =>
          Source.closedCall_mono (rt := CertiLean.Runtime.model
            (((file.base value apply).withTable table).withPartialApply file.globals))
            ((file.base value apply).withPartialApply file.globals).call
            (fun _ _ _ _ _ => id) (closed _ _ _ _ _ called))
      (choice.separate layout) rfl
      (validates_of_available rfl (layout.mapped_prim_of_extra (choice.extra layout outsideMap) apply)
        (choice.available layout apply) presented rfl)
      witness [] _ checked BodyFrame.Scope.empty (JoinEnv.Extends.empty _) typed

end CertiLean.Tactic.Certify.PersistentRef

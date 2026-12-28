/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Process.Calls
public import CertiLean.Tactic.Certify.CheckedTable.Selection
import all CertiLean.Source.Claim.CallFamily
import all Init.Meta.Defs
import all Init.Prelude

/-!
# Process calls and ordinary runtime dispatch
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall Shape)
open CertiLean.Source.Model.Process
open CertiLean.Source.Model.FixedTask (Slots)
open CertiLean.EndToEnd
open CertiLean.Source.Model (CallFamily RuntimeTable WaitOp)
open Lean.Compiler.LCNF

variable {input : Closing.Input} {file : CheckedTable.File input}
  {value : Name → SourceValue} {apply : CheckedTable.Application}
  {cls : Classes} {slots : Slots} {gives : ForeignAnswers}
  {initial : BlockAllocation} {snapshot : Memory.State} {codes : Name → Value}
  {ghost : MpzGhost} {runtime : Runtime.Interface} {baseRuntime : MpzGhost → Runtime.Interface}
  {heap : CertiLean.Runtime.Heap} {inline : input.inlineClosure = true}

/-- These are exactly the three process calls outside the original tables. -/
def operations : List Op := [.spawn, .takeStdin, .wait]

/-- The file layout checks all child-process names. -/
theorem all (op : Op) : op ∈ operations := by cases op <;> decide

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- The child methods and spawn are outside every earlier table. -/
theorem outside (op : Op) : (row op).name ∉ Source.primNames ∧
    (row op).name ∉ CertiLean.Runtime.Primitives.tableNames := by
  cases op <;> decide +kernel

/-- The ordinary table layout can be checked independently of the
specific handles, scheduler and process answers. -/
theorem apart (cls : Classes) (gives : ForeignAnswers) (op : Op) :
    (table cls gives).name op ∉ CertiLean.Runtime.Primitives.tableNames :=
  (outside op).2

/-- Route the whole wait family away from ordinary witness selection.
The operation proof accepts Task.get and covers its old steps too. -/
def keep : CallFamily → Bool
  | .fixed .waits => false
  | _ => true

/-- No family still available to ordinary dispatch contains Task.get. -/
theorem other (kind : CallFamily) (kept : keep kind = true) (x : kind.Op) :
    WaitOp.get.name ≠ kind.name x := by
  cases kind with
  | fixed k =>
    intro same
    rcases RuntimeTable.same_table_of_name (a := .waits) (x := WaitOp.get)
      (b := k) (y := x) same with rfl | ⟨h, _⟩ | ⟨h, _⟩
    · cases kept
    · cases h
    · cases h
  | foreign row =>
    exact Source.Model.CallFamily.distinct .waits WaitOp.get row

/-- The single shared symbol is checked by the covering rule only. -/
theorem choice :
    CheckedTable.File.Selection (table cls gives) (actions cls slots gives) keep where
  names action := by
    cases action with
    | child op => exact .inl ⟨op, rfl⟩
    | get =>
      refine .inr ⟨BodyFrame.family_mem (.fixed .waits) WaitOp.get, ?_, other⟩
      change WaitOp.get.name ∉ CheckedTable.intrinsic
      decide +kernel

/-- All of the original runtime steps at a shared symbol remain in the
new table. At every other name the original source is silent. -/
theorem covers (layout : file.Layout (table cls gives) value) :
    CheckedTable.Covers (actions cls slots gives)
      (((file.base value apply).withPartialApply file.globals).withTables gives) := by
  have absent (a : Action) (args s t v) :
      ¬ ((file.base value apply).withPartialApply file.globals).call a.name args s t v := by
    intro called
    change ((Source.Model.primsAt file.smallTags).withWarmCells
      (file.stored value)).call ((actions cls slots gives).name a) args s t v at called
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (choice.fresh layout a)] at called
    have other : a.name ∉ Source.primNames := by
      cases a with
      | child op => exact (outside op).1
      | get => decide +kernel
    exact Source.Model.Prim.not_of_not_mem other called
  intro a args s t v called
  cases a with
  | child op =>
    exact absurd (CertiLean.Runtime.Primitives.call_of_notMem_tableNames (outside op).2 called)
      (absent (.child op) _ _ _ _)
  | get =>
    exact Source.Model.FixedTask.ordinary
      (Source.Model.FamilyOp.step_of_withTables ⟨.fixed .waits, WaitOp.get⟩ rfl
        (absent .get) called)

end CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess

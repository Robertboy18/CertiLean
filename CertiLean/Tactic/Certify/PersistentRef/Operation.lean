/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.PersistentRef.Schedule

/-! # Runtime and frame laws for scheduled reference calls

The scheduler and allocation ghost remain the ones chosen by the caller.
Both the ordinary counted operations and the persistent cases preserve
the constructor and reference count conditions used by the checker.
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
open CertiLean.Source.Model (ForeignAnswers RuntimeTable)

namespace CertiLean.Tactic.Certify.PersistentRef

open Contract.RefCell

namespace Scheduled

/-- Use the two scheduled reference contracts at their original symbols. -/
def entries (gives : ForeignAnswers) : List Contract.Entry :=
  [scheduledEntry gives .get, scheduledEntry gives .swap]

/-- Extend the actual reader runtime with precisely these two contracts. -/
noncomputable def runtime (gives : ForeignAnswers) (base : MpzGhost → Runtime.Interface) :=
  CheckedTable.withEntries base (entries gives)

/-- The ordinary layers and every original external call remain available. -/
theorem runtime_ready {program : CheckedProgram} {base : MpzGhost → Runtime.Interface}
    {externs : Source.Model.Externs} {asked : List Contract.Entry}
    (gives : ForeignAnswers) (rt : RouteRuntime program base externs asked) :
    RouteRuntime program (runtime gives base) externs asked where
  layers := (CheckedTable.added rt (entries gives)).layers
  arrays := (CheckedTable.added rt (entries gives)).arrays
  tables := (CheckedTable.added rt (entries gives)).tables
  contracts := fun ghost => (rt.contracts ghost).lift _
  silent := rt.silent

variable {gives : ForeignAnswers} {op : Op} {args : List SourceValue}
  {s t : CertiLean.Runtime.State} {old : SourceValue} {ghost : MpzGhost}
  {need : RouteConfig} {code : Name → Value} {strings : Prop} {base : BlockAllocation}
  {ids : ProjectionHeaderClight.Identifiers}

/-- Frame facts for both forms of access. -/
def Framed (s t : CertiLean.Runtime.State) : Prop :=
  (∀ x, t.read x = s.read x) ∧ s.KeepsCounted t ∧ s.KeepsConstructors t

/-- Ordinary heap changes have these same frame properties. -/
theorem Framed.of_table (locals : ∀ x, t.read x = s.read x) (step : s.TableStep t) :
    Framed s t := ⟨locals, step.keepsCounted, step.keepsConstructors⟩

/-- Compose changes by the calling and intervening threads. -/
theorem Framed.trans {u : CertiLean.Runtime.State} (a : Framed s u) (b : Framed u t) :
    Framed s t :=
  ⟨fun x => (b.1 x).trans (a.1 x), a.2.1.trans b.2.1,
    CertiLean.Runtime.State.keepsConstructors_law.trans a.2.2 b.2.2⟩

/-- A reference operation preserves the frame and returns an object,
including every allowed change before and after the access. -/
theorem frame (step : (scheduled gives).Step op args s t old) :
    Framed s t ∧ old.IsObject := by
  have single {s t v} (own : op.own args s t v) : Framed s t ∧ v.IsObject := by
    refine ⟨?_, Op.own_object own⟩
    rcases own with counted | ⟨_, _, _, _, _, _, _, run⟩
    · exact .of_table counted.reads (RuntimeTable.tableStep (kind := .refs) (op := op.base) counted)
    · exact ⟨reads run, keeps run⟩
  obtain ⟨_, _, ⟨before, own, after⟩, rfl, rfl, rfl, rfl⟩ := step
  have a := Framed.of_table before.frame.1 before.frame.2
  have b := Framed.of_table after.frame.1 after.frame.2
  exact ⟨(a.trans (single own).1).trans b, (single own).2⟩

/-- The chosen runtime has the exact contract used at each access. -/
theorem entry_mem (op : Op) : scheduledEntry gives op ∈ entries gives := by
  cases op
  · exact .head _
  · exact .tail _ (.head _)

end Scheduled

end CertiLean.Tactic.Certify.PersistentRef

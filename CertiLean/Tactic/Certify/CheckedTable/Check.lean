/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Layout
public import CertiLean.Simulation.Ground.SourceCalls

/-!
# Checking a recorded file

Each member contributes its own entry proof and body witness. A single
check of names, calls and stored values serves every recursive call.
All proofs use the recorded programs and their original parameter lists.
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

/-- Values read through the once protocol have their declared source type. -/
def TypedCells (file : File input) (value : Name → SourceValue) : Prop :=
  ∀ entry ∈ file.module.cells, GeneratedValueType (value entry.1) entry.2.1

/-- Check each dependency class once. Scan only the statics and cells
when checking for collisions with the list of ordinary table names. -/
noncomputable def checkLayout (file : File input) (T : Source.Model.CallTable Op) (ops : List Op) : Bool :=
  ToClight.namesNodupCheck (file.declarations.map (·.name)) &&
    joinEntries (input.resolved.context input.runtime).closureMaxArgs file.declarations &&
    CertiLean.Runtime.declsInPlaceWith file.fieldReads file.declarations &&
    (ops.all fun op => (file.functions (T.name op)).isNone) &&
    Closing.tablesApart (ops.map T.name ++ CertiLean.Runtime.Primitives.tableNames)
      file.module.statics file.module.cells &&
    Closing.tablesUnmapped file.functions file.module.statics file.module.cells &&
    (!file.tag.isSome ||
      (Closing.tablesApart [``getObjTagNat] file.module.statics file.module.cells &&
        ops.all fun op => decide (T.name op ≠ ``getObjTagNat)))

/-- A complete list of operations and the actual stored cells rule out
dispatching the same name as both an external and a stored value. -/
theorem layout_of_check {ops : List Op} (all : ∀ op, op ∈ ops)
    (outside : ∀ op, T.name op ∉ CertiLean.Runtime.Primitives.tableNames)
    (checked : file.checkLayout T ops = true) (typed : file.TypedCells value)
    (members : ∀ m ∈ file.members, m.RouteCalleeReady ∧
      m.declaration ∈ input.resolved.internalized.declarations.toList) :
    file.Layout T value := by
  obtain ⟨checked, tag⟩ := Bool.and_eq_true_iff.mp checked
  simp only [Bool.and_eq_true, List.all_eq_true, Closing.tablesApart] at checked
  obtain ⟨⟨⟨⟨⟨names, entries⟩, inPlace⟩, extra⟩, statics, cells⟩, unmapped⟩ := checked
  have separate (n) (listed : n ∈ ops.map T.name ++ CertiLean.Runtime.Primitives.tableNames) :
      file.stored value n = none := by
    cases found : file.stored value n with
    | none => rfl
    | some v =>
      have hit : (Closing.tablesStored file.module.statics file.module.cells value n).isSome =
          true := by change (file.stored value n).isSome = true; rw [found]; rfl
      rcases Closing.exists_mem_of_tablesStored hit with ⟨p, mem, rfl⟩ | ⟨p, mem, rfl⟩
      · simpa [listed] using statics p mem
      · simpa [listed] using cells p mem
  refine ⟨ToClight.namesNodupCheck_iff.mp names, ?_, fun m mem => (members m mem).2,
    entries, inPlace, fun op => Option.isNone_iff_eq_none.mp (extra op (all op)), outside,
    fun op => separate _ (List.mem_append_left _ (List.mem_map_of_mem (all op))),
    fun n mem => separate n (List.mem_append_right _ mem), ?_, typed, ?_⟩
  · intro d mem
    obtain ⟨m, member, rfl⟩ := List.mem_map.mp mem
    exact (members m member).1.notExtern
  · intro n stored
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp stored
    exact Closing.of_tablesUnmapped unmapped found
  · intro on
    rw [on, Bool.not_true, Bool.false_or] at tag
    simp only [Bool.and_eq_true, List.all_eq_true, Closing.tablesApart, decide_eq_true_eq] at tag
    obtain ⟨⟨statics, cells⟩, extra⟩ := tag
    refine ⟨?_, fun op => extra op (all op)⟩
    cases found : file.stored value ``getObjTagNat with
    | none => rfl
    | some v =>
      have hit : (Closing.tablesStored file.module.statics file.module.cells value
          ``getObjTagNat).isSome = true := by
        change (file.stored value ``getObjTagNat).isSome = true
        rw [found]
        rfl
      rcases Closing.exists_mem_of_tablesStored hit with ⟨p, mem, eq⟩ | ⟨p, mem, eq⟩
      · simpa [eq] using statics p mem
      · simpa [eq] using cells p mem

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime

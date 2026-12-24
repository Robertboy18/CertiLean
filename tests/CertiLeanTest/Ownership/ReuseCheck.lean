/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Ownership.DeleteCheck
import CertiLean.Source.Ownership.ReuseCheck
import CertiLeanTest.Ownership.ReuseBody

/-!
# The cell after the fast arm of a reuse switch

An instance of `Exec.reuseSwitch_fast_cell` on the reuse switch `reuseCases` of
`CertiLeanTest/Ownership/ReuseBody.lean`: `cases f | false => setTag t 1; oset t[0] := y; jmp r t
| true => let a := ctor D[y]; jmp r a`, run in `Runtime.model` from `countedEntry`, where `f` is
`0`, `t` is `.heap 0` and cell 0 holds `oldCell` (index 0, the object field `◾`). Its premises
hold here: the one store is at a single position, and cell 0 holds a constructor.

* `entry_reuseSwitch_fast_cell`: after the fast arm, cell 0 holds the header of `oldCell` with the
  tag `1` and the one object field `.heap 1`, the value of `y`.
* `entry_reuseSwitch_slow_payload`: an instance of `Exec.reuseSwitch_slow_payload` on the same
  switch run in `logicalModel` from `logicalEntry`, where `f` is `1`: the slow arm allocates an
  object with the header of `allocatedCell`, the one object field `.heap 1` and no scalar field.
* `reuseChecked_accepts`, `reuseChecked_values`: the checker accepts `reuseCases` at the state
  `reuseChecked` (the token `t` of flag `f`, origin `x` and size 1, `y` owned, `x` a known
  constructor `C` of index 0 with one object field), and `Values` holds for that state on
  `logicalEntry` and `countedEntry`.
* `entry_reuseSwitch_related`: an instance of `Exec.reuseSwitch_related` on these: the states at
  the entry of `r` are related by `RelRenamedOutside (reuseRename 0 2)`.
* `entry_reuseSwitch_fast_cell_of_eval`: an instance of `Exec.reuseSwitch_fast_cell_of_eval` from
  `countedEntry` with no run of the switch: cell 0 holds what `entry_reuseSwitch_fast_cell` gives,
  and since the body of `r` is `⊥`, the switch runs to `⊥`.
* `entry_reuseSwitch_related_of_logical`: an instance of `Exec.reuseSwitch_related_of_logical`
  with no counted run: the same relation at the entry of `r`, and the counted run of the switch
  from `countedEntry` to `⊥`.
* `entry_delete_checked`: an instance of `Exec.delete_checked` on `del t; unreachable` at
  `reuseChecked`, from `countedEntry` and `logicalEntry`: `t` names `oldCell` at 0, a counted
  constructor (`countedEntry_deleteLive`), and after the deletion `Values` of the checker state
  with `t` owned and `RelOutside dead` hold.
-/

namespace CertiLeanTest.Ownership.ReuseCheck

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.Runtime CertiLean.Source.Ownership
open CertiLean.Source.Ownership.Invariant
open CertiLeanTest.Ownership.ReuseBody

/-- `Exec.reuseSwitch_fast_cell` on `countedEntry_exec`: the stores of the fast arm leave cell 0
with the tag `1` and the field `.heap 1`. -/
theorem entry_reuseSwitch_fast_cell (primitives : Runtime.Primitives) :
    ∃ stored : Runtime.State, CellStores 0 countedEntry stored ∧
      stored.heap 0 = some ⟨{ oldCell.header with tag := 1 }, .constructor [.heap 1] [] []⟩ := by
  obtain ⟨stored, -, -, fields, hstores, hcell, hlength, hfields, -⟩ :=
    Exec.reuseSwitch_fast_cell (header := oldCell.header) (objectFields := [.tagged 0])
      (usizeFields := []) (scalarBytes := []) reuseCases_switch (by decide) rfl rfl rfl
      (countedEntry_exec primitives)
  refine ⟨stored, hstores, ?_⟩
  rcases hfields 0 with ⟨arg, value, hlookup, hvalue, hfield⟩ | ⟨hlookup, -⟩
  · cases hlookup
    cases hvalue with
    | fvar hread =>
      have hread' : countedEntry.read yId = some value := hread
      have hy : countedEntry.read yId = some (.heap 1) := rfl
      rw [hy] at hread'
      cases hread'
      match fields, hlength, hfield, hcell with
      | [_], _, hfield, hcell =>
        cases hfield
        exact hcell
      | [], hlength, _, _ => simp at hlength
      | _ :: _ :: _, hlength, _, _ => simp at hlength
  · cases hlookup

/-- `Exec.reuseSwitch_slow_payload` on `logicalEntry_exec`: the slow arm allocates an object with
the header of `allocatedCell`, the object field `.heap 1` and no scalar field. -/
theorem entry_reuseSwitch_slow_payload (primitives : Runtime.Primitives) :
    ∃ (stored : Runtime.State) (allocated : HeapObject),
      Allocation [aId.name] logicalEntry stored allocated ∧
      allocated.header = allocatedCell.header ∧
      allocated.payload = .constructor [.heap 1] [] [] := by
  obtain ⟨values, stored, allocated, usizeFields, scalarBytes, -, -, hevals, halloc, hheader,
    hpayload, husize, hscalar, -⟩ :=
    Exec.reuseSwitch_slow_payload reuseCases_switch rfl rfl (logicalEntry_exec primitives)
  have hone : ∀ {rt : RuntimeModel} {state : rt.State} {values : List rt.Value},
      EvalArgs rt state [.fvar yId] values → ∃ value, values = [value] ∧
        rt.read state yId = some value := by
    intro rt state values h
    cases h with
    | cons hfirst hnil =>
      cases hnil
      cases hfirst with
      | fvar hread => exact ⟨_, rfl, hread⟩
  obtain ⟨value, rfl, hread⟩ := hone hevals
  have hread' : logicalEntry.read yId = some value := hread
  have hy : logicalEntry.read yId = some (.heap 1) := rfl
  rw [hy] at hread'
  cases hread'
  have husize' : usizeFields.length = 0 := husize
  have hscalar' : scalarBytes.length = 0 := hscalar
  match usizeFields, scalarBytes, husize', hscalar', hpayload with
  | [], [], _, _, hpayload => exact ⟨stored, allocated, halloc, hheader, hpayload⟩
  | _ :: _, _, husize', _, _ => simp at husize'
  | [], _ :: _, _, hscalar', _ => simp at hscalar'

/-- The constructor `C` of index 0 with one object field, the layout of `oldCell`. -/
def oldCtor : CtorInfo := CertiLeanTest.Ownership.ctorInfo `C 0 1

/-- The checker's state before `reuseCases`: the token `t` of the flag `f`, with origin `x` and
size 1, the owned `y`, and `x`, whose constructor `C` is known. -/
def reuseChecked : Source.Ownership.State :=
  [(tId, { kind := .token (some fId) xId 1 }), (fId, { kind := .flag }),
    (yId, { kind := .owned 1, definite := true }),
    (xId, { kind := .owned 0, definite := true, ctor? := some oldCtor })]

/-- The checker's context: the join point `r` in search mode. -/
def reuseCtx : Ctx :=
  { program := { decls := [], prims := [] }, witness := {}, entries := [],
    joins := [(rId, { params := rDecl.params.toList, domain := [], entry := [] })],
    search := true }

/-- The checker accepts the reuse switch `reuseCases` at `reuseChecked`. -/
theorem reuseChecked_accepts : ∃ out, reuseSwitch reuseCtx reuseChecked 8 reuseCases = .ok out := by
  have h : (reuseSwitch reuseCtx reuseChecked 8 reuseCases).toBool = true := by decide +kernel
  cases hrun : reuseSwitch reuseCtx reuseChecked 8 reuseCases with
  | error _ => rw [hrun] at h; cases h
  | ok out => exact ⟨out, rfl⟩

/-- `Values` for `reuseChecked` on `logicalEntry` and `countedEntry`: the one claim with content
is that `x` points to a cell with the layout of `C`, cell 0 holding `oldCell`. -/
theorem reuseChecked_values {byteOrder : ByteOrder} :
    Values byteOrder reuseChecked logicalEntry countedEntry := by
  intro entry hmem value hread
  simp only [reuseChecked, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact ⟨by simp, by simp, by simp, by simp⟩
  · exact ⟨by simp, by simp, by simp, by simp⟩
  · exact ⟨by simp, by simp, by simp, by simp⟩
  · have hx : logicalEntry.read xId = some (.heap 0) := rfl
    rw [hx] at hread
    cases hread
    refine ⟨by simp, by simp, fun info hinfo _ => ?_, by simp⟩
    cases hinfo
    refine ⟨0, rfl, by decide, fun object hobject => ?_⟩
    have hcell : countedEntry.heap 0 = some oldCell := rfl
    rw [hcell] at hobject
    cases hobject
    exact ⟨rfl, [.tagged 0], [], [], rfl, rfl, rfl, rfl⟩

/-- `Exec.reuseSwitch_related` on `countedEntry_exec` and `logicalEntry_exec`, from the checker's
acceptance `reuseChecked_accepts`: at the entry of `r` the two states are related outside `dead`
with cell 0 renamed to the allocation at 2. -/
theorem entry_reuseSwitch_related (primitives logicalPrimitives : Runtime.Primitives) :
    ∃ (stored stored' : Runtime.State) (allocated : HeapObject) (decl : FunDecl .impure)
      (r : Param .impure),
      CellStores 0 countedEntry stored ∧ Allocation dead logicalEntry stored' allocated ∧
      joins rId = some decl ∧ decl.params.toList = [r] ∧
      Exec (Runtime.model primitives) joins (stored.write r.fvarId (.heap 0)) decl.value
        (.unreachable (countedStored.write pId (.heap 0))) ∧
      Exec (logicalModel logicalPrimitives) joins (stored'.write r.fvarId (.heap 2)) decl.value
        (.unreachable (logicalStored.write pId (.heap 2))) ∧
      RelRenamedOutside (reuseRename 0 2) dead (stored'.write r.fvarId (.heap 2))
        (stored.write r.fvarId (.heap 0)) := by
  obtain ⟨out, hcheck⟩ := reuseChecked_accepts
  exact Exec.reuseSwitch_related (byteOrder := .little) (object := oldCell) hcheck
    reuseChecked_values entry_relOutside entry_belowNext rfl rfl rfl reuseCases_switch rfl rfl
    rfl rfl ⟨rfl, rfl⟩ rfl (by simp [dead, allocDecl])
    (by
      intro y hy
      simp only [List.mem_singleton, Arg.fvar.injEq] at hy
      subst hy
      simp [dead, tId, fId, aId, yId, uniqFVarId])
    rfl (countedEntry_exec primitives) (logicalEntry_exec logicalPrimitives)

/-- `Exec.reuseSwitch_fast_cell_of_eval` at `countedEntry`, with no run of the switch: the stores
leave cell 0 with the tag `1` and the field `.heap 1`, and the switch runs to `⊥`. -/
theorem entry_reuseSwitch_fast_cell_of_eval (primitives : Runtime.Primitives) :
    ∃ stored : Runtime.State, CellStores 0 countedEntry stored ∧
      stored.heap 0 = some ⟨{ oldCell.header with tag := 1 }, .constructor [.heap 1] [] []⟩ ∧
      Exec (Runtime.model primitives) joins countedEntry (.cases reuseCases)
        (.unreachable (stored.write pId (.heap 0))) := by
  obtain ⟨stored, fields, hstores, hcell, hlength, hfields, hrun⟩ :=
    Exec.reuseSwitch_fast_cell_of_eval (primitives := primitives) (joins := joins)
      (state := countedEntry) (cell := 0) (header := oldCell.header)
      (objectFields := [.tagged 0]) (usizeFields := []) (scalarBytes := []) reuseCases_switch
      (by decide) rfl rfl rfl (by
        intro store hstore
        simp only [List.mem_singleton] at hstore
        subst hstore
        exact ⟨by decide, .heap 1, .fvar rfl, trivial⟩)
  refine ⟨stored, hstores, ?_, hrun (decl := rDecl) rfl rfl .unreachable⟩
  rcases hfields 0 with ⟨arg, value, hlookup, hvalue, hfield⟩ | ⟨hlookup, -⟩
  · cases hlookup
    cases hvalue with
    | fvar hread =>
      have hread' : countedEntry.read yId = some value := hread
      have hy : countedEntry.read yId = some (.heap 1) := rfl
      rw [hy] at hread'
      cases hread'
      match fields, hlength, hfield, hcell with
      | [_], _, hfield, hcell =>
        cases hfield
        exact hcell
      | [], hlength, _, _ => simp at hlength
      | _ :: _ :: _, hlength, _, _ => simp at hlength
  · cases hlookup

/-- `Exec.reuseSwitch_related_of_logical` on `logicalEntry_exec`, with no counted run, from the
checker's acceptance `reuseChecked_accepts`: at the entry of `r` the two states are related
outside `dead` with cell 0 renamed to the allocation at 2, and the counted run of the switch from
`countedEntry` reaches `⊥`. -/
theorem entry_reuseSwitch_related_of_logical (primitives logicalPrimitives : Runtime.Primitives) :
    ∃ (stored stored' : Runtime.State) (allocated : HeapObject) (decl : FunDecl .impure)
      (r : Param .impure),
      CellStores 0 countedEntry stored ∧ Allocation dead logicalEntry stored' allocated ∧
      joins rId = some decl ∧ decl.params.toList = [r] ∧
      RelRenamedOutside (reuseRename 0 2) dead (stored'.write r.fvarId (.heap 2))
        (stored.write r.fvarId (.heap 0)) ∧
      Exec (Runtime.model primitives) joins countedEntry (.cases reuseCases)
        (.unreachable (stored.write r.fvarId (.heap 0))) := by
  obtain ⟨out, hcheck⟩ := reuseChecked_accepts
  obtain ⟨stored, stored', allocated, decl, r, hstores, halloc, hjoin, hparams, -, hrel, hrun,
      -⟩ :=
    Exec.reuseSwitch_related_of_logical (byteOrder := .little) (object := oldCell)
      (primitives := primitives) hcheck reuseChecked_values entry_relOutside entry_belowNext
      rfl rfl rfl reuseCases_switch rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl (by simp [dead, allocDecl])
      (by
        intro y hy
        simp only [List.mem_singleton, Arg.fvar.injEq] at hy
        subst hy
        simp [dead, tId, fId, aId, yId, uniqFVarId])
      rfl
      (by
        intro store hstore
        simp only [List.mem_singleton] at hstore
        subst hstore
        exact ⟨.heap 1, .fvar rfl, trivial⟩)
      (logicalEntry_exec logicalPrimitives)
  have hdecl : decl = rDecl := Option.some.inj (hjoin.symm.trans rfl)
  subst hdecl
  exact ⟨stored, stored', allocated, rDecl, r, hstores, halloc, hjoin, hparams, hrel,
    hrun .unreachable⟩

/-- The checker accepts `del t; unreachable` at `reuseChecked`: `t` holds a token. -/
theorem reuseChecked_delete_accepts :
    ∃ out, checkCodeWithFuel 8 reuseCtx reuseChecked (.del tId (.unreach (.const `obj []))) =
      .ok out := by
  have h : (checkCodeWithFuel 8 reuseCtx reuseChecked
      (.del tId (.unreach (.const `obj [])))).toBool = true := by decide +kernel
  cases hrun : checkCodeWithFuel 8 reuseCtx reuseChecked (.del tId (.unreach (.const `obj [])))
    with
  | error _ => rw [hrun] at h; cases h
  | ok out => exact ⟨out, rfl⟩

/-- `DeleteLive t` at `countedEntry`: `t` names `oldCell` at 0, a constructor with count 1. -/
theorem countedEntry_deleteLive : DeleteLive tId countedEntry := by
  intro address object hread hlookup
  have ht : countedEntry.read tId = some (.heap 0) := rfl
  rw [ht] at hread
  cases hread
  have hcell : countedEntry.heap 0 = some oldCell := rfl
  rw [hcell] at hlookup
  cases hlookup
  exact ⟨nofun, [.tagged 0], [], [], rfl⟩

/-- `Exec.delete_checked` on `del t; unreachable` from `countedEntry` and `logicalEntry`, from the
checker's acceptance `reuseChecked_delete_accepts`: the counted run erases cell 0, and `Values` of
the checker state with `t` owned and `RelOutside dead` hold after it. -/
theorem entry_delete_checked (primitives logicalPrimitives : Runtime.Primitives) :
    ∃ (var : Var) (counted' : Runtime.State),
      Source.Ownership.State.get? reuseChecked tId = some var ∧
      Values .little (Source.Ownership.State.set reuseChecked tId { var with kind := .owned 0 })
        logicalEntry counted' ∧
      RelOutside dead logicalEntry counted' ∧
      Exec (Runtime.model primitives.withConcreteReferenceEffects) joins counted'
        (.unreach (.const `obj [])) (.unreachable (countedEntry.eraseObject 0)) := by
  obtain ⟨out, hcheck⟩ := reuseChecked_delete_accepts
  obtain ⟨var, counted', hget, -, hvalues, hrel, hrun, -⟩ :=
    Exec.delete_checked (logicalPrimitives := logicalPrimitives) (logicalJoins := joins)
      (logicalResult := .unreachable logicalEntry) hcheck reuseChecked_values entry_relOutside
      countedEntry_deleteLive
      (Exec.delete (rt := Runtime.model primitives.withConcreteReferenceEffects)
        (value := Runtime.Value.heap 0) rfl (DeleteObject.heap (object := oldCell) rfl)
        .unreachable)
      (Exec.delete (rt := logicalModel logicalPrimitives) (value := Runtime.Value.erased) rfl rfl
        .unreachable)
  exact ⟨var, counted', hget, hvalues, hrel, hrun⟩

end CertiLeanTest.Ownership.ReuseCheck

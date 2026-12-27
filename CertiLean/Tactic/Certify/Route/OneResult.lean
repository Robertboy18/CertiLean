/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Chosen
public import CertiLean.Contract.Exact.Array
public import CertiLean.Tactic.Certify.Route.Externs
public import CertiLean.Tactic.Certify.Route.Selected

/-!
# The contracts of the counted route, each once

A claim over the tables of standard externs has the contracts of all of them as its premise (`routeTableEntries`). A
claim can also ask for the contracts of the registry, of the arrays and of the arithmetic. Some lists repeat a contract
of another one. For a runtime with one result per call that meets them all (`ContractLayer.oneResult_chosen`,
`EndToEnd.RouteRuntime.chosen`) no C function may have two contracts:

* `tableContracts`: the contracts of the tables and of the `Int` arithmetic, each once.
* `tableContracts_distinct`: they are about distinct C functions.
* `mem_tableContracts`: every contract of these lists is among them.
* `tableContracts_single`: each has one part, or one outcome for each call.
* `routeContracts`: the contracts of the registry, of the arrays, of the `Nat` arithmetic and of the initializers of
  constants.
* `runtimeContracts`: the contracts of the tables, and those of `routeContracts` whose C functions no table has,
  with the same facts (`runtimeContracts_distinct`, `runtimeContracts_single`).
* `routeContracts_of_runtimeContracts`: a runtime that meets them meets `routeContracts`. The functions that write
  into an array are in both: the rule of the route has an array with one reference, and the rule of the table any
  array (`ContractLayer.IncludesOf.narrower`).

They are the contracts without answers of the system and without changes of other threads (`ForeignAnswers.none`): each
answer, and each choice of changes, is a further result of the same call.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Source.Model (CallFamily ScalarOp ByteArrayOp FloatOp)
open CertiLean.Tactic.Certify.ArrayCall (arrayEntries)

/-- What a table adds to the list without repetitions. The reads of byte arrays are in the table of the writes too,
and with them the size of a float array; the numbers start with the `Int` arithmetic, which `Int.divExact` has; and
`Float.toModel` and `Float.ofModel` are the C functions of `Float.toBits` and `Float.ofBits`. -/
def tableContracts.added : CallFamily → List Contract.Entry
  | .fixed .bytes => []
  | .fixed .floats => [Contract.floatArraySizeEntry, Contract.floatArrayFgetEntry, Contract.floatArrayUgetEntry]
  | .fixed .numbers => ((routeTable (.fixed .numbers)).entries .none).drop Contract.IntArith.family.entries.length
  | .fixed .scalars =>
    [Contract.ScalarExport.entry .floatToBits, Contract.ScalarExport.entry .floatOfBits,
      Contract.ScalarExport.entry .floatIsNaN, Contract.ScalarExport.entry .floatIsFinite,
      Contract.ScalarExport.entry .floatIsInf, Contract.ScalarExport.entry .float32ToBits,
      Contract.ScalarExport.entry .float32OfBits, Contract.ScalarExport.entry .float32IsNaN,
      Contract.ScalarExport.entry .float32IsFinite, Contract.ScalarExport.entry .float32IsInf]
  | kind => (routeTable kind).entries .none

/-- The contracts of the tables, each once. -/
def tableContracts : List Contract.Entry :=
  Contract.NatCall.family.entries ++ (Contract.NatDivExact.family.entries ++
    (Contract.IntDivExact.callEntries ++ (Contract.NatAbs.family.entries ++
      (Contract.arrayWriteEntries ++ (Contract.objectUnboxEntries ++ CallFamily.kinds.flatMap tableContracts.added)))))

/-- They are of distinct C functions. -/
theorem tableContracts_distinct : (tableContracts.map Contract.Entry.external).Nodup := by
  decide +kernel

/-- Every contract of the tables is among them, and so is every contract of the `Int` arithmetic. So two contracts of
one C function are the same contract. -/
theorem mem_tableContracts {e : Contract.Entry}
    (member : e ∈ routeTableEntries .none ++ Contract.IntArith.family.entries) : e ∈ tableContracts := by
  have int {e : Contract.Entry} (found : e ∈ Contract.IntArith.family.entries) : e ∈ tableContracts :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (Contract.IntDivExact.callEntries_eq ▸ List.mem_append_left _ found)))
  have table (kind : CallFamily) {e : Contract.Entry} (found : e ∈ tableContracts.added kind) : e ∈ tableContracts :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨kind, kind.mem_kinds, found⟩))))))
  have other {kind : CallFamily} {e : Contract.Entry} (found : e ∈ (routeTable kind).entries .none)
      (same : tableContracts.added kind = (routeTable kind).entries .none) : e ∈ tableContracts :=
    table kind (by rw [same]; exact found)
  rcases List.mem_append.mp member with member | found
  · simp only [routeTableEntries, List.mem_append, List.mem_flatMap] at member
    rcases member with found | found | found | found | found | found | ⟨kind, -, found⟩
    · exact List.mem_append_left _ found
    · exact List.mem_append_right _ (List.mem_append_left _ found)
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ found))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ found)))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _ found))))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ found)))))
    · cases kind with
      | foreign op => exact other found rfl
      | fixed kind =>
        cases kind with
        | bytes =>
          change e ∈ ByteArrayOp.all.map Tactic.Certify.ByteArrayCall.entry at found
          obtain ⟨op, -, rfl⟩ := List.mem_map.mp found
          exact table (.fixed .writes) (Tactic.Certify.ByteWrite.entry_mem (.read op))
        | floats =>
          change e ∈ FloatOp.all.map Tactic.Certify.FloatCall.entry at found
          obtain ⟨op, -, rfl⟩ := List.mem_map.mp found
          cases op with
          | usize => exact table (.fixed .writes) (Tactic.Certify.ByteWrite.entry_mem (.read .usize))
          | size => exact table (.fixed .floats) (.head _)
          | get => exact table (.fixed .floats) (.tail _ (.head _))
          | uget => exact table (.fixed .floats) (.tail _ (.tail _ (.head _)))
        | numbers =>
          change e ∈ Tactic.Certify.Number.contracts at found
          unfold Tactic.Certify.Number.contracts at found
          rcases List.mem_append.mp found with found | found
          · exact int found
          · refine table (.fixed .numbers) ?_
            show e ∈ Tactic.Certify.Number.contracts.drop Contract.IntArith.family.entries.length
            unfold Tactic.Certify.Number.contracts
            rw [List.drop_left]
            exact found
        | scalars =>
          change e ∈ ScalarOp.all.map Contract.ScalarExport.entry at found
          obtain ⟨op, -, rfl⟩ := List.mem_map.mp found
          refine table (.fixed .scalars) ?_
          cases op with
          | floatToBits | floatToModel => exact .head _
          | floatOfBits | floatOfModel => exact .tail _ (.head _)
          | floatIsNaN => exact .tail _ (.tail _ (.head _))
          | floatIsFinite => exact .tail _ (.tail _ (.tail _ (.head _)))
          | floatIsInf => exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
          | float32ToBits | float32ToModel => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
          | float32OfBits | float32OfModel =>
            exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
          | float32IsNaN => exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
          | float32IsFinite =>
            exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
          | float32IsInf =>
            exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
        | _ => exact other found rfl
  · exact int found

/-- A list of contracts with the default parts. -/
private theorem parts_whole {entries : List Contract.Entry} {ghost : MpzGhost}
    (same : entries.map Contract.Entry.parts = List.replicate entries.length (· = .all)) {e : Contract.Entry}
    (member : e ∈ entries) : e.Single ghost :=
  .inl (List.eq_of_mem_replicate (same ▸ List.mem_map_of_mem member))

/-- Each of them has one part, or one outcome for each call. -/
theorem tableContracts_single (ghost : MpzGhost) ⦃e : Contract.Entry⦄ (member : e ∈ tableContracts) :
    e.Single ghost := by
  simp only [tableContracts, List.mem_append, List.mem_flatMap] at member
  rcases member with found | found | found | found | found | found | ⟨kind, -, found⟩
  · exact parts_whole rfl found
  · exact parts_whole rfl found
  · exact parts_whole rfl found
  · exact parts_whole rfl found
  · exact parts_whole rfl found
  · exact parts_whole rfl found
  · cases kind with
    | foreign op =>
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp found
      refine .inr fun _ _ _ _ _ _ first _ => ?_
      obtain ⟨_, _, none, _⟩ := CallFamily.rule_of_besideEntry (kind := .foreign op) (fun _ => id) first
      exact none.elim
    | fixed kind =>
      cases kind with
      | refs =>
        obtain ⟨op, -, rfl⟩ := List.mem_map.mp found
        exact .inr fun _ _ _ _ _ _ first second => Contract.RefCell.det op ghost
          (CallFamily.rule_of_besideEntry (kind := .fixed .refs) (fun _ => id) first)
          (CallFamily.rule_of_besideEntry (kind := .fixed .refs) (fun _ => id) second)
      | promises =>
        obtain ⟨op, -, rfl⟩ := List.mem_map.mp found
        exact .inr fun _ _ _ _ _ _ first second => Contract.PromiseCall.det op ghost
          (CallFamily.rule_of_besideEntry (kind := .fixed .promises) (fun _ => id) first)
          (CallFamily.rule_of_besideEntry (kind := .fixed .promises) (fun _ => id) second)
      | waits =>
        obtain ⟨op, -, rfl⟩ := List.mem_map.mp found
        exact .inr fun _ _ _ _ _ _ first second => Contract.WaitCall.det op ghost
          (CallFamily.rule_of_besideEntry (kind := .fixed .waits) (fun _ => id) first)
          (CallFamily.rule_of_besideEntry (kind := .fixed .waits) (fun _ => id) second)
      | _ => exact parts_whole rfl found

/-! ## With the contracts of the registry, of the arrays, of the `Nat` arithmetic and of initializers -/

/-- **A narrower contract**: a runtime that meets an exact contract meets every contract of the same C function whose
rule admits only calls of this one. -/
theorem ContractLayer.IncludesOf.narrower {entries : List Contract.Entry} {runtime : Runtime.Interface}
    {ghost : MpzGhost} (includes : ContractLayer.IncludesOf entries runtime ghost)
    {narrow wide : Contract.Entry} [wide.Exact] (member : wide ∈ entries) (same : narrow.external = wide.external)
    (sub : ∀ {arguments : List Value} {memory finalMemory : Memory.State} {result : Value},
      narrow.rule ghost arguments memory result finalMemory →
        wide.rule ghost arguments memory result finalMemory) :
    ContractLayer.IncludesOf [narrow] runtime ghost :=
  .of_calls fun found _ _ _ _ rule => by
    obtain rfl := List.mem_singleton.mp found
    exact same ▸ includes.exact member (sub rule)

/-- The contracts of the counted route besides those of the tables of standard externs and of the `Int` arithmetic:
those of the registry, of the arrays, of the `Nat` arithmetic and of the initializers of constants. -/
def routeContracts : List Contract.Entry :=
  Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries ++ EndToEnd.Closing.initializerContracts

/-- They are about distinct C functions. -/
theorem routeContracts_distinct : (routeContracts.map Contract.Entry.external).Nodup := by
  decide +kernel

/-- So a contract of the route is determined by its C function. -/
theorem routeContracts_unique {e e' : Contract.Entry} (here : e ∈ routeContracts) (there : e' ∈ routeContracts)
    (same : e.external = e'.external) : e = e' := by
  have pairs := (List.pairwise_map.mp routeContracts_distinct).imp
    (S := fun e e' => Contract.Entry.external e = Contract.Entry.external e' → e = e')
    fun ne same => absurd same ne
  exact pairs.forall_of_forall_of_flip (fun _ _ _ => rfl) (pairs.imp fun same eq => (same eq.symm).symm) here there
    same

/-- The contracts of the tables, and those of the route whose C functions no table has. -/
def runtimeContracts : List Contract.Entry :=
  tableContracts ++ routeContracts.filter fun e => e.external ∉ tableContracts.map Contract.Entry.external

/-- They are about distinct C functions. -/
theorem runtimeContracts_distinct : (runtimeContracts.map Contract.Entry.external).Nodup := by
  rw [runtimeContracts, List.map_append, List.nodup_append]
  refine ⟨tableContracts_distinct, routeContracts_distinct.sublist (List.filter_sublist.map _), ?_⟩
  rintro external table _ own rfl
  obtain ⟨e, found, rfl⟩ := List.mem_map.mp own
  exact of_decide_eq_true (List.mem_filter.mp found).2 table

/-- The contract of the route for a function that writes into an array: its rule has an array with one reference, and
that of the table any array. -/
theorem routeContracts_narrower {e wide : Contract.Entry} {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf Contract.arrayWriteEntries runtime ghost) (member : e ∈ routeContracts)
    (found : wide ∈ Contract.arrayWriteEntries) (same : e.external = wide.external) :
    ContractLayer.IncludesOf [e] runtime ghost := by
  have array {narrow : Contract.Entry} (listed : narrow ∈ arrayEntries) (eq : wide.external = narrow.external) :
      e = narrow :=
    routeContracts_unique member
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ listed))) (same.trans eq)
  have mem := found
  simp only [Contract.arrayWriteEntries, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl := array (narrow := Contract.arrayPushEntry) (by simp [arrayEntries]) rfl
    exact includes.narrower found rfl .inl
  · obtain rfl := array (narrow := Contract.arraySetEntry) (by simp [arrayEntries]) rfl
    exact includes.narrower found rfl fun rule => .inl rule.releases
  · obtain rfl := array (narrow := Contract.arrayUsetEntry) (by simp [arrayEntries]) rfl
    exact includes.narrower found rfl fun rule => .inl rule.releases
  · obtain rfl := array (narrow := Contract.arrayPopEntry) (by simp [arrayEntries]) rfl
    exact includes.narrower found rfl fun rule => .inl rule.releases
  · obtain rfl := array (narrow := Contract.arraySwapEntry) (by simp [arrayEntries]) rfl
    exact includes.narrower found rfl .inl
  · obtain rfl := array (narrow := Contract.arraySwapIfInBoundsEntry) (by simp [arrayEntries]) rfl
    exact includes.narrower found rfl .inl

/-- Only the contracts of the writes into arrays share a C function with the tables. -/
theorem routeContracts_shared : ∀ external ∈ routeContracts.map Contract.Entry.external,
    external ∈ tableContracts.map Contract.Entry.external →
      external ∈ Contract.arrayWriteEntries.map Contract.Entry.external := by
  decide +kernel

/-- **A runtime that meets these contracts meets all contracts of the route.** -/
theorem routeContracts_of_runtimeContracts {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf runtimeContracts runtime ghost) :
    ContractLayer.IncludesOf routeContracts runtime ghost := by
  refine .of_each fun e member => ?_
  by_cases table : e.external ∈ tableContracts.map Contract.Entry.external
  · obtain ⟨wide, found, same⟩ := List.mem_map.mp (routeContracts_shared _ (List.mem_map_of_mem member) table)
    refine routeContracts_narrower (includes.mono fun _ listed => ?_) member found same.symm
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ listed)))))
  · exact includes.mono fun _ listed => by
      obtain rfl := List.mem_singleton.mp listed
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨member, decide_eq_true table⟩)

/-- Each contract of the route has one part. -/
theorem routeContracts_whole {e : Contract.Entry} (member : e ∈ routeContracts) : e.parts = (· = .all) := by
  have same : routeContracts.map Contract.Entry.parts = List.replicate routeContracts.length (· = .all) := rfl
  exact List.eq_of_mem_replicate (same ▸ List.mem_map_of_mem member)

/-- Each of them has one part, or one outcome for each call. -/
theorem runtimeContracts_single (ghost : MpzGhost) ⦃e : Contract.Entry⦄ (member : e ∈ runtimeContracts) :
    e.Single ghost := by
  rcases List.mem_append.mp member with found | found
  · exact tableContracts_single ghost found
  · exact .inl (routeContracts_whole (List.mem_filter.mp found).1)

end CertiLean.CompCert.V318.Concrete.Runtime

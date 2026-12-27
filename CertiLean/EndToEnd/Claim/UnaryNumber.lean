/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Claim.Conversion
public import CertiLean.EndToEnd.Claim.IntegerHeader
public import CertiLean.Contract.Rows.Inline.NumberCalls
public import CertiLean.Contract.Rows.Inline.ColdTests

/-!
# Predecessor, sign test and absolute value

The predecessor reuses header subtraction. The sign test compares a scalar to zero or
uses the big integer contract. Absolute value may increment
and then release a heap integer. Its count can enter the sticky range, so the
proof tracks the resulting memory without assuming restoration of the old count.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open CertiLean.Source.Claim CertiLean.EndToEnd
open CertiLean.Runtime.RcModel
open Numbers

/-- Discharge the finite runtime checks on a header without composite reads. -/
private theorem scalarClosed (c : Code) (fields : c.fields = []) (sizes : c.sizes = [])
    (names : (c.definitions.map Prod.fst).Nodup := by decide +kernel)
    (calls : c.checked = true := by decide +kernel)
    (distinct : (c.contracts.map Contract.Entry.external).Nodup := by decide +kernel)
    (whole : c.contracts.map Contract.Entry.parts =
      List.replicate c.contracts.length (· = .all) := by rfl)
    (apart : ∀ f ∈ c.contracts.map Contract.Entry.external, f ∉ GeneratedRuntime.functions := by
      decide +kernel) : c.Closed where
  within := ⟨names, fun _ h => h, by simp [fields], by simp [sizes]⟩
  calls := calls
  distinct := distinct
  whole := whole
  apart := apart

/-- The predecessor calls only the declared dependencies of subtraction. -/
theorem pred_closed : pred.Closed := scalarClosed pred rfl rfl

/-- Every representation of `n` gives the natural predecessor, including at zero. -/
theorem predecessor : pred.Converts nat id (output nat MpzGhost.ofExtent) Nat.pred := by
  apply pred_closed.converts
  intro n x m setting passed
  obtain ⟨v, t, keep, read, steps⟩ := pred_returned setting passed
  exact ⟨v, t, keep, read.1, steps⟩

/-- A Boolean result occupies one byte with two distinct encodings. -/
instance : Word.Faithful Bool where
  inj {a b} h := by
    change (if a then (1 : UInt8) else 0) = (if b then 1 else 0) at h
    cases a <;> cases b <;> simp_all

/-- A sign test uses the generated data layer and just `lean_int_big_nonneg`. -/
theorem nonneg_closed : intNonneg.Closed := scalarClosed intNonneg rfl rfl

/-- The result bit states the Lean sign predicate for every integer. -/
theorem nonnegative : intNonneg.Converts int id (Word.output Bool)
    (fun i => (Int.decNonneg i).decide) :=
  nonneg_closed.converts fun _ _ _ setting passed => nonneg_returned setting passed

namespace Magnitude

/-- A single retain followed by a release never frees an object. This includes
counts at either saturation threshold and persistent objects. -/
theorem retained (rc : Int32) : ∃ next, decRef (incRefN rc 1) = some next := by
  by_cases zero : rc = 0
  · subst rc
    exact ⟨0, by rw [incRefN_zero, decRef_zero]⟩
  rcases Bool.or_eq_true_iff.mp (incRefN_spec_nat rc 1) with stuck | inc
  · exact ⟨_, eq_of_beq (Bool.and_eq_true_iff.mp
      (never_freed_is_absorbing _ 1 stuck)).2⟩
  have positive : 0 < refCountNat rc := by
    have h : rc.toInt ≠ 0 := fun h => zero ((toInt_eq_iff _ _).mpr (by rw [h, Int32.toInt_zero]))
    have e := refCountNat_eq rc
    split at e <;> omega
  have add := eq_of_beq inc
  rw [USize.toNat_one] at add
  cases h : decRef (incRefN rc 1) with
  | some next => exact ⟨next, rfl⟩
  | none => have := decRef_frees_nat _ h; omega

/-- Exhibit the memory after the extra reference has been dropped. A
persistent block needs no permission to write its count field. -/
theorem afterRelease {m : Memory.State} {x : Value} (live : Numbers.Live m x) (i : Int) :
    ∃ t : Memory.State, (0 ≤ i → ∀ b, x = .pointer b Offset.zero →
      m.validBlock b ∧ ∃ rc rc' : Int32, DecRef.CountAt m b Offset.zero rc ∧
        decRef (incRefN rc 1) = some rc' ∧
        ((m.store .int32 b 0 (.int rc'.toUInt32) = some t ∧
          m.validAccess .int32 b 0 .writable = true) ∨ (rc = 0 ∧ t = m))) ∧
      ((i < 0 ∨ ∀ b, x ≠ .pointer b Offset.zero) → t = m) := by
  by_cases nonneg : 0 ≤ i
  · by_cases ptr : ∃ b, x = .pointer b Offset.zero
    · obtain ⟨b, rfl⟩ := ptr
      obtain ⟨_, valid, block, rc, same, count, writable⟩ := live b _ rfl
      cases same
      by_cases zero : rc = 0
      · subst rc
        refine ⟨m, ?_, fun _ => rfl⟩
        intro _ b eq
        cases eq
        exact ⟨valid, 0, 0, count, by rw [incRefN_zero, decRef_zero], .inr ⟨rfl, rfl⟩⟩
      obtain ⟨next, h⟩ := retained rc
      obtain ⟨t, written⟩ :=
        m.store_exists_of_validAccess .int32 _ 0 (.int next.toUInt32) (writable zero)
      refine ⟨t, ?_, ?_⟩
      · intro _ b eq
        cases eq
        exact ⟨valid, _, _, count, h, .inl ⟨written, writable zero⟩⟩
      · rintro (lt | never)
        · omega
        · exact absurd rfl (never _)
    · exact ⟨m, fun _ b h => False.elim (ptr ⟨b, h⟩), fun _ => rfl⟩
  · exact ⟨m, fun h => False.elim (nonneg h), fun _ => rfl⟩

/-- The absolute value body and its internal calls all belong to the unit. -/
theorem within : natAbs.In natAbs.standalone where
  nodup := by decide +kernel
  defines := fun _ h => h
  offsets := by simp [natAbs]
  sizes := by simp [natAbs]

/-- The absolute value is computed on every signed input. The retained positive
argument and the freshly negated negative argument both yield a readable result. -/
theorem total : natAbs.ComputesNumbers int (fun i => [i]) (output nat MpzGhost.ofExtent)
    Int.natAbs := by
  apply Code.computesNumbers within (by decide +kernel)
  intro i xs m args
  cases args with
  | @cons x _ _ _ first rest =>
    cases rest
    obtain ⟨t, count, otherwise⟩ := afterRelease first.live i
    let p := natAbs.standalone
    let g := MpzGhost.ofExtent
    have layer : ContractLayer.IncludesOf runtimeContracts (chosenBase p g) g :=
      ContractLayer.includesOf_chosen _ _ _
    have helpers : ContractLayer.IncludesOf Contract.NatAbs.family.entries (chosenBase p g) g :=
      layer.mono fun _ member => List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ member))))
    have data : DataRuntimeIncludes (chosenBase p g) p
        Program.GeneratedMainInlineHeader.identifiers.projection :=
      (DataRuntimeIncludes.dataRuntime _ _ _).lift _
    have targets := natAbs_targets within
    have run := NatAbs.natAbs_callReturn targets.slice data.isScalar data.refCount
      targets.bigTarget targets.boxTarget targets.compareSlice targets.lessTarget
      targets.incTarget targets.negTarget rfl targets.toNatTarget (Code.registry _ _) helpers
      extent.framed (fun _ keep => (first.preserved extent.framed keep).value) count otherwise
      (fun _ start _ read => targets.negSlice.returnsEval data.isScalar (Code.registry _ _)
        (IntArith.contracts _ _) extent.framed start (is := [i]) rfl fun later keep =>
        ⟨Contract.IntArith.family.admits_of_satisfiable (extent.ready later),
          by simp [read later keep]⟩)
      (fun later _ => Contract.NatAbs.family.admits_of_satisfiable (extent.ready later))
    obtain ⟨v, final, _, number, _, steps⟩ := run
    exact Returns.of_call (t := final) (v := v) number steps

end Magnitude

end CertiLean.Tactic.Header.Inline

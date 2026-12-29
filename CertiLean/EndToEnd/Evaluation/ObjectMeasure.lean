/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.TextMeasure
public import CertiLean.EndToEnd.Claim.ScalarRead
import all Init.Data.ByteArray.Basic
import all Init.Data.FloatArray.Basic

/-!
# Borrowed lengths in an emitted caller

The emitted length call is an external declaration. Its rule in the
selected runtime determines the required input representation. The array
rule reads the array header, the scalar-array rules read complete payloads,
and the string rules require the UTF-8 bytes and terminator.
-/

@[expose] public section

namespace CertiLean.EmitC.ObjectMeasure

open CompCert.V318 Concrete Concrete.Runtime
open EndToEnd Source.Claim RuntimeRefinement Contract
open Source.Model (ScalarKind CallFamily)
open Tactic.Header.Inline

/-- The supported measurement contracts. -/
inductive Kind
  | array
  | bytes
  | floats
  | text (op : TextMeasure.Kind)

/-- Pointer arrays need only their source count. Elements and their
universe do not affect the contract. -/
abbrev Kind.Source : Kind → Type
  | .array => Nat
  | .bytes => ByteArray
  | .floats => FloatArray
  | .text _ => String

/-- The source count of the input, independent of the target heap. -/
def Kind.count : (k : Kind) → k.Source → Nat
  | .array, n => n
  | .bytes, a => a.size
  | .floats, a => a.size
  | .text op, s => op.read s

/-- The exact external function that must occur in the emitted program. -/
def Kind.entry : Kind → Entry
  | .array => arraySizeEntry
  | .bytes => byteArraySizeEntry
  | .floats => floatArraySizeEntry
  | .text op => op.entry

/-- Every supported result is boxed. Array allocation sizes must also
fit the LP64 object layout, including the object header and element stride. -/
def Kind.Fits : (k : Kind) → k.Source → Prop
  | .array, n => arrayDataOffset + 8 * n < UInt64.size
  | .bytes, a => a.size < ScalarKind.byte.capacityLimit
  | .floats, a => a.size < ScalarKind.float.capacityLimit
  | .text op, s => TextTest.Fits s ∧ op.read s < Source.Model.bound

/-- All live objects admitted by the measure contract. No ownership
or separation from the remaining arguments is required. -/
def Kind.Holds : (k : Kind) → k.Source → Memory.State → Block → Prop
  | .array, n, m, b => m.validBlock b ∧ ∃ capacity, ArrayFields m b n capacity
  | .bytes, a, m, b => m.validBlock b ∧
    ScalarKind.byte.rep.holds m (ScalarRead.bytes a) (.pointer b .zero)
  | .floats, a, m, b => m.validBlock b ∧
    ScalarKind.float.rep.holds m (ScalarRead.floats a) (.pointer b .zero)
  | .text _, s, m, b => TextTest.Holds m s b

variable {k : Kind} {a : k.Source} {m t : Memory.State} {b : Block}

/-- A count satisfying the contract fits in a tagged object word. -/
theorem small (h : k.Fits a) : k.count a < Source.Model.bound := by
  cases k with
  | array =>
    have bound (n : Nat) (fit : 24 + 8 * n < 2 ^ 64) : n < 2 ^ 63 := by omega
    exact bound a h
  | bytes => exact (ScalarKind.capacity_fits (kind := .byte) h).1
  | floats => exact (ScalarKind.capacity_fits (kind := .float) h).1
  | text op => exact h.2

/-- The array of bits in the scalar representation has one entry per
floating-point element, including NaN values. -/
private theorem floats_size (a : FloatArray) : (ScalarRead.floats a).length = a.size := by
  rw [ScalarRead.floats, ScalarKind.payload, ScalarKind.elements_pack, List.length_map]
  rfl

/-- Realize a call of each measure on every source input in its domain. -/
theorem place (h : k.Fits a) : ∃ m b, k.Holds a m b := by
  cases k with
  | array =>
    let data := List.replicate a (Value.long 1)
    have len : data.length = a := List.length_replicate ..
    obtain ⟨_, m, _, _, _, live, fields, _⟩ := arrayLiteral_exists Memory.empty data
      (by rw [len]; exact h) (by
        intro y mem
        rw [(List.mem_replicate.mp mem).2]
        trivial)
    rw [len] at fields
    exact ⟨m, _, live, _, fields⟩
  | bytes => exact ScalarRead.realize (k := .byte) (ScalarRead.bytes a) h
  | floats =>
    exact ScalarRead.realize (k := .float) (ScalarRead.floats a) (by rw [floats_size]; exact h)
  | text op =>
    obtain ⟨m, b, _, holds⟩ := TextTest.allocate Memory.empty a h.1
    exact ⟨m, b, holds⟩

/-- Entry, a preceding getter and a local assignment all preserve the
borrowed object. -/
theorem preserved (h : k.Holds a m b) (ext : m.PreservesExistingBlocks t) :
    k.Holds a t b := by
  cases k with
  | array =>
    obtain ⟨live, cap, ⟨carrier, head⟩, len, room, le, fits⟩ := h
    have same := ext.agrees b live
    exact ⟨ext.validBlock live, cap, ⟨carrier, (same.load _ _).symm.trans head⟩,
      (same.load _ _).symm.trans len, (same.load _ _).symm.trans room, le, fits⟩
  | bytes | floats =>
    exact ⟨ext.validBlock h.1, ScalarKind.holds_agrees h.2 (ext.agrees b h.1)⟩
  | text op => exact TextTest.Holds.preserved h ext

/-- Registry membership for a scalar-array read. -/
private theorem table (p : CheckedProgram) (kind : CallFamily) {e : Entry}
    (found : e ∈ tableContracts.added kind) :
    ContractLayer.IncludesOf [e] (chosenBase p MpzGhost.ofExtent) MpzGhost.ofExtent := by
  have all : ContractLayer.IncludesOf runtimeContracts (chosenBase p MpzGhost.ofExtent)
      MpzGhost.ofExtent := ContractLayer.includesOf_chosen _ _ _
  apply all.mono
  intro c h
  obtain rfl := List.mem_singleton.mp h
  refine List.mem_append_left _ ?_
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨kind, kind.mem_kinds, found⟩))))))

/-- Apply the selected external contract with the count in its low-level
tagged encoding. The measure preserves all memory, including caller locals. -/
theorem call {p : CheckedProgram} (h : k.Holds a m b) (fits : k.Fits a) :
    DirectCall.Resume p (chosenBase p MpzGhost.ofExtent) k.entry.fundef
      [.pointer b .zero] m m (.long (taggedWord (k.count a))) := by
  have bound := small fits
  cases k with
  | array =>
    have included := TextTest.arrayContract p (e := arraySizeEntry)
      (by simp [Tactic.Certify.ArrayCall.arrayEntries])
    obtain ⟨_, c, fields⟩ := h
    exact DirectCall.external (included.exact (entry := arraySizeEntry)
      (List.mem_singleton_self _) ⟨_, a, c, rfl, fields, bound, rfl, rfl⟩)
  | bytes =>
    have included := table p (.fixed .writes) (e := byteArraySizeEntry)
      (Tactic.Certify.ByteWrite.entry_mem (.read .size))
    refine DirectCall.external (included.exact (entry := byteArraySizeEntry)
      (List.mem_singleton_self _) ?_)
    exact ⟨_, ScalarRead.bytes a, [], rfl, h.2, fun _ mem => absurd mem List.not_mem_nil,
      ite_eq_left bound, rfl⟩
  | floats =>
    have included := table p (.fixed .floats) (e := floatArraySizeEntry) (.head _)
    refine DirectCall.external (included.exact (entry := floatArraySizeEntry)
      (List.mem_singleton_self _) ?_)
    refine ⟨_, ScalarRead.floats a, [], rfl, h.2, fun _ mem => absurd mem List.not_mem_nil, ?_, rfl⟩
    change Contract.ScalarArray.size .float .boxed (ScalarRead.floats a) [] = _
    rw [Contract.ScalarArray.size, floats_size]
    exact ite_eq_left bound
  | text op => exact TextMeasure.call op h bound

end CertiLean.EmitC.ObjectMeasure

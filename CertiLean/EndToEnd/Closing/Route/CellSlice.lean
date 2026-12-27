/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellFrames

/-! # Pushing a byte or copying a slice during initialization

A skipped copy returns the original destination. A shared or growing buffer
loses one reference before the copied bytes are published at a fresh address.
An exclusive buffer with room for the result is overwritten in place.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open CertiLean.Runtime CertiLean.Source CertiLean.Source.Model
open Stored

variable {σ : Type} [Stored σ]

/-- Pushes borrow no source. A slice may borrow the destination itself
only if the caller can preserve its reference. -/
private instance editSafe (e : ByteWriteOp.Edit Address) (dst : Address)
    (kept : Prop) [Decidable kept] : Decidable (e.Safe dst kept) := by
  cases e <;> unfold ByteWriteOp.Edit.Safe <;> infer_instance

/-- An aliased borrow must survive the decrement of the owned destination.
In-place writes require distinct source and destination addresses. -/
private def writeBytes (s : σ) (dst : Address) (o : HeapObject) (c : Nat)
    (ys : List UInt8) (e : ByteWriteOp.Edit Address) : Option (σ × Value) := do
  if e.skip then return (s, .heap dst)
  let bytes := e.result ys
  if e.Safe dst False ∧ o.header.references.isExclusive = true ∧ bytes.length ≤ c then
    return (replaceAt s dst { o with payload := .scalarArray 1 bytes.length c bytes }, .heap dst)
  let cap := e.capacity c ys
  if e.Safe dst (o.header.references.decrementNonfinal.isSome = true) ∧
      (o.header.references.isExclusive = false ∨ c < bytes.length) ∧
      Claim.arrayDataOffset + cap < UInt64.size then
    let kept ← dropOne s true (.heap dst)
    return (adopt kept [] ((view kept).allocate (ByteWriteOp.buffer cap bytes)).1,
      .heap (view kept).next)
  else none

/-- The returned storage follows exactly one of the three source writes. -/
private theorem writeBytes_sound {s t : σ} {dst c : Nat} {e : ByteWriteOp.Edit Address}
    {o : HeapObject} {ys : List UInt8} {v : Value}
    (h : writeBytes s dst o c ys e = some (t, v)) :
    ByteWriteOp.Apply e (view s) dst o ys c (view t) v := by
  unfold writeBytes at h
  split at h
  · cases h
    exact .skip (by assumption)
  rename_i active
  have did := Bool.eq_false_iff.mpr active
  dsimp only at h
  split at h
  · rename_i ok
    cases h
    rw [view_replaceAt]
    refine .write did ok.1 ?_ ok.2.2
    have exclusive := ok.2.1
    unfold RefCount.isExclusive at exclusive
    split at exclusive <;> first | assumption | contradiction
  split at h <;> try contradiction
  rename_i ok
  obtain ⟨kept, lost, made⟩ := Option.bind_eq_some_iff.mp h
  cases made
  rw [view_adopt ((Local.refl ..).allocate _)]
  refine .copy did ?_ ok.2.1 ok.2.2 (dropOne_sound lost)
  cases e with
  | push => trivial
  | slice =>
    refine Or.imp_right ?_ ok.1
    intro survives last
    generalize o.header.references = r at survives last
    cases last <;> contradiction

/-- Push a byte into an existing buffer or grow it, consuming its owned reference. -/
@[no_expose] def pushByte (s : σ) (dst : Address) (b : UInt8) : Option (σ × Value) := do
  let o ← (view s).heap dst
  let .scalarArray 1 n cap ys := o.payload | none
  if o.header.other = 1 ∧ n = ys.length then
    writeBytes s dst o cap ys (.push b)
  else none

/-- The original buffer and the validated write witness this exact byte-push call. -/
theorem pushByte_sound {gives : ForeignAnswers} {p : Primitives} {s t : σ}
    {dst : Address} {b : UInt8} {v : Value}
    (h : pushByte s dst b = some (t, v)) :
    (p.withTables gives).call ``ByteArray.push [.heap dst, .scalar (.uint8 b)]
      (view s) (view t) v := by
  obtain ⟨o, held, result⟩ := Option.bind_eq_some_iff.mp h
  split at result <;> try contradiction
  rename_i n cap ys payload
  split at result <;> try contradiction
  rename_i ok
  obtain ⟨other, rfl⟩ := ok
  exact .inr ⟨.fixed .writes, ByteWriteOp.push, rfl, .push b, dst, o, ys, cap,
    rfl, rfl, held, other, payload, trivial, writeBytes_sound result⟩

/-- Read both byte arrays and the precision flag before running a copy.
The positions and length must have tagged natural-number representations. -/
@[no_expose] def copySlice (s : σ) (src i dst j n : Nat) (flag : UInt8) : Option (σ × Value) := do
  let fromBuffer ← (view s).heap src
  let .scalarArray 1 m _ xs := fromBuffer.payload | none
  let toBuffer ← (view s).heap dst
  let .scalarArray 1 k cap ys := toBuffer.payload | none
  let precise := flag == 1
  if flag = precise.toUInt8 ∧ toBuffer.header.other = 1 ∧
      m = xs.length ∧ k = ys.length ∧ i < bound ∧ j < bound ∧ n < bound then
    writeBytes s dst toBuffer cap ys (.slice src xs i j n precise)
  else none

/-- A checked copy is a call of the byte-write row with its original arguments. -/
theorem copySlice_sound {gives : ForeignAnswers} {p : Primitives} {s t : σ}
    {src i dst j n : Nat} {flag : UInt8} {v : Value}
    (h : copySlice s src i dst j n flag = some (t, v)) :
    (p.withTables gives).call ``ByteArray.copySlice
      [.heap src, .tagged i, .heap dst, .tagged j, .tagged n, .scalar (.uint8 flag)]
      (view s) (view t) v := by
  obtain ⟨a, read, rest⟩ := Option.bind_eq_some_iff.mp h
  split at rest <;> try contradiction
  rename_i m c xs first
  obtain ⟨o, held, result⟩ := Option.bind_eq_some_iff.mp rest
  split at result <;> try contradiction
  rename_i k cap ys second
  dsimp only at result
  split at result <;> try contradiction
  rename_i ok
  obtain ⟨same, other, rfl, rfl, small⟩ := ok
  refine .inr ⟨.fixed .writes, ByteWriteOp.copySlice, rfl,
    .slice src xs i j n (flag == 1), dst, o, ys, cap, rfl, ?_, held, other, second,
    ⟨⟨a, c, read, first⟩, small⟩, writeBytes_sound result⟩
  exact congrArg (fun w => [Value.heap src, .tagged i, .heap dst, .tagged j, .tagged n,
    .scalar (.uint8 w)]) same

end CertiLean.EndToEnd.CellReplay

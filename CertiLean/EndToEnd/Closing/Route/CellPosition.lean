/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellHeap
public import CertiLean.EndToEnd.Closing.Route.CellText

/-! # UTF-8 positions in cached initializers

Validate the stored bytes, bounds and positions before evaluating a read
or a slice. Reads are pure and extraction allocates one fresh string.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.Runtime CertiLean.Source CertiLean.Source.Model

/-- A character read uses a proof of decodability at the supplied byte.
A byte read needs an in-range index, and advancing needs a nonterminal
UTF-8 boundary. The result must fit its C representation. -/
private def readAt (f : Name) (text : String) (i : Nat) : Option Value :=
  if i < bound then
    let raw : String.Pos.Raw := ⟨i⟩
    if f = ``String.decodeChar then
      if valid : (text.toByteArray.utf8DecodeChar? i).isSome then
        some (.scalar (.uint32 (text.decodeChar i valid).val))
      else none
    else if f = ``String.getUTF8Byte ∨ f = ``String.Internal.getUTF8Byte then
      if before : raw < text.rawEndPos then
        some (.scalar (.uint8 (text.getUTF8Byte raw before)))
      else none
    else if f = ``String.Pos.next then
      if valid : raw.IsValid text then
        let pos := text.pos raw valid
        if ne : pos ≠ text.endPos then
          let n := (pos.next ne).offset.byteIdx
          if n < bound then some (.tagged n) else none
        else none
      else none
    else none
  else none

/-- The stored bytes witness each checked read in the array runtime table. -/
private theorem readAt_sound {gives : ForeignAnswers} {p : Primitives} {s : State}
    {a : Address} {o : HeapObject} {text : String} {cap i : Nat} {f : Name} {v : Value}
    (arg : Value) (seen : readText s a = some (o, text, cap)) (h : readAt f text i = some v) :
    (p.withTables gives).call f [.heap a, .tagged i, arg] s s v := by
  obtain ⟨read, data, _, _⟩ := readText_sound seen
  unfold readAt at h
  split at h <;> try contradiction
  rename_i small
  dsimp only at h
  split at h
  · subst f
    split at h <;> try contradiction
    rename_i valid
    cases h
    exact .inl (.inl (.inl (.inr ⟨ArrayOp.decodeChar, rfl,
      a, o, _, cap, _, _, text, i, arg, rfl, read, data, rfl, small, valid, rfl, rfl⟩)))
  · split at h
    · rename_i name
      split at h <;> try contradiction
      rename_i before
      cases h
      have step : ArrayOp.Step .utf8Byte [.heap a, .tagged i, arg] s s _ :=
        ⟨a, o, _, cap, _, _, text, i, arg, rfl, read, data, rfl, small, before, rfl, rfl⟩
      rcases name with rfl | rfl
      · exact .inl (.inl (.inl (.inr ⟨ArrayOp.utf8Byte, rfl, step⟩)))
      · exact .inl (.inl (.inl (.inr ⟨ArrayOp.internalByte, rfl, step⟩)))
    · split at h <;> try contradiction
      subst f
      split at h <;> try contradiction
      rename_i valid
      split at h <;> try contradiction
      rename_i ne
      split at h <;> try contradiction
      rename_i fits
      cases h
      exact .inl (.inl (.inl (.inr ⟨ArrayOp.posNext, rfl,
        a, o, _, cap, _, _, text, i, arg, rfl, read, data, rfl,
        text.pos _ valid, ne, rfl, fits, rfl, rfl⟩)))

/-- Extracting a string is defined on two checked UTF-8 boundaries. -/
private def sliceAt (text : String) (first last : Nat) : Option String :=
  if start : (⟨first⟩ : String.Pos.Raw).IsValid text then
    if stop : (⟨last⟩ : String.Pos.Raw).IsValid text then
      some (text.extract ⟨_, start⟩ ⟨_, stop⟩)
    else none
  else none

/-- Every checked slice has the exact endpoints requested by the caller. -/
private theorem sliceAt_sound {text out : String} {i j : Nat} (h : sliceAt text i j = some out) :
    ∃ start stop : text.Pos, start.offset.byteIdx = i ∧ stop.offset.byteIdx = j ∧
      out = text.extract start stop := by
  unfold sliceAt at h
  split at h <;> try contradiction
  rename_i start
  split at h <;> try contradiction
  rename_i stop
  cases h
  exact ⟨⟨_, start⟩, ⟨_, stop⟩, rfl, rfl, rfl⟩

/-- Replay the three-argument string operations on the exact bytes
held by the object. A slice gets the model's fresh string object. -/
@[no_expose] def textAt (f : Name) (a : Address) (i : Nat) (arg : Value) (s : State) :
    Option (State × Value) := do
  let (_, text, _) ← readText s a
  if f = ``String.extract ∨ f = ``String.Pos.Raw.extract ∨ f = ``String.Internal.extract then
    let .tagged j := arg | none
    if i < bound ∧ j < bound then
      let out ← sliceAt text i j
      return s.allocate (.initialString out)
    else none
  else return (s, ← readAt f text i)

/-- A successful string operation has the runtime table step. It keeps
every existing object, including the original source string. -/
theorem textAt_sound {gives : ForeignAnswers} {p : Primitives} {changed : List Address}
    {f : Name} {a : Address} {i : Nat} {arg v : Value} {s t : State}
    (h : textAt f a i arg s = some (t, v)) :
    (p.withTables gives).call f [.heap a, .tagged i, arg] s t v ∧ Local changed s t := by
  obtain ⟨⟨o, text, cap⟩, seen, result⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at result
  split at result
  · rename_i name
    split at result <;> try contradiction
    rename_i j
    split at result <;> try contradiction
    rename_i bounds
    obtain ⟨out, slice, built⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨start, stop, left, right, rfl⟩ := sliceAt_sound slice
    obtain ⟨read, data, _, _⟩ := readText_sound seen
    have made := (Option.some.inj built).symm
    have step : ArrayOp.Step .extract [.heap a, .tagged i, .tagged j] s t v :=
      ⟨a, o, _, cap, _, _, text, i, j, rfl, read, data, rfl, bounds.1, bounds.2,
        start, stop, left, right, made⟩
    constructor
    · rcases name with rfl | rfl | rfl
      · exact .inl (.inl (.inl (.inr ⟨ArrayOp.extract, rfl, step⟩)))
      · exact .inl (.inl (.inl (.inr ⟨ArrayOp.rawExtract, rfl, step⟩)))
      · exact .inl (.inl (.inl (.inr ⟨ArrayOp.internalExtract, rfl, step⟩)))
    · rw [show t = _ from congrArg Prod.fst made]
      exact (Local.refl ..).allocate _
  · obtain ⟨_, ok, eq⟩ := Option.bind_eq_some_iff.mp result
    cases eq
    exact ⟨readAt_sound arg seen ok, .refl ..⟩


/-- String equality checks the byte sequences from both payloads. -/
def decText (s : State) (a b : Address) : Option (State × Value) := do
  let x ← s.heap a
  let y ← s.heap b
  let .string _ _ _ xs := x.payload | none
  let .string _ _ _ ys := y.payload | none
  return (s, .scalar (.uint8 (if xs = ys then 1 else 0)))

/-- Both payloads witness the byte comparison, which keeps the heap. -/
theorem decText_sound {gives : ForeignAnswers} {p : Primitives} {a b : Address}
    {s t : State} {v : Value} (h : decText s a b = some (t, v)) :
    (p.withTables gives).call ``String.decEq [.heap a, .heap b] s t v ∧ t = s := by
  obtain ⟨x, read, step⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, read', step⟩ := Option.bind_eq_some_iff.mp step
  split at step <;> try contradiction
  rename_i size cap len xs data
  split at step <;> try contradiction
  rename_i size' cap' len' ys data'
  cases step
  exact ⟨.inl (.inl (.inl (.inr ⟨ArrayOp.decEq, rfl,
    a, b, x, y, size, cap, len, xs, size', cap', len', ys,
    rfl, read, data, read', data', rfl, rfl⟩))), rfl⟩


/-- A checked byte-range comparison. Its two erased arguments are
reconstructed from the offsets, count and heap strings. -/
private def compareAt (op : ArrayOp) (s : State) (a b : Address) (i j n : Nat) : Option Value := do
  let (_, x, _) ← readText s a
  let (_, y, _) ← readText s b
  if i < bound ∧ j < bound ∧ n < bound then
    if left : (⟨i⟩ : String.Pos.Raw).increaseBy n ≤ x.rawEndPos then
      if right : (⟨j⟩ : String.Pos.Raw).increaseBy n ≤ y.rawEndPos then
        let cmp := String.Slice.Pattern.Internal.memcmpStrCompare x y ⟨i⟩ ⟨j⟩ n left right
        some (.scalar (.uint8 (op.memcmpCode cmp)))
      else none
    else none
  else none

/-- The three Lean comparison operations use the same byte range
and differ only in the representation of the result. -/
@[no_expose] def compareSlices (f : Name) (s : State) (a b : Address) (i j n : Nat) :
    Option (State × Value) := do
  let op ← [ArrayOp.memcmp, .memcmpLt, .memcmpCompare].find? (·.name == f)
  return (s, ← compareAt op s a b i j n)

/-- Validated endpoints are precisely the two comparison bounds. -/
private theorem compareAt_sound {op : ArrayOp} {s : State} {a b : Address} {i j n : Nat}
    {v : Value} (l r : Value) (h : compareAt op s a b i j n = some v) :
    ArrayOp.MemcmpStep op.memcmpCode [.heap a, .heap b, .tagged i, .tagged j, .tagged n, l, r]
      s s v := by
  obtain ⟨⟨x, text, cap⟩, seen, later⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨y, text', cap'⟩, seen', checked⟩ := Option.bind_eq_some_iff.mp later
  obtain ⟨read, data, _, _⟩ := readText_sound seen
  obtain ⟨read', data', _, _⟩ := readText_sound seen'
  dsimp only at checked
  split at checked <;> try contradiction
  rename_i bounds
  split at checked <;> try contradiction
  rename_i left
  split at checked <;> try contradiction
  rename_i right
  cases checked
  exact ⟨a, b, x, y, _, cap, _, _, _, cap', _, _, text, text', i, j, n, l, r, rfl,
    read, data, read', data', rfl, rfl, bounds.1, bounds.2.1, bounds.2.2,
    left, right, rfl, rfl⟩

/-- A successful comparison chooses the named operation and keeps every object. -/
theorem compareSlices_sound {gives : ForeignAnswers} {p : Primitives}
    {f : Name} {a b : Address} {i j n : Nat} {s t : State} {v : Value}
    (l r : Value) (h : compareSlices f s a b i j n = some (t, v)) :
    (p.withTables gives).call f [.heap a, .heap b, .tagged i, .tagged j, .tagged n, l, r]
      s t v ∧ t = s := by
  obtain ⟨op, found, checked⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, result, eq⟩ := Option.bind_eq_some_iff.mp checked
  cases eq
  have step := compareAt_sound l r result
  have named := eq_of_beq (List.find?_some (p := fun op : ArrayOp => op.name == f) found)
  have member := List.mem_of_find?_eq_some found
  refine ⟨.inl (.inl (.inl (.inr ⟨op, ?_, ?_⟩))), rfl⟩
  · exact named
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact step

end CertiLean.EndToEnd.CellReplay

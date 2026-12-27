module

public import CertiLean.EndToEnd.Closing.Route.CellCount
public import CertiLean.EndToEnd.Closing.Route.CellScalar
public import CertiLean.EndToEnd.Closing.Route.CellText

/-! # Replaying unary string and number conversions during initialization -/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open CertiLean.Runtime CertiLean.Source CertiLean.Source.Model

/-- Copy the UTF-8 bytes without the NUL, then consume the string reference. -/
def encodeText (s : State) (a : Address) : Option (State × Value) := do
  let (_, text, _) ← measuredText s a
  if 32 + (text.size + 1) < UInt64.size then
    let (next, result) := s.allocate (FreshBytesOp.encode.object text.string)
    let t ← release 1 [.heap a] next
    some (t, result)
  else none

/-- Allocation precedes the synchronous release, even for persistent inputs. -/
theorem encodeText_sound {gives : ForeignAnswers} {p : Primitives} {s t : State} {a : Address}
    {v : Value}
    (h : encodeText s a = some (t, v)) :
    (p.withTables gives).call ``String.toByteArray [.heap a] s t v := by
  obtain ⟨⟨o, text, cap⟩, first, step⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at step
  split at step <;> try contradiction
  rename_i fits
  obtain ⟨_, drop, result⟩ := Option.bind_eq_some_iff.mp step
  cases result
  obtain ⟨read, data, _, _⟩ := measuredText_sound first
  obtain ⟨text, _, _, rfl, rfl⟩ := text
  exact .inr ⟨.fixed .freshBytes, FreshBytesOp.encode, rfl, .heap a, [],
    text, s, rfl, rfl, ⟨a, o, _, cap, _, rfl, read, data⟩, fits, rfl, rfl, release_sound drop⟩

/-- Read the number of bytes in a scalar array with one-byte elements. -/
def byteSize (s : State) (a : Address) : Option (State × Value) := do
  let o ← s.heap a
  let .scalarArray 1 n _ _ := o.payload | none
  if n < bound then some (s, .tagged n) else none

/-- The bytes table reads the header size and preserves both heap and count. -/
theorem byteSize_sound {gives : ForeignAnswers} {p : Primitives} {s t : State} {a : Address} {v : Value}
    (h : byteSize s a = some (t, v)) :
    (p.withTables gives).call ``ByteArray.size [.heap a] s t v := by
  obtain ⟨o, read, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  rename_i n c bytes data
  split at step <;> try contradiction
  rename_i small
  cases step
  exact .inr ⟨.fixed .bytes, ByteArrayOp.size, rfl, a, o, n, c, bytes,
    rfl, read, data, small, rfl, rfl⟩

/-- Replay a unary operation using the representation for its argument. -/
def unaryCall (f : Lean.Name) (arg : Value) (s : State) : Option (State × Value) := do
  if f = ``Int.trailingZeros then
    let i ← intOf? s arg
    if i.trailingZeros < 2 ^ 64 then some (natResult? s i.trailingZeros) else none
  else if f = ``Nat.trailingZeros then
    let n ← natOf? s arg
    if n.trailingZeros < 2 ^ 64 then some (natResult? s n.trailingZeros) else none
  else match arg with
    | .scalar c => scalarCall f c s
    | .heap a =>
      if f = ``String.toByteArray then encodeText s a
      else if f = ``String.hash then hashText s a
      else if f = ``ByteArray.size then byteSize s a else none
    | _ => none

/-- Every checked unary step follows from its external table entry. -/
theorem unaryCall_sound {gives : ForeignAnswers} {p : Primitives} {f : Lean.Name} {s t : State}
    {arg v : Value}
    (h : unaryCall f arg s = some (t, v)) : (p.withTables gives).call f [arg] s t v := by
  unfold unaryCall at h
  split at h
  · subst f
    obtain ⟨i, read, step⟩ := Option.bind_eq_some_iff.mp h
    split at step <;> try contradiction
    exact .inr ⟨.fixed .numbers, NumberOp.trailingZeros, rfl, i, arg, rfl,
      intOf?_iff.mp read, by assumption, natResult?_iff.mp (Option.some.inj step)⟩
  split at h
  · subst f
    obtain ⟨n, read, step⟩ := Option.bind_eq_some_iff.mp h
    split at step <;> try contradiction
    exact .inr ⟨.fixed .numbers, NumberOp.natTrailingZeros, rfl, n, arg, rfl,
      natOf?_iff.mp read, by assumption, natResult?_iff.mp (Option.some.inj step)⟩
  split at h
  · exact scalarCall_sound h
  · split at h
    · subst f
      exact encodeText_sound h
    split at h
    · subst f
      exact hashText_sound h
    split at h <;> try contradiction
    subst f
    exact byteSize_sound h
  · contradiction

end CertiLean.EndToEnd.CellReplay

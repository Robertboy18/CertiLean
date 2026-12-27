module

public import CertiLean.Runtime.Text
public import CertiLean.Source.Claim.AllTables

/-! # Checked string writes in a cached initializer

Read the text back from the bytes stored in the heap, including the final NUL, and follow the
same capacity and reference-count decisions as the runtime write table. A text keeps its measures as numbers
(`Text`), so a chain of appends measures no string twice.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open CertiLean.Runtime CertiLean.Source CertiLean.Source.Model
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (StringCopyRule)

/-- Check the full string layout once, for either argument of an append, and keep the measures. -/
def measuredText (s : State) (a : Address) : Option (HeapObject × Text × Nat) := do
  let o ← s.heap a
  let .string size cap len bytes := o.payload | none
  let text ← Text.ofBytes? bytes
  if size = text.size + 1 ∧ len = text.length ∧
      o.header.tag = SpecialTag.string.encode ∧ o.header.other = 0 then some (o, text, cap)
  else none

/-- What a string object that was read contains. -/
theorem measuredText_sound {s : State} {a : Address} {o : HeapObject} {text : Text} {cap : Nat}
    (h : measuredText s a = some (o, text, cap)) :
    s.heap a = some o ∧
    o.payload = .string (text.size + 1) cap text.length (stringRuntimeBytes text.string) ∧
    o.header.tag = SpecialTag.string.encode ∧ o.header.other = 0 := by
  obtain ⟨obj, read, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  rename_i size c len bytes payload
  obtain ⟨v, decoded, result⟩ := Option.bind_eq_some_iff.mp step
  split at result <;> try contradiction
  rename_i ok
  cases result
  obtain ⟨rfl, rfl, tag, other⟩ := ok
  exact ⟨read, Text.of_ofBytes? decoded ▸ payload, tag, other⟩

/-- Every string object is read, whatever its capacity is. -/
theorem measuredText_eq {s : State} {a : Address} {o : HeapObject} {text : String} {cap : Nat}
    (read : s.heap a = some o)
    (payload : o.payload = .string (text.utf8ByteSize + 1) cap text.length (stringRuntimeBytes text))
    (tag : o.header.tag = SpecialTag.string.encode) (other : o.header.other = 0) :
    measuredText s a = some (o, .of text, cap) := by
  simp [measuredText, read, payload, Text.ofBytes?_stringRuntimeBytes, Text.of, tag, other]

/-- `measuredText` for a caller that needs the string alone. -/
def readText (s : State) (a : Address) : Option (HeapObject × String × Nat) := do
  let (o, text, cap) ← measuredText s a
  some (o, text.string, cap)

/-- Successful decoding recovers exactly the fields used by the source model. -/
theorem readText_sound {s : State} {a : Address} {o : HeapObject} {text : String} {cap : Nat}
    (h : readText s a = some (o, text, cap)) :
    s.heap a = some o ∧
    o.payload = .string (text.utf8ByteSize + 1) cap text.length (stringRuntimeBytes text) ∧
    o.header.tag = SpecialTag.string.encode ∧ o.header.other = 0 := by
  obtain ⟨⟨_, text, _⟩, seen, result⟩ := Option.bind_eq_some_iff.mp h
  cases result
  obtain ⟨text, _, _, rfl, rfl⟩ := text
  exact measuredText_sound seen

/-- Drop the owned reference before allocating a copy. Strings have no children. -/
def releaseText (s : State) (a : Address) (o : HeapObject) : Option (Bool × State) :=
  match o.header.references.decrementNonfinal with
  | some r => some (false, s.replaceObject a (o.withReferences r))
  | none => match o.header.references with
    | .singleThreaded 1 | .multiThreaded 1 => some (o.header.references.isExclusive, s.eraseObject a)
    | _ => none

/-- Both final and nonfinal releases have the effect prescribed by the write table. -/
theorem releaseText_sound {s t : State} {a : Address} {o : HeapObject} {one : Bool}
    (read : s.heap a = some o) (h : releaseText s a o = some (one, t)) :
    ReleaseString a o s one t := by
  unfold releaseText at h
  split at h
  · rename_i r dec
    cases h
    refine .drop (fun final => ?_) (.heap read dec)
    generalize o.header.references = rc at final dec
    cases final <;> contradiction
  · split at h <;> try contradiction
    · rename_i last
      cases h
      exact .free (last.symm ▸ RefCount.Final.singleThreaded)
    · rename_i last
      cases h
      exact .free (last.symm ▸ RefCount.Final.multiThreaded)

/-- `stringObject` with the measures that the text keeps. -/
def textObject (text : Text) (capacity : Nat) : HeapObject :=
  { HeapObject.initialString text.string with
    payload := .string (text.size + 1) capacity text.length (stringRuntimeBytes text.string) }

/-- Reuse the original object only when exclusive ownership and capacity allow it. -/
def writeText (s : State) (a : Address) (o : HeapObject) (text : Text) (cap : Nat)
    (op : StringCopyRule) (out : Text) : Option (State × Value) := do
  let size := text.size + 1
  if o.header.references.isExclusive = true ∧ op.minimum size ≤ cap then
    if out.size + 1 ≤ cap then some (s.replaceObject a (textObject out cap), .heap a)
    else none
  else
    let (one, t) ← releaseText s a o
    let newCap := op.capacity one size cap
    if (one = true → cap < op.minimum size) ∧ 32 + newCap < UInt64.size ∧
        out.size + 1 ≤ newCap then some (t.allocate (textObject out newCap))
    else none

/-- A successful write accounts for both the input reference and the result buffer. -/
theorem writeText_sound {s t : State} {a : Address} {o : HeapObject} {text out : Text}
    {cap : Nat} {op : StringCopyRule} {v : Value} (read : s.heap a = some o)
    (h : writeText s a o text cap op out = some (t, v)) :
    WriteString a o text.string cap s (some op) out.string t v := by
  obtain ⟨text, _, _, rfl, _⟩ := text
  obtain ⟨out, _, _, rfl, rfl⟩ := out
  unfold writeText at h
  dsimp only at h
  split at h
  · rename_i fit
    split at h <;> try contradiction
    rename_i room
    cases h
    refine .inPlace ?_ fit.2 room
    have exclusive := fit.1
    unfold RefCount.isExclusive at exclusive
    split at exclusive <;> first | assumption | contradiction
  · obtain ⟨⟨one, mid⟩, give, step⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at step
    split at step <;> try contradiction
    rename_i ok
    cases step
    exact .copy ok.1 (releaseText_sound read give) ok.2.1 ok.2.2

/-- Borrow the suffix. Self-append is safe only if dropping the owned reference
leaves the original object live. -/
def appendText (s : State) (a b : Address) : Option (State × Value) := do
  let (o, left, cap) ← measuredText s a
  let (_, right, _) ← measuredText s b
  if a ≠ b ∨ o.header.references.decrementNonfinal.isSome then
    writeText s a o left cap (.append right.size) (left.append right)
  else none

/-- Both Lean names for append share the same runtime step and alias check. -/
theorem appendText_sound {gives : ForeignAnswers} {p : Primitives} {f : Lean.Name} {s t : State}
    {a b : Address} {v : Value}
    (named : f = ``String.append ∨ f = ``String.Internal.append)
    (h : appendText s a b = some (t, v)) : (p.withTables gives).call f [.heap a, .heap b] s t v := by
  obtain ⟨⟨o, left, cap⟩, first, step⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨obj, right, room⟩, second, result⟩ := Option.bind_eq_some_iff.mp step
  dsimp only at result
  split at result <;> try contradiction
  rename_i safe
  obtain ⟨read, data, tag, other⟩ := measuredText_sound first
  obtain ⟨suffix, suffixData, _, _⟩ := measuredText_sound second
  have wrote := writeText_sound read result
  obtain ⟨left, _, _, rfl, rfl⟩ := left
  obtain ⟨right, _, _, rfl, rfl⟩ := right
  have separate : o.header.references.Final → a ≠ b := by
    intro last
    rcases safe with ne | live
    · exact ne
    · generalize o.header.references = rc at last live
      cases last <;> contradiction
  have run : StringWriteOp.Step .append [.heap a, .heap b] s t v :=
    ⟨a, o, left, cap, _, rfl, read, data, tag, other, b, right, rfl,
      ⟨b, obj, _, room, _, rfl, suffix, suffixData⟩, separate, wrote⟩
  rcases named with rfl | rfl
  · exact .inr ⟨.fixed .stringWrites, StringWriteOp.append, rfl, run⟩
  · exact .inr ⟨.fixed .stringWrites, StringWriteOp.internalAppend, rfl, run⟩

/-- Append one valid Unicode scalar. A non-character word cannot stand for
the fallback value returned by `Char.ofNat`. -/
def pushText (s : State) (a : Address) (w : UInt32) : Option (State × Value) := do
  let c := Char.ofNat w.toNat
  if w = c.val then
    let (o, text, cap) ← measuredText s a
    writeText s a o text cap .push (text.push c)
  else none

/-- The character and the old string are exactly the operands of the
source write. Both copying and reusing the buffer follow `writeText_sound`. -/
theorem pushText_sound {gives : ForeignAnswers} {p : Primitives} {s t : State} {a : Address}
    {w : UInt32} {v : Value}
    (h : pushText s a w = some (t, v)) :
    (p.withTables gives).call ``String.push [.heap a, .scalar (.uint32 w)] s t v := by
  unfold pushText at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i valid
  obtain ⟨⟨o, text, cap⟩, seen, wrote⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨read, data, tag, other⟩ := measuredText_sound seen
  have wrote := writeText_sound read wrote
  obtain ⟨text, _, _, rfl, rfl⟩ := text
  refine .inr ⟨.fixed .stringWrites, StringWriteOp.push, rfl, ?_⟩
  exact ⟨a, o, text, cap, _, rfl, read, data, tag, other, Char.ofNat w.toNat,
    congrArg (fun x => [Value.scalar (.uint32 x)]) valid, wrote⟩

/-- Hash the decoded text of a borrowed string. The heap and the counts stay as they are. -/
def hashText (s : State) (a : Address) : Option (State × Value) := do
  let (_, text, _) ← readText s a
  some (s, .scalar (.uint64 (EmitC.ToClight.stringHash text)))

/-- The replay returns the word that the table gives for `String.hash`. -/
theorem hashText_sound {gives : ForeignAnswers} {p : Primitives} {s t : State} {a : Address}
    {v : Value} (h : hashText s a = some (t, v)) :
    (p.withTables gives).call ``String.hash [.heap a] s t v := by
  obtain ⟨⟨o, text, cap⟩, seen, result⟩ := Option.bind_eq_some_iff.mp h
  cases result
  obtain ⟨read, data, _, _⟩ := readText_sound seen
  exact .inr ⟨.fixed .names, NameOp.hash, rfl, text, .heap a, rfl,
    ⟨a, o, _, cap, _, rfl, read, data⟩, rfl, rfl⟩

end CertiLean.EndToEnd.CellReplay

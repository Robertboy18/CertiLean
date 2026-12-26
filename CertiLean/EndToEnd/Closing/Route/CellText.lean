import CertiLean.Source.Claim.AllTables

/-! # Checked string writes in a cached initializer

Decode the bytes stored in the heap, including the final NUL, and follow the
same capacity and reference-count decisions as the runtime write table.
-/

namespace CertiLean.EndToEnd.CellReplay

open CertiLean.Runtime CertiLean.Source CertiLean.Source.Model
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (StringCopyRule)

/-- Check the full string layout once, for either argument of an append. -/
def readText (s : State) (a : Address) : Option (HeapObject × String × Nat) := do
  let o ← s.heap a
  let .string size cap len bytes := o.payload | none
  let text ← String.fromUTF8? ⟨bytes.dropLast.toArray⟩
  if size = text.utf8ByteSize + 1 ∧ len = text.length ∧ bytes = stringRuntimeBytes text ∧
      o.header.tag = SpecialTag.string.encode ∧ o.header.other = 0 then some (o, text, cap)
  else none

/-- Successful decoding recovers exactly the fields used by the source model. -/
theorem readText_sound {s : State} {a : Address} {o : HeapObject} {text : String} {cap : Nat}
    (h : readText s a = some (o, text, cap)) :
    s.heap a = some o ∧
    o.payload = .string (text.utf8ByteSize + 1) cap text.length (stringRuntimeBytes text) ∧
    o.header.tag = SpecialTag.string.encode ∧ o.header.other = 0 := by
  obtain ⟨obj, read, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  rename_i size c len bytes payload
  obtain ⟨v, _, result⟩ := Option.bind_eq_some_iff.mp step
  split at result <;> try contradiction
  rename_i ok
  cases result
  obtain ⟨rfl, rfl, rfl, tag, other⟩ := ok
  exact ⟨read, payload, tag, other⟩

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

/-- Reuse the original object only when exclusive ownership and capacity allow it. -/
def writeText (s : State) (a : Address) (o : HeapObject) (text : String) (cap : Nat)
    (op : StringCopyRule) (out : String) : Option (State × Value) := do
  let size := text.utf8ByteSize + 1
  if o.header.references.isExclusive = true ∧ op.minimum size ≤ cap then
    if out.utf8ByteSize + 1 ≤ cap then some (s.replaceObject a (stringObject out cap), .heap a)
    else none
  else
    let (one, t) ← releaseText s a o
    let newCap := op.capacity one size cap
    if (one = true → cap < op.minimum size) ∧ 32 + newCap < UInt64.size ∧
        out.utf8ByteSize + 1 ≤ newCap then some (t.allocate (stringObject out newCap))
    else none

/-- A successful write accounts for both the input reference and the result buffer. -/
theorem writeText_sound {s t : State} {a : Address} {o : HeapObject} {text out : String}
    {cap : Nat} {op : StringCopyRule} {v : Value} (read : s.heap a = some o)
    (h : writeText s a o text cap op out = some (t, v)) :
    WriteString a o text cap s (some op) out t v := by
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
  let (o, left, cap) ← readText s a
  let (_, right, _) ← readText s b
  if a ≠ b ∨ o.header.references.decrementNonfinal.isSome then
    writeText s a o left cap (.append right.utf8ByteSize) (left ++ right)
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
  obtain ⟨read, data, tag, other⟩ := readText_sound first
  obtain ⟨suffix, suffixData, _, _⟩ := readText_sound second
  have separate : o.header.references.Final → a ≠ b := by
    intro last
    rcases safe with ne | live
    · exact ne
    · generalize o.header.references = rc at last live
      cases last <;> contradiction
  have run : StringWriteOp.Step .append [.heap a, .heap b] s t v :=
    ⟨a, o, left, cap, _, rfl, read, data, tag, other, b, right, rfl,
      ⟨b, obj, _, room, _, rfl, suffix, suffixData⟩, separate, writeText_sound read result⟩
  rcases named with rfl | rfl
  · exact .inr ⟨.fixed .stringWrites, StringWriteOp.append, rfl, run⟩
  · exact .inr ⟨.fixed .stringWrites, StringWriteOp.internalAppend, rfl, run⟩

/-- Append one valid Unicode scalar. A non-character word cannot stand for
the fallback value returned by `Char.ofNat`. -/
def pushText (s : State) (a : Address) (w : UInt32) : Option (State × Value) := do
  let c := Char.ofNat w.toNat
  if w = c.val then
    let (o, text, cap) ← readText s a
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
  obtain ⟨read, data, tag, other⟩ := readText_sound seen
  refine .inr ⟨.fixed .stringWrites, StringWriteOp.push, rfl, ?_⟩
  exact ⟨a, o, text, cap, _, rfl, read, data, tag, other, Char.ofNat w.toNat,
    congrArg (fun x => [Value.scalar (.uint32 x)]) valid, writeText_sound read wrote⟩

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

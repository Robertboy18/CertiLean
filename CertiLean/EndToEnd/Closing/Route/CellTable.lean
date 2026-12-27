/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Text
public import CertiLean.Source.Claim.AllTables
public import CertiLean.Source.Readback

/-! # Selected table calls for replay of initializers -/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.Runtime CertiLean.Source Readback

/-- The signed interpretation of a scalar, together with its runtime conversion. -/
def signed : Scalar → Option ((k : ScalarKind) × k.Word)
  | .uint8 w => some ⟨.uint8, w⟩
  | .uint16 w => some ⟨.uint16, w⟩
  | .uint32 w => some ⟨.uint32, w⟩
  | .uint64 w => some ⟨.uint64, w⟩
  | .usize w => some ⟨.usize, w⟩
  | _ => none

/-- The extracted word encodes the input scalar. -/
theorem signed_sound {c : Scalar} {k : ScalarKind} {w : k.Word}
    (h : signed c = some ⟨k, w⟩) : c = k.scalar w := by
  cases c <;> simp only [signed] at h <;> cases h <;> rfl

/-- Read the byte count from the stored size, excluding the terminating zero.
Character counts additionally check the bytes against the decoded text. -/
def length (f : Name) (a : Address) (s : State) : Option (State × Value) := do
  let o ← s.heap a
  let .string size _ _ bytes := o.payload | none
  if f = ``String.utf8ByteSize then
    return ← if size - 1 < Model.bound then some (s, .tagged (size - 1)) else none
  let text ← Text.ofBytes? bytes
  if (f = ``String.length ∨ f = ``String.Internal.length) ∧ text.length < Model.bound then
    some (s, .tagged text.length)
  else none

/-- Both measures return a tagged natural under their respective size bound. -/
theorem length_sound {gives : Model.ForeignAnswers} {p : Primitives} {f : Name} {a : Address}
    {s t : State} {v : Value}
    (h : length f a s = some (t, v)) : (p.withTables gives).call f [.heap a] s t v := by
  obtain ⟨o, found, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  rename_i size capacity n bytes payload
  split at step
  · subst f
    split at step <;> try contradiction
    rename_i small
    cases step
    exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.utf8ByteSize, rfl,
      Model.ArrayOp.CountedStep.of_step (op := .utf8ByteSize)
        ⟨a, o, size, capacity, n, bytes, rfl, found, payload, small, rfl, rfl⟩⟩)))
  obtain ⟨text, decoded, answer⟩ := Option.bind_eq_some_iff.mp step
  have same := Text.of_ofBytes? decoded
  obtain ⟨text, _, _, rfl, rfl⟩ := text
  split at answer <;> try contradiction
  rename_i ok
  cases answer
  obtain ⟨name, small⟩ := ok
  have valid : Model.ArrayOp.Step .length [.heap a] s s (.tagged text.length) :=
    ⟨a, o, size, capacity, n, bytes, text, rfl, found, payload, same.symm, small, rfl, rfl⟩
  rcases name with rfl | rfl
  · exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.length, rfl,
      Model.ArrayOp.CountedStep.of_step (op := .length) valid⟩)))
  · exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.internalLength, rfl,
      Model.ArrayOp.CountedStep.of_step (op := .internalLength) valid⟩)))

/-- Only tagged values and pointers fit in an object slot. -/
def objectSlot : Value → Bool
  | .scalar _ => false
  | _ => true

/-- Both boxed and machine-word borrowed reads leave the array unchanged. -/
def borrowSlot (s : State) (a : Address) (i : Nat) : Option (State × Value) := do
  let o ← s.heap a
  let .array n _ xs := o.payload | none
  let v ← xs[i]?
  if i < n ∧ objectSlot v = true then some (s, v) else none

/-- Check the bounds against the runtime header as well as the modeled slots. -/
theorem borrowSlot_sound {s t : State} {a : Address} {i : Nat} {v : Value}
    (h : borrowSlot s a i = some (t, v)) :
    ∃ o n c xs, s.heap a = some o ∧ o.payload = .array n c xs ∧
      i < n ∧ xs[i]? = some v ∧ v.IsObject ∧ t = s := by
  obtain ⟨o, read, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  rename_i n c xs payload
  obtain ⟨w, found, result⟩ := Option.bind_eq_some_iff.mp step
  split at result <;> try contradiction
  rename_i ok
  cases result
  refine ⟨o, n, c, xs, read, payload, ok.1, found, ?_, rfl⟩
  have obj := ok.2
  cases v <;> simp_all only [objectSlot, Value.IsObject, Bool.false_eq_true]

/-- Append in place only with exclusive ownership and spare capacity. -/
def push (s : State) (a : Address) (v : Value) : Option (State × Value) := do
  let o ← s.heap a
  let .singleThreaded 1 := o.header.references | none
  let .array n c xs := o.payload | none
  if n < c && objectSlot v then
    some (s.replaceObject a { o with payload := .array (n + 1) c (xs ++ [v]) }, .heap a)
  else none

/-- Replay of a successful append satisfies the regular array table. -/
theorem push_sound {gives : Model.ForeignAnswers} {p : Primitives} {a : Address} {s t : State}
    {v r : Value}
    (ty : Value) (h : push s a v = some (t, r)) :
    (p.withTables gives).call ``Array.push [ty, .heap a, v] s t r := by
  obtain ⟨o, read, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  rename_i unique
  split at step <;> try contradiction
  rename_i n c xs payload
  split at step <;> try contradiction
  rename_i ok
  cases step
  obtain ⟨small, valid⟩ := Bool.and_eq_true_iff.mp ok
  refine .inl (.inl (.inl (.inr ⟨Model.ArrayOp.push, rfl,
    Model.ArrayOp.CountedStep.of_step (op := .push) ⟨ty, a, o, v, n, c, xs, rfl, read, unique,
      payload, of_decide_eq_true small, ?_, rfl, rfl⟩⟩)))
  cases v <;> simp_all only [objectSlot, Value.IsObject, Bool.false_eq_true]

/-- Whether the conversion `w` takes the number `a`, a tagged value, on every platform: a word of the
size of a pointer has at least 32 bits. -/
def takesNumber (w : Model.BoundedWord) (a : Nat) : Bool :=
  match w with
  | .word .uint8 => a < UInt8.size
  | .word .uint16 => a < UInt16.size
  | .word .uint32 => a < UInt32.size
  | .word .uint64 => a < Model.bound
  | .word .usize | .size32 => a < 2 ^ 32
  | .char => a < 0xd800 || (0xdfff < a && a < 0x110000)

/-- The test gives the bound that the proof argument of the conversion states. -/
theorem takesNumber_sound {w : Model.BoundedWord} {a : Nat} (h : takesNumber w a = true) :
    a < Model.bound ∧ w.Bound a := by
  have low {b : Nat} (small : a < b) (le : b ≤ Model.bound) : a < Model.bound :=
    Nat.lt_of_lt_of_le small le
  unfold takesNumber at h
  split at h
  · exact ⟨low (of_decide_eq_true h) (by decide), of_decide_eq_true h⟩
  · exact ⟨low (of_decide_eq_true h) (by decide), of_decide_eq_true h⟩
  · exact ⟨low (of_decide_eq_true h) (by decide), of_decide_eq_true h⟩
  · exact ⟨of_decide_eq_true h, Nat.lt_trans (of_decide_eq_true h) (by decide)⟩
  · exact ⟨low (of_decide_eq_true h) (by decide),
      Nat.lt_of_lt_of_le (of_decide_eq_true h) USize.le_size⟩
  · exact ⟨low (of_decide_eq_true h) (by decide), of_decide_eq_true h⟩
  · have valid : a.isValidChar := by
      simpa [Nat.isValidChar] using h
    exact ⟨low (b := 0x110000) (by rcases valid with h | ⟨-, h⟩ <;> omega) (by decide), valid⟩

/-- Selected runtime table calls. The capacity test precedes construction of the array. -/
def table (f : Name) (vs : List Value) (s : State) : Option (State × Value) :=
  match vs with
  | [.heap a] => length f a s
  | [_, .heap a] => do
    let o ← s.heap a
    let .array n _ _ := o.payload | none
    if n < Model.bound then
      if f = ``Array.size then some (s, .tagged n)
      else if f = ``Array.usize then some (s, .scalar (.usize (UInt64.ofNat n)))
      else none
    else none
  | [.scalar c] => do
    let ⟨k, w⟩ ← signed c
    if (Model.NumberOp.toInt k).name = f then some (Model.intResult? s (Model.signedInt k w))
    else none
  | [.tagged a, .tagged b] =>
    -- Check the runtime domain and bound the result before reducing it. An
    -- exponent can reach the target word size even for a small result such as
    -- the cardinality of a machine word. Limit replay to 4,096 output bits.
    if f = ``Nat.pow ∧ a < Model.bound ∧ b < 2 ^ 32 ∧ (a.log2 + 1) * b ≤ 4096 then
      some (Model.natResult? s (a ^ b))
    else if f = ``Nat.shiftLeft ∧ a < Model.bound ∧ b < 2 ^ 32 ∧ a.log2 + 1 + b ≤ 4096 then
      some (Model.natResult? s (a <<< b))
    else if (f = ``Array.mkEmpty ∨ f = ``Array.emptyWithCapacity) ∧ 24 + 8 * b < 2 ^ 64 then
      some (s.allocate (Model.arrayObject b []))
    else (Model.BoundedWord.all.find? fun w => w.name == f && takesNumber w a).map fun w =>
      (s, .scalar (w.kind.scalar (w.kind.ofNatWord a)))
  | [_, .heap a, v] => if f = ``Array.push then push s a v else none
  | [_, .heap a, .tagged i, _] =>
    if f = ``Array.getInternalBorrowed then borrowSlot s a i else none
  | [_, .heap a, .scalar (.usize w), _] =>
    if f = ``Array.ugetBorrowed then borrowSlot s a w.toNat else none
  | [.tagged c] =>
    if let some op := Model.RuntimeTable.allocations.ofName? f then
      if c < Model.FreshCall.limit op then some (s.allocate (Model.FreshCall.object op c))
      else none
    else if f = ``ByteArray.emptyWithCapacity ∧ c < Model.bound then
      some (s.allocate (Model.ScalarKind.byte.empty c))
    else if f = ``System.Platform.getNumBits ∧ c = 0 then
      some (s, .tagged (RuntimeLimits.lean64.wordBytes * 8))
    else if c = 0 then
      if let some q := Model.PlatformFlag.all.find? (·.name == f) then
        some (s, .scalar (.uint8 q.value.toUInt8))
      else
        (CertiLean.Tactic.Header.Inline.Constant.all.find? (·.source == f)).map fun q =>
          (s, q.result)
    else none
  | [_, .tagged n, .tagged k] =>
    if f = ``Array.replicate ∧ 24 + 8 * n < 2 ^ 64 then
      some (s.allocate (Model.arrayObject n (List.replicate n (.tagged k))))
    else none
  | _ => none

/-- Successful calls use the existing number and array tables. -/
theorem table_sound {gives : Model.ForeignAnswers} {p : Primitives} {f : Name} {vs : List Value}
    {s t : State} {v : Value}
    (h : table f vs s = some (t, v)) : (p.withTables gives).call f vs s t v := by
  unfold table at h
  split at h
  · exact length_sound h
  · rename_i ty a
    obtain ⟨o, read, step⟩ := Option.bind_eq_some_iff.mp h
    split at step <;> try contradiction
    rename_i n c xs payload
    split at step <;> try contradiction
    rename_i bound
    -- Both result representations read the same header and preserve the heap.
    split at step
    · subst f
      cases step
      exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.size, rfl,
        ty, a, o, n, c, xs, rfl, read, payload, bound, rfl, rfl⟩)))
    · split at step <;> try contradiction
      subst f
      cases step
      exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.usize, rfl,
        ty, a, o, n, c, xs, rfl, read, payload, bound, rfl, rfl⟩)))
  · obtain ⟨⟨k, w⟩, word, step⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at step
    split at step <;> try contradiction
    rename_i name
    subst f
    rw [signed_sound word]
    exact .inr ⟨.fixed .numbers, Model.NumberOp.toInt k, rfl,
      w, rfl, Model.intResult?_iff.mp (Option.some.inj step)⟩
  · rename_i a b
    split at h
    · rename_i ok
      obtain ⟨rfl, small, limit, _⟩ := ok
      exact .inl (.inl (.inr ⟨Model.NatCallOp.pow, rfl, [a, b],
        .cons (Model.NatRep.small small)
          (.cons (Model.NatRep.small (Nat.lt_trans limit (by decide))) .nil),
        .inr limit, Model.natResult?_iff.mp (Option.some.inj h)⟩))
    · split at h
      · rename_i ok
        obtain ⟨rfl, small, limit, _⟩ := ok
        exact .inl (.inl (.inr ⟨Model.NatCallOp.shiftLeft, rfl, [a, b],
          .cons (Model.NatRep.small small)
            (.cons (Model.NatRep.small (Nat.lt_trans limit (by decide))) .nil),
          .inr limit, Model.natResult?_iff.mp (Option.some.inj h)⟩))
      · split at h
        · rename_i ok
          obtain ⟨named, fits⟩ := ok
          have step : Model.ArrayOp.Step .mkEmpty [.tagged a, .tagged b] s t v :=
            ⟨.tagged a, b, rfl, fits, (Option.some.inj h).symm⟩
          rcases named with rfl | rfl
          · exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.mkEmpty, rfl, step⟩)))
          · exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.emptyWithCapacity, rfl, step⟩)))
        · obtain ⟨w, found, same⟩ := Option.map_eq_some_iff.mp h
          have test : (w.name == f && takesNumber w a) = true :=
            List.find?_some (p := fun w : Model.BoundedWord => w.name == f && takesNumber w a) found
          obtain ⟨named, takes⟩ := Bool.and_eq_true_iff.mp test
          obtain rfl : w.name = f := eq_of_beq named
          obtain ⟨small, bound⟩ := takesNumber_sound takes
          cases same
          refine .inr ⟨.fixed .numbers, Model.NumberOp.ofNatLT w, rfl, a, .tagged a, .tagged b, rfl,
            Model.NatRep.small small, bound, rfl, ?_⟩
          rw [Model.BoundedWord.value_eq]
  · split at h <;> try contradiction
    subst f
    exact push_sound _ h
  · rename_i ty a i proof
    split at h <;> try contradiction
    subst f
    obtain ⟨o, n, c, xs, read, payload, lt, found, obj, same⟩ := borrowSlot_sound h
    exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.getBorrowed, rfl,
      Model.ArrayOp.CountedStep.of_step (op := .getBorrowed)
        ⟨ty, a, o, n, c, xs, i, proof, rfl, read, payload, lt, found, obj, same⟩⟩)))
  · rename_i ty a w proof
    split at h <;> try contradiction
    subst f
    obtain ⟨o, n, c, xs, read, payload, lt, found, obj, same⟩ := borrowSlot_sound h
    exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.ugetBorrowed, rfl,
      Model.ArrayOp.CountedStep.of_step (op := .ugetBorrowed)
        ⟨ty, a, o, n, c, xs, w, proof, rfl, read, payload, lt, found, obj, same⟩⟩)))
  · rename_i c
    split at h
    · rename_i op found
      split at h <;> try contradiction
      rename_i small
      cases h
      exact .inr ⟨.fixed .allocations, op,
        Model.RuntimeTable.name_of_ofName? found, c, small, rfl, rfl, rfl⟩
    split at h
    · rename_i ok
      obtain ⟨rfl, small⟩ := ok
      cases h
      exact .inr ⟨.fixed .writes, Model.ByteWriteOp.empty, rfl, c, small, rfl, rfl, rfl⟩
    · split at h
      · rename_i ok
        obtain ⟨rfl, rfl⟩ := ok
        cases h
        exact .inr ⟨.fixed .numbers, Model.NumberOp.platformBits, rfl, rfl, rfl, rfl⟩
      · split at h <;> try contradiction
        subst c
        split at h
        · rename_i q found
          have selected := List.find?_some found
          have named : q.name = f := eq_of_beq selected
          cases h
          exact .inr ⟨.fixed .numbers, Model.NumberOp.platformFlag q, named, rfl, rfl, rfl⟩
        obtain ⟨q, found, same⟩ := Option.map_eq_some_iff.mp h
        have selected := List.find?_some found
        have named : q.source = f := eq_of_beq selected
        cases same
        exact .inr ⟨.fixed .numbers, Model.NumberOp.constant q, named, rfl, rfl, rfl⟩
  · rename_i a n k
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨rfl, fits⟩ := ok
    exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.replicate, rfl,
      Model.ArrayOp.CountedStep.of_step (op := .replicate)
        ⟨a, n, .tagged k, t, rfl, fits, trivial, .inl ⟨k, rfl⟩, (Option.some.inj h).symm,
          .taggedChecked ..⟩⟩)))
  · contradiction

end CertiLean.EndToEnd.CellReplay

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Source.Claim.AllTables
import CertiLean.Source.Readback

/-! # Selected table calls for replay of initializers -/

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

/-- Read a string in the current heap and verify its bytes against the decoded text.
The string table asks for this equality even when only the length is returned. -/
def length (f : Name) (a : Address) (s : State) : Option (State × Value) := do
  let o ← s.heap a
  let .string _ _ _ bytes := o.payload | none
  let text ← String.fromUTF8? ⟨bytes.dropLast.toArray⟩
  if (f = ``String.length ∨ f = ``String.Internal.length) ∧
      stringRuntimeBytes text = bytes ∧ text.length < Model.bound then
    some (s, .tagged text.length)
  else none

/-- The checked UTF-8 length satisfies the corresponding array-table operation. -/
theorem length_sound {p : Primitives} {f : Name} {a : Address} {s t : State} {v : Value}
    (h : length f a s = some (t, v)) : p.withTables.call f [.heap a] s t v := by
  obtain ⟨o, found, step⟩ := Option.bind_eq_some_iff.mp h
  split at step <;> try contradiction
  rename_i size capacity n bytes payload
  obtain ⟨text, _, answer⟩ := Option.bind_eq_some_iff.mp step
  split at answer <;> try contradiction
  rename_i ok
  cases answer
  obtain ⟨name, same, small⟩ := ok
  have valid : Model.ArrayOp.Step .length [.heap a] s s (.tagged text.length) :=
    ⟨a, o, size, capacity, n, bytes, text, rfl, found, payload, same, small, rfl, rfl⟩
  rcases name with rfl | rfl
  · exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.length, rfl,
      Model.ArrayOp.CountedStep.of_step (op := .length) valid⟩)))
  · exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.internalLength, rfl,
      Model.ArrayOp.CountedStep.of_step (op := .internalLength) valid⟩)))

/-- Only tagged values and pointers fit in an object slot. -/
def objectSlot : Value → Bool
  | .scalar _ => false
  | _ => true

/-- Append in place only with exclusive ownership and spare capacity. -/
def push (s : State) (a : Address) (v : Value) : Option (State × Value) := do
  let o ← s.heap a
  let .singleThreaded 1 := o.header.references | none
  let .array n c xs := o.payload | none
  if n < c && objectSlot v then
    some (s.replaceObject a { o with payload := .array (n + 1) c (xs ++ [v]) }, .heap a)
  else none

/-- Replay of a successful append satisfies the regular array table. -/
theorem push_sound {p : Primitives} {a : Address} {s t : State} {v r : Value}
    (ty : Value) (h : push s a v = some (t, r)) :
    p.withTables.call ``Array.push [ty, .heap a, v] s t r := by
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

/-- Selected runtime table calls. The capacity test precedes construction of the array. -/
def table (f : Name) (vs : List Value) (s : State) : Option (State × Value) :=
  match vs with
  | [.heap a] => length f a s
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
    else if f = ``USize.ofNatLT ∧ a < 2 ^ 32 then some (s, .scalar (.usize (UInt64.ofNat a)))
    else if f = ``Array.mkEmpty ∧ 24 + 8 * b < 2 ^ 64 then
      some (s.allocate (Model.arrayObject b []))
    else none
  | [_, .heap a, v] => if f = ``Array.push then push s a v else none
  | [.tagged c] =>
    if f = ``ByteArray.emptyWithCapacity ∧ c < Model.bound then
      some (s.allocate (Model.ByteWriteOp.buffer c []))
    else if f = ``System.Platform.getNumBits ∧ c = 0 then
      some (s, .tagged (RuntimeLimits.lean64.wordBytes * 8))
    else none
  | [_, .tagged n, .tagged k] =>
    if f = ``Array.replicate ∧ 24 + 8 * n < 2 ^ 64 then
      some (s.allocate (Model.arrayObject n (List.replicate n (.tagged k))))
    else none
  | _ => none

/-- Successful calls use the existing number and array tables. -/
theorem table_sound {p : Primitives} {f : Name} {vs : List Value} {s t : State} {v : Value}
    (h : table f vs s = some (t, v)) : p.withTables.call f vs s t v := by
  unfold table at h
  split at h
  · exact length_sound h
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
        obtain ⟨rfl, small⟩ := ok
        cases h
        refine .inr ⟨.fixed .numbers, Model.NumberOp.ofNatLT (.word .usize), rfl, a,
          .tagged a, .tagged b, rfl, Model.NatRep.small (Nat.lt_trans small (by decide)),
          Nat.lt_of_lt_of_le small USize.le_size, rfl, ?_⟩
        rw [Model.BoundedWord.value_eq]
        rfl
      · split at h <;> try contradiction
        rename_i ok
        obtain ⟨rfl, fits⟩ := ok
        exact .inl (.inl (.inl (.inr ⟨Model.ArrayOp.mkEmpty, rfl,
          Model.ArrayOp.CountedStep.of_step (op := .mkEmpty)
            ⟨.tagged a, b, rfl, fits, (Option.some.inj h).symm⟩⟩)))
  · split at h <;> try contradiction
    subst f
    exact push_sound _ h
  · rename_i c
    split at h
    · rename_i ok
      obtain ⟨rfl, small⟩ := ok
      cases h
      exact .inr ⟨.fixed .writes, Model.ByteWriteOp.empty, rfl, c, small, rfl, rfl, rfl⟩
    · split at h <;> try contradiction
      rename_i ok
      obtain ⟨rfl, rfl⟩ := ok
      cases h
      exact .inr ⟨.fixed .numbers, Model.NumberOp.platformBits, rfl, rfl, rfl, rfl⟩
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

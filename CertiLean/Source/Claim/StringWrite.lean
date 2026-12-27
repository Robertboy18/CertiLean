/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.String.Copy
public import CertiLean.Source.Claim.NameCall

/-! # Writes to a string at any reference count

The consumed reference belongs to the first argument. A borrowed suffix can alias it
only if the first string is not exclusive. The source records the final contents of
a new block directly, so no temporary string is exposed to the caller.
-/

@[expose] public section

open Lean CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract (StringCopyRule)

namespace CertiLean.Source.Model

/-- A string with one reference and room for a terminating zero and possibly spare bytes. -/
def stringObject (text : String) (capacity : Nat) : HeapObject :=
  { HeapObject.initialString text with
    payload := .string (text.utf8ByteSize + 1) capacity text.length (stringRuntimeBytes text) }

theorem stringObject_valid {limits : RuntimeLimits} {text : String} {capacity : Nat}
    (room : text.utf8ByteSize + 1 ≤ capacity) : (stringObject text capacity).Valid limits := by
  have len := Nat.le_succ_of_le text.length_le_utf8ByteSize
  simp [stringObject, HeapObject.initialString, HeapObject.Valid, RefCount.Live, room, len]

/-- Give up the owned reference. A final release of a string has no children to visit. -/
inductive ReleaseString (a : Address) (o : HeapObject) (s : State) : Bool → State → Prop
  | free (last : o.header.references.Final) :
      ReleaseString a o s o.header.references.isExclusive (s.eraseObject a)
  | drop {middle} (other : ¬ o.header.references.Final)
      (run : DecrementNonfinal (.heap a) true false none s middle) :
      ReleaseString a o s false middle

namespace ReleaseString

variable {a : Address} {o : HeapObject} {s middle : State} {exclusive : Bool}

/-- A final thread-shared reference is released but does not allow an in-place write. -/
theorem one (step : ReleaseString a o s exclusive middle) :
    o.header.references = .singleThreaded 1 ↔ exclusive = true := by
  cases step with
  | free =>
    unfold RefCount.isExclusive
    split
    · simp_all
    · simp_all
  | drop other =>
    exact ⟨fun eq => absurd (eq.symm ▸ RefCount.Final.singleThreaded) other, nofun⟩

theorem reads (step : ReleaseString a o s exclusive middle) (x : FVarId) :
    middle.read x = s.read x := by
  cases step with
  | free => rfl
  | drop _ run => cases run; rfl

theorem wellFormed {limits : RuntimeLimits} (step : ReleaseString a o s exclusive middle)
    (valid : s.WellFormed limits) : middle.WellFormed limits := by
  cases step with
  | free => exact s.eraseObject_wellFormed _ valid
  | drop _ run => exact DecrementNonfinal.preserves_wellFormed _ _ _ _ _ _ run valid

end ReleaseString

/-- The effect after reading the first argument. Unicode replacement allocates exactly
the new size, even when the original string has spare capacity. -/
inductive WriteString (a : Address) (o : HeapObject) (text : String) (old : Nat) (s : State) :
    Option StringCopyRule → String → State → Value → Prop
  | inPlace {op : StringCopyRule} {out : String}
      (one : o.header.references = .singleThreaded 1)
      (enough : op.minimum (text.utf8ByteSize + 1) ≤ old)
      (room : out.utf8ByteSize + 1 ≤ old) :
      WriteString a o text old s (some op) out (s.replaceObject a (stringObject out old)) (.heap a)
  | copy {op : StringCopyRule} {out : String} {exclusive : Bool} {middle : State}
      (grow : exclusive = true → old < op.minimum (text.utf8ByteSize + 1))
      (give : ReleaseString a o s exclusive middle)
      (fits : 32 + op.capacity exclusive (text.utf8ByteSize + 1) old < UInt64.size)
      (room : out.utf8ByteSize + 1 ≤ op.capacity exclusive (text.utf8ByteSize + 1) old) :
      WriteString a o text old s (some op) out
        (middle.allocate (stringObject out (op.capacity exclusive (text.utf8ByteSize + 1) old))).1
        (.heap middle.next)
  | unicode {out : String} {exclusive : Bool} {middle : State}
      (give : ReleaseString a o s exclusive middle)
      (fits : 32 + (out.utf8ByteSize + 1) < UInt64.size) :
      WriteString a o text old s none out (middle.allocate (.initialString out)).1 (.heap middle.next)

namespace WriteString

variable {a : Address} {o : HeapObject} {text out : String} {old : Nat} {s later : State}
  {rule : Option StringCopyRule} {r : Value}

theorem reads (step : WriteString a o text old s rule out later r) (x : FVarId) :
    later.read x = s.read x := by
  cases step with
  | inPlace => rfl
  | copy _ give | unicode give => exact give.reads x

theorem wellFormed (step : WriteString a o text old s rule out later r)
    (found : s.heap a = some o) (valid : s.WellFormed RuntimeLimits.lean64) :
    later.WellFormed RuntimeLimits.lean64 := by
  cases step with
  | inPlace _ _ room => exact s.replaceObject_wellFormed _ _ _ valid found (stringObject_valid room)
  | copy _ give _ room =>
    exact State.allocate_wellFormed _ _ (give.wellFormed valid)
      (stringObject_valid room)
  | unicode give =>
    exact State.allocate_wellFormed _ _ (give.wellFormed valid)
      (HeapObject.initialString_valid _)

end WriteString

inductive StringWriteOp where
  | append | internalAppend | push | posSet | rawSet | set
  deriving DecidableEq

namespace StringWriteOp

def all : List StringWriteOp := [.append, .internalAppend, .push, .posSet, .rawSet, .set]

theorem mem_all (op : StringWriteOp) : op ∈ all := by cases op <;> simp [all]

def name : StringWriteOp → Name
  | .append => ``String.append
  | .internalAppend => ``String.Internal.append
  | .push => ``String.push
  | .posSet => ``String.Pos.set
  | .rawSet => ``String.Pos.Raw.set
  | .set => `String.set

def symbol : StringWriteOp → String
  | .append | .internalAppend => "lean_string_append"
  | .push => "lean_string_push"
  | .posSet | .rawSet | .set => "lean_string_utf8_set"

def dropped : StringWriteOp → List Bool
  | .append | .internalAppend | .push => [false, false]
  | .posSet => [false, false, false, true]
  | .rawSet | .set => [false, false, false]

theorem name_inj {op op' : StringWriteOp} (eq : op.name = op'.name) : op = op' := by
  cases op <;> cases op' <;> simp [name] at eq ⊢

/-- A valid position chooses the ASCII or Unicode path. Both compute the same Lean operation. -/
def SetStep (a : Address) (o : HeapObject) (text : String) (old : Nat) (s : State)
    (index : Value) (c : Char) (later : State) (r : Value) : Prop :=
  match index with
  | .tagged n => n < bound ∧
    if h : n < text.utf8ByteSize ∧ (⟨n⟩ : String.Pos.Raw).IsValid text then
      WriteString a o text old s
        (if (text.toByteArray[n]'(by simpa using h.1)) < 128 ∧ c.val < 128 then
          some .asciiSet else none)
        (String.Pos.Raw.set text ⟨n⟩ c) later r
    else later = s ∧ r = .heap a
  | .heap b => (∃ obj, s.heap b = some obj) ∧ later = s ∧ r = .heap a
  | _ => False

/-- All names sharing a C operation share its source step. -/
def Step (op : StringWriteOp) (args : List Value) (s later : State) (r : Value) : Prop :=
  ∃ a o, ∃ text : String, ∃ old rest, args = .heap a :: rest ∧ s.heap a = some o ∧
    o.payload = .string (text.utf8ByteSize + 1) old text.length (stringRuntimeBytes text) ∧
    o.header.tag = SpecialTag.string.encode ∧ o.header.other = 0 ∧
    match op with
    | .append | .internalAppend =>
      ∃ b suffix, rest = [.heap b] ∧ StringAt s suffix (.heap b) ∧
        (o.header.references.Final → a ≠ b) ∧
        WriteString a o text old s (some (.append suffix.utf8ByteSize)) (text ++ suffix) later r
    | .push => ∃ c : Char, rest = [.scalar (.uint32 c.val)] ∧
        WriteString a o text old s (some .push) (text.push c) later r
    | .posSet | .rawSet | .set => ∃ i, ∃ c : Char, ∃ proofArgs,
        rest = i :: .scalar (.uint32 c.val) :: proofArgs ∧
        proofArgs.length = (if op = .posSet then 1 else 0) ∧ SetStep a o text old s i c later r

def table : CallTable StringWriteOp := ⟨name, symbol, dropped, Step, name_inj⟩

variable {op : StringWriteOp} {vs : List Value} {s later : State} {r : Value}

/-- Invalid positions can leave the state unchanged. Every other branch writes one string. -/
theorem Step.effect (step : op.Step vs s later r) :
    (later = s ∧ ∃ a, r = .heap a) ∨ ∃ a o, ∃ text : String, ∃ old rule out, s.heap a = some o ∧
      o.payload = .string (text.utf8ByteSize + 1) old text.length (stringRuntimeBytes text) ∧
      o.header.tag = SpecialTag.string.encode ∧ o.header.other = 0 ∧
      WriteString a o text old s rule out later r := by
  obtain ⟨a, o, text, old, _, _, found, payload, tag, other, call⟩ := step
  cases op <;> simp only at call
  · obtain ⟨_, _, _, _, _, write⟩ := call
    exact .inr ⟨_, _, _, _, _, _, found, payload, tag, other, write⟩
  · obtain ⟨_, _, _, _, _, write⟩ := call
    exact .inr ⟨_, _, _, _, _, _, found, payload, tag, other, write⟩
  · obtain ⟨_, _, write⟩ := call
    exact .inr ⟨_, _, _, _, _, _, found, payload, tag, other, write⟩
  all_goals
    obtain ⟨i, c, _, _, _, set⟩ := call
    cases i with
    | scalar => contradiction
    | heap => exact .inl ⟨set.2.1, _, set.2.2⟩
    | tagged =>
      have effect := set.2
      split at effect
      · exact .inr ⟨_, _, _, _, _, _, found, payload, tag, other, effect⟩
      · exact .inl ⟨effect.1, _, effect.2⟩

theorem Step.reads (step : op.Step vs s later r) (x : FVarId) : later.read x = s.read x := by
  rcases step.effect with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, write⟩
  · rfl
  · exact write.reads x

theorem Step.wellFormed (step : op.Step vs s later r) (valid : s.WellFormed RuntimeLimits.lean64) :
    later.WellFormed RuntimeLimits.lean64 := by
  rcases step.effect with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, found, _, _, _, write⟩
  · exact valid
  · exact write.wellFormed found valid

/-- Self-append with two references leaves the original live and the result at a fresh address. -/
theorem append_self (s : State) (text : String)
    (fits : 32 + 2 * (text.utf8ByteSize + 1 + text.utf8ByteSize) < UInt64.size) :
    let shared := (HeapObject.initialString text).withReferences (.singleThreaded 2)
    let before := (s.allocate shared).1
    let cap := 2 * (text.utf8ByteSize + 1 + text.utf8ByteSize)
    ∃ after, Step .append [.heap s.next, .heap s.next] before after (.heap (s.next + 1)) ∧
      after.heap s.next = some (.initialString text) ∧
      after.heap (s.next + 1) = some (stringObject (text ++ text) cap) := by
  intro shared before cap
  have found : before.heap s.next = some shared := s.allocate_lookup shared
  have drop : DecrementNonfinal (.heap s.next) true false none before
      (before.replaceObject s.next (HeapObject.initialString text)) := .heap found rfl
  have give : ReleaseString s.next shared before false
      (before.replaceObject s.next (HeapObject.initialString text)) := .drop nofun drop
  refine ⟨_, ⟨_, shared, text, text.utf8ByteSize + 1, _, rfl, found, rfl, rfl, rfl, _, text, rfl,
    ⟨_, _, _, _, _, rfl, found, rfl⟩, nofun, .copy (exclusive := false) nofun give fits ?_⟩, ?_, ?_⟩
  · simp only [StringCopyRule.capacity, Bool.false_eq_true, ↓reduceIte, String.utf8ByteSize_append]
    omega
  · simp [State.allocate, State.replaceObject, Heap.insert, before]
  · exact State.allocate_lookup _ _

end StringWriteOp

variable {a : Address} {o : HeapObject} {s t u : State}
  {x y : Value} {text : String} {old : Nat}

theorem ReleaseString.unique {e f : Bool}
    (left : ReleaseString a o s e t) (right : ReleaseString a o s f u) : e = f ∧ t = u := by
  cases left with
  | free one =>
    cases right with
    | free => exact ⟨rfl, rfl⟩
    | drop other => exact absurd one other
  | drop other l =>
    cases right with
    | free one => exact absurd one other
    | drop _ r =>
      cases l with
      | heap found less =>
        cases r with
        | heap found' less' =>
          cases found.symm.trans found'
          cases less.symm.trans less'
          exact ⟨rfl, rfl⟩

theorem WriteString.unique {rule out}
    (left : WriteString a o text old s rule out t x)
    (right : WriteString a o text old s rule out u y) : t = u ∧ x = y := by
  cases left with
  | inPlace one enough =>
    cases right with
    | inPlace => exact ⟨rfl, rfl⟩
    | copy grow give =>
      exact absurd (grow (give.one.mp one)) (Nat.not_lt_of_ge enough)
  | copy grow give =>
    cases right with
    | inPlace one enough =>
      exact absurd (grow (give.one.mp one)) (Nat.not_lt_of_ge enough)
    | copy _ give' =>
      obtain ⟨rfl, rfl⟩ := give.unique give'
      exact ⟨rfl, rfl⟩
  | unicode give =>
    cases right with
    | unicode give' =>
      obtain ⟨rfl, rfl⟩ := give.unique give'
      exact ⟨rfl, rfl⟩

theorem StringWriteOp.SetStep.unique {i c}
    (left : StringWriteOp.SetStep a o text old s i c t x)
    (right : StringWriteOp.SetStep a o text old s i c u y) : t = u ∧ x = y := by
  cases i with
  | scalar => contradiction
  | heap => exact ⟨left.2.1.trans right.2.1.symm, left.2.2.trans right.2.2.symm⟩
  | tagged =>
    have l := left.2
    have r := right.2
    split at l <;> rename_i h
    · rw [dite_eq_left h] at r
      exact l.unique r
    · rw [dite_eq_right h] at r
      exact ⟨l.1.trans r.1.symm, l.2.trans r.2.symm⟩

/-- The arguments and the initial state determine the update and the resulting pointer. -/
theorem StringWriteOp.Step.unique {op : StringWriteOp} {vs : List Value}
    (left : op.Step vs s t x) (right : op.Step vs s u y) : t = u ∧ x = y := by
  obtain ⟨_, _, _, _, _, rfl, found, payload, _, _, l⟩ := left
  obtain ⟨_, _, _, _, _, eq, found', payload', _, _, r⟩ := right
  cases eq
  cases found.symm.trans found'
  obtain ⟨_, rfl, _, bytes⟩ := Payload.string.inj (payload.symm.trans payload')
  cases stringRuntimeBytes_inj.mp bytes
  cases op <;> simp only at l r
  all_goals first
    | obtain ⟨_, _, rfl, suffix, _, write⟩ := l
      obtain ⟨_, _, eq, suffix', _, write'⟩ := r
      cases eq
      cases suffix.unique suffix'
      exact write.unique write'
    | obtain ⟨c, rfl, write⟩ := l
      obtain ⟨d, eq, write'⟩ := r
      have same : c.val = d.val := by simpa using eq
      cases Char.ext same
      exact write.unique write'
    | obtain ⟨i, c, _, rfl, _, set⟩ := l
      obtain ⟨j, d, _, eq, _, set'⟩ := r
      simp only [List.cons.injEq, Value.scalar.injEq, Scalar.uint32.injEq] at eq
      obtain ⟨rfl, same, _⟩ := eq
      cases Char.ext same
      exact StringWriteOp.SetStep.unique set set'

end CertiLean.Source.Model

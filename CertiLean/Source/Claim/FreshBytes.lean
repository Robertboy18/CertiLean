/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ByteArrayCall
public import CertiLean.Source.Claim.PanicCall

import all Init.Meta.Defs
import all Init.Prelude

/-! # Source steps that produce fresh strings or UTF-8 bytes -/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- Calls producing a fresh string or its UTF-8 bytes. -/
inductive FreshBytesOp
  | decimal | encode | decode | chars
  deriving DecidableEq

namespace FreshBytesOp

def all : List FreshBytesOp := [.decimal, .encode, .decode, .chars]

theorem mem_all (op : FreshBytesOp) : op ∈ all := by cases op <;> simp [all]

def name : FreshBytesOp → Name
  | .decimal => ``USize.repr
  | .encode => ``String.toByteArray
  | .decode => ``String.ofByteArray
  | .chars => ``String.ofList

def symbol : FreshBytesOp → String
  | .decimal => "lean_string_of_usize"
  | .encode => "lean_string_to_utf8"
  | .decode => "lean_string_from_utf8_unchecked"
  | .chars => "lean_string_mk"

def dropped : FreshBytesOp → List Bool
  | .decode => [false, true]
  | _ => [false]

theorem name_inj {op op' : FreshBytesOp} (eq : op.name = op'.name) : op = op' := by
  cases op <;> cases op' <;> first | rfl | exact absurd eq (by decide +kernel)

/-- A finite walk follows the two object fields of each cons. -/
def Walk (s : State) : List Char → Value → Prop
  | [], v => v = .tagged 0
  | c :: cs, v => ∃ a o tail, v = .heap a ∧ s.heap a = some o ∧ o.header.tag = 1 ∧
      o.payload = .constructor [.tagged c.toNat, tail] [] [] ∧ Walk s cs tail

theorem Walk.unique {s : State} {cs ds : List Char} {v : Value}
    (x : Walk s cs v) (y : Walk s ds v) : cs = ds := by
  induction cs generalizing ds v with
  | nil =>
    cases ds with
    | nil => rfl
    | cons => obtain ⟨_, _, _, rfl, -⟩ := y; cases x
  | cons c cs ih =>
    obtain ⟨_, _, _, rfl, h, -, p, t⟩ := x
    cases ds with
    | nil => cases y
    | cons d ds =>
      obtain ⟨_, _, _, e, h', -, p', t'⟩ := y
      cases e
      cases h.symm.trans h'
      have eq := p.symm.trans p'
      simp only [Payload.constructor.injEq, List.cons.injEq, Value.tagged.injEq, and_true] at eq
      obtain ⟨hd, rfl⟩ := eq
      rw [Char.toNat_inj.mp hd, ih t t']

/-- Decode requires a string with precisely the input bytes, witnessing valid UTF-8. -/
def Input : FreshBytesOp → State → Value → String → Prop
  | .decimal, _, v, t => ∃ n : UInt64, v = .scalar (.usize n) ∧ t = USize.repr n.toUSize
  | .encode, s, v, t => StringAt s t v
  | .decode, s, v, t => ∃ a o n k, v = .heap a ∧ s.heap a = some o ∧
      o.payload = .scalarArray 1 n k t.toByteArray.data.toList
  | .chars, s, v, t => ∃ cs, Walk s cs v ∧ t = String.ofList cs

theorem Input.unique {op : FreshBytesOp} {s v t u} (x : op.Input s v t)
    (y : op.Input s v u) : t = u := by
  cases op with
  | decimal =>
    obtain ⟨_, rfl, rfl⟩ := x
    obtain ⟨_, e, rfl⟩ := y
    cases e
    rfl
  | encode => exact StringAt.unique x y
  | decode =>
    obtain ⟨_, _, _, _, rfl, h, p⟩ := x
    obtain ⟨_, _, _, _, e, h', p'⟩ := y
    cases e
    cases h.symm.trans h'
    injection p.symm.trans p' with _ _ _ bytes
    exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp bytes))
  | chars =>
    obtain ⟨_, a, rfl⟩ := x
    obtain ⟨_, b, rfl⟩ := y
    exact congrArg String.ofList (Walk.unique a b)

def object (op : FreshBytesOp) (t : String) : HeapObject :=
  if op = .encode then byteArrayObject t.toByteArray.data.toList else .initialString t

def Drop (enabled : Bool) (v : Value) (s later : State) : Prop :=
  if enabled then SynchronousRelease [v] s [] later else later = s

theorem Drop.unique {b v s a c} (x : Drop b v s a) (y : Drop b v s c) : a = c := by
  cases b
  · exact Eq.trans x (Eq.symm y)
  · exact SynchronousRelease.final_unique x y

theorem Drop.reads {b v s a} (x : Drop b v s a) (id : FVarId) : a.read id = s.read id := by
  cases b
  · exact congrArg (fun z : State => z.read id) x
  · exact SynchronousRelease.preserves_read x id

def afterDrop (op : FreshBytesOp) : Bool := op == .encode || op == .decode

/-- The list is released before allocating the result. Both conversions release after copying. -/
def Step (op : FreshBytesOp) (vs : List Value) (s later : State) (r : Value) : Prop :=
  ∃ v rest t mid, vs = v :: rest ∧ rest.length = op.dropped.length - 1 ∧
    op.Input s v t ∧ stringBound t ∧ Drop (op == .chars) v s mid ∧
    r = .heap mid.next ∧ Drop op.afterDrop v (mid.allocate (op.object t)).1 later
where
  stringBound (t : String) := 32 + (t.utf8ByteSize + 1) < UInt64.size

theorem Step.reads {op : FreshBytesOp} {vs s a r} (x : op.Step vs s a r) (id : FVarId) :
    a.read id = s.read id := by
  obtain ⟨_, _, _, _, -, -, -, -, first, -, last⟩ := x
  exact (last.reads id).trans (first.reads id)

theorem Step.unique {op : FreshBytesOp} {vs s a b r q} (x : op.Step vs s a r)
    (y : op.Step vs s b q) : a = b ∧ r = q := by
  obtain ⟨_, _, _, _, rfl, -, i, -, d, rfl, f⟩ := x
  obtain ⟨_, _, _, _, e, -, j, -, d', rfl, g⟩ := y
  cases e
  cases Input.unique i j
  cases Drop.unique d d'
  exact ⟨Drop.unique f g, rfl⟩

def table : CallTable FreshBytesOp := ⟨name, symbol, dropped, Step, name_inj⟩

end FreshBytesOp
end CertiLean.Source.Model

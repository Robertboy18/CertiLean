/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Program.Ground.NameHash
public import CertiLean.Source.Claim.ArrayCall

import all Init.Meta.Defs
import all Init.Prelude

/-!
# Source steps of the comparison of two names and of the hash of a string

`Lean.Name.beq` (`lean_name_eq`) and `String.hash` (`lean_string_hash`) are functions of the runtime
library that borrow their arguments, return one scalar and change no object. The calls of
`Source.Model.prims` have no such step.

* `StringAt s text v`: `v` is a string object of the heap of `s` with the bytes of `text`.
* `NameNode s tag hash pre component v`: `v` is the object of one part of a name. It is a constructor
  object of tag `tag` with the object fields `pre` and `component`, whose scalar bytes are those of the
  word `hash`, the computed field `Name.hash`.
* `NameAt hashOf s name v`: `v` is the name `name` in the heap of `s`, and the hash word of every part
  of it is the one that `hashOf` gives for that part. `Name.hash` is opaque in Lean, so the function is
  a parameter. The objects that compiled code builds have the words of `ToClight.nameHash`.
* `NameOp`, `NameOp.Step`, `NameOp.table`: the two functions as a `CallTable`. The comparison has a
  step on two names whose hash words come from one function, whichever it is, and returns `Name.beq` of
  them: the runtime answers 0 as soon as the two hash words differ. `String.hash` is opaque in Lean, so
  no theorem says what it returns, and its step returns `ToClight.stringHash`, which the C function
  computes.

The value of a name determines the name (`NameAt.unique`), so the steps are deterministic
(`NameOp.Step.unique`).
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- The value `v` is a string object of the heap of `s` with the bytes of `text`. -/
def StringAt (s : State) (text : String) (v : Value) : Prop :=
  ∃ a o size capacity length, v = .heap a ∧ s.heap a = some o ∧
    o.payload = .string size capacity length (stringRuntimeBytes text)

/-- A value is the object of at most one string. -/
theorem StringAt.unique {s : State} {text text' : String} {v : Value} (at_ : StringAt s text v)
    (at' : StringAt s text' v) : text = text' := by
  obtain ⟨a, o, _, _, _, rfl, found, payload⟩ := at_
  obtain ⟨b, o', _, _, _, same, found', payload'⟩ := at'
  cases same
  cases found.symm.trans found'
  injection payload.symm.trans payload' with _ _ _ bytes
  exact stringRuntimeBytes_inj.mp bytes

/-- The value `v` is the object of one part of a name: a constructor object of tag `tag` with the
object fields `pre` and `component`, no `size_t` field, and the eight bytes of the word `hash` as its
scalar area. -/
def NameNode (s : State) (tag : Nat) (hash : UInt64) (pre component v : Value) : Prop :=
  ∃ a o bytes, v = .heap a ∧ s.heap a = some o ∧ o.header.tag = tag ∧
    o.payload = .constructor [pre, component] [] bytes ∧
      (Scalar.uint64 hash).storedBytes? .little = some bytes

/-- The object of one part of a name determines its tag, its prefix and its component. -/
theorem NameNode.unique {s : State} {tag tag' : Nat} {hash hash' : UInt64}
    {pre pre' component component' v : Value} (node : NameNode s tag hash pre component v)
    (node' : NameNode s tag' hash' pre' component' v) :
    tag = tag' ∧ pre = pre' ∧ component = component' := by
  obtain ⟨a, o, _, rfl, found, rfl, payload, -⟩ := node
  obtain ⟨b, o', _, same, found', rfl, payload', -⟩ := node'
  cases same
  cases found.symm.trans found'
  cases payload.symm.trans payload'
  exact ⟨rfl, rfl, rfl⟩

/-- **A name in the heap.** The anonymous name is the boxed 0. The names `.str p text` and `.num p n`
are objects of tag 1 and 2 (`NameNode`) with the word that `hashOf` gives for the name, the name `p` as
the first field and the string `text` or the natural number `n` as the second. -/
def NameAt (hashOf : Name → UInt64) (s : State) : Name → Value → Prop
  | .anonymous, v => v = .tagged 0
  | .str p text, v => ∃ pre component,
      NameNode s 1 (hashOf (.str p text)) pre component v ∧ NameAt hashOf s p pre ∧
        StringAt s text component
  | .num p n, v => ∃ pre component,
      NameNode s 2 (hashOf (.num p n)) pre component v ∧ NameAt hashOf s p pre ∧
        NatRep s n component

/-- A value is the object of at most one name, also under two functions for the hash words. -/
theorem NameAt.unique {hashOf hashOf' : Name → UInt64} {s : State} {name name' : Name} {v : Value}
    (at_ : NameAt hashOf s name v) (at' : NameAt hashOf' s name' v) : name = name' := by
  have boxed {tag hash pre component} : ¬ NameNode s tag hash pre component (.tagged 0) := by
    rintro ⟨_, _, _, same, -⟩
    cases same
  induction name generalizing name' v with
  | anonymous =>
    cases at_
    cases name' with
    | anonymous => rfl
    | str | num => obtain ⟨_, _, node, -⟩ := at'; exact absurd node boxed
  | str p text ih =>
    obtain ⟨_, _, node, rest, string⟩ := at_
    cases name' with
    | anonymous => cases at'; exact absurd node boxed
    | str p' text' =>
      obtain ⟨_, _, node', rest', string'⟩ := at'
      obtain ⟨-, rfl, rfl⟩ := node.unique node'
      rw [ih rest rest', string.unique string']
    | num => obtain ⟨_, _, node', -⟩ := at'; exact absurd (node.unique node').1 (by decide)
  | num p n ih =>
    obtain ⟨_, _, node, rest, number⟩ := at_
    cases name' with
    | anonymous => cases at'; exact absurd node boxed
    | str => obtain ⟨_, _, node', -⟩ := at'; exact absurd (node.unique node').1 (by decide)
    | num p' n' =>
      obtain ⟨_, _, node', rest', number'⟩ := at'
      obtain ⟨-, rfl, rfl⟩ := node.unique node'
      rw [ih rest rest', number.unique number']

/-- The functions of the runtime library on names and on the strings in them. -/
inductive NameOp
  /-- `Lean.Name.beq`, the comparison of two names. -/
  | beq
  /-- `String.hash`, the hash of the bytes of a string. -/
  | hash
  deriving DecidableEq

namespace NameOp

/-- The operations in declaration order. -/
def all : List NameOp := [.beq, .hash]

/-- Every operation is listed. -/
theorem mem_all (op : NameOp) : op ∈ all := by
  cases op <;> simp [all]

/-- The Lean extern. -/
def name : NameOp → Name
  | .beq => ``Lean.Name.beq
  | .hash => ``String.hash

/-- The C function. -/
def symbol : NameOp → String
  | .beq => "lean_name_eq"
  | .hash => "lean_string_hash"

/-- The C calls pass every argument. -/
def dropped : NameOp → List Bool
  | .beq => [false, false]
  | .hash => [false]

/-- The Lean constant determines the operation. -/
theorem name_inj {op op' : NameOp} (same : op.name = op'.name) : op = op' := by
  cases op <;> cases op' <;> first | rfl | exact absurd same (by decide +kernel)

/-- The source steps, in the same state. The comparison of two names whose hash words come from one
function returns `Name.beq` of them, and the hash of a string returns `ToClight.stringHash`. -/
def Step : NameOp → List Value → State → State → Value → Prop
  | .beq, vs, s, s', r =>
    ∃ hashOf name name' v v', vs = [v, v'] ∧ NameAt hashOf s name v ∧ NameAt hashOf s name' v' ∧
      s' = s ∧ r = .scalar (.uint8 (name.beq name').toUInt8)
  | .hash, vs, s, s', r =>
    ∃ text v, vs = [v] ∧ StringAt s text v ∧ s' = s ∧
      r = .scalar (.uint64 (EmitC.ToClight.stringHash text))

/-- A step keeps the state. -/
theorem Step.state_eq {op : NameOp} {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) : s' = s := by
  cases op with
  | beq => obtain ⟨_, _, _, _, _, -, -, -, same, -⟩ := step; exact same
  | hash => obtain ⟨_, _, -, -, same, -⟩ := step; exact same

/-- A step keeps every variable. -/
theorem Step.reads {op : NameOp} {vs : List Value} {s s' : State} {r : Value}
    (step : op.Step vs s s' r) : ∀ x, s'.read x = s.read x :=
  fun _ => by rw [step.state_eq]

/-- The arguments and the heap determine the result, and the final state is the initial one. -/
theorem Step.unique {op : NameOp} {vs : List Value} {s s₁ s₂ : State} {r₁ r₂ : Value}
    (left : op.Step vs s s₁ r₁) (right : op.Step vs s s₂ r₂) : s₁ = s₂ ∧ r₁ = r₂ := by
  refine ⟨left.state_eq.trans right.state_eq.symm, ?_⟩
  cases op with
  | beq =>
    obtain ⟨_, _, _, _, _, rfl, first, second, -, rfl⟩ := left
    obtain ⟨_, _, _, _, _, same, first', second', -, rfl⟩ := right
    cases same
    rw [first.unique first', second.unique second']
  | hash =>
    obtain ⟨_, _, rfl, string, -, rfl⟩ := left
    obtain ⟨_, _, same, string', -, rfl⟩ := right
    cases same
    rw [string.unique string']

/-- The functions on names as a table of standard externs. -/
def table : CallTable NameOp :=
  ⟨name, symbol, dropped, Step, name_inj⟩

end NameOp

end CertiLean.Source.Model

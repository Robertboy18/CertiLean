/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.NameCall

import all Init.Meta.Defs
import all Init.Prelude

/-! # Source tests on borrowed strings -/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

/-- Two borrowed objects and a one-byte result. -/
inductive StringTestOp
  | valid | lt | cmp
  deriving DecidableEq

namespace StringTestOp

def all : List StringTestOp := [.valid, .lt, .cmp]

theorem mem_all (op : StringTestOp) : op ∈ all := by cases op <;> simp [all]

def name : StringTestOp → Name
  | .valid => ``String.Pos.Raw.isValid
  | .lt => ``String.decidableLT
  | .cmp => ``String.compare

def symbol : StringTestOp → String
  | .valid => "lean_string_is_valid_pos"
  | .lt => "lean_string_dec_lt"
  | .cmp => "lean_string_compare"

theorem name_inj {a b : StringTestOp} (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide +kernel)

def order (x y : String) : UInt8 :=
  match String.compare x y with
  | .lt => 0
  | .eq => 1
  | .gt => 2

/-- A heap natural cannot be a position in a string of fewer than 2^63 bytes. -/
def Test : StringTestOp → State → String → Value → UInt8 → Prop
  | .valid, s, x, y, r => ∃ n, NatRep s n y ∧
      (bound ≤ n → x.utf8ByteSize < n) ∧
      r = (String.Pos.Raw.isValid x ⟨n⟩).toUInt8
  | .lt, s, x, y, r => ∃ t, StringAt s t y ∧ r = (decide (x < t)).toUInt8
  | .cmp, s, x, y, r => ∃ t, StringAt s t y ∧ r = order x t

def Step (op : StringTestOp) (args : List Value) (s later : State) (result : Value) : Prop :=
  ∃ a b t r, args = [a,b] ∧ StringAt s t a ∧ op.Test s t b r ∧
    later = s ∧ result = .scalar (.uint8 r)

theorem Step.unique {op : StringTestOp} {args s a b r q}
    (x : op.Step args s a r) (y : op.Step args s b q) : a = b ∧ r = q := by
  obtain ⟨_, _, _, _, rfl, fst, snd, rfl, rfl⟩ := x
  obtain ⟨_, _, _, _, e, fst', snd', rfl, rfl⟩ := y
  cases e
  cases fst.unique fst'
  cases op with
  | valid =>
    obtain ⟨_, h, -, rfl⟩ := snd
    obtain ⟨_, h', -, rfl⟩ := snd'
    cases h.unique h'
    exact ⟨rfl,rfl⟩
  | lt | cmp =>
    obtain ⟨_, h, rfl⟩ := snd
    obtain ⟨_, h', rfl⟩ := snd'
    cases h.unique h'
    exact ⟨rfl,rfl⟩

def table : CallTable StringTestOp := ⟨name, symbol, fun _ => [false,false], Step, name_inj⟩

end StringTestOp
end CertiLean.Source.Model

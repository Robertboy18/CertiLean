/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellText
public import CertiLean.Source.Readback

import all Lean.Compiler.LCNF.Basic

/-! # Name comparison in initializer runs

Reconstruct both names from their heap nodes. Each component must
agree with its stored scalar hash under the same hash function.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.Runtime CertiLean.Source CertiLean.Source.Model

/-- Decode a complete runtime name, checking each stored component hash. -/
private def nameAt (s : State) : Nat → Value → Option Name
  | _, .tagged i => if i = 0 then some .anonymous else none
  | fuel + 1, .heap a => do
    let o ← s.heap a
    let .constructor [p, c] [] bytes := o.payload | none
    let pre ← nameAt s fuel p
    let name ← if o.header.tag = 1 then do
        let .heap b := c | none
        let (_, text, _) ← readText s b
        pure (Name.str pre text)
      else if o.header.tag = 2 then
        (Model.natOf? s c).map (Name.num pre)
      else none
    if (Scalar.uint64 (EmitC.ToClight.nameHash name)).storedBytes? .little = some bytes then
      some name
    else none
  | _, .scalar _ | 0, .heap _ => none

/-- The recursion limit bounds search only. Every decoded prefix has
the heap relation required by the name table, including its hash. -/
private theorem nameAt_sound {s : State} {fuel : Nat} {v : Value} {name : Name}
    (h : nameAt s fuel v = some name) : NameAt EmitC.ToClight.nameHash s name v := by
  induction fuel generalizing v name with
  | zero =>
    cases v <;> rw [nameAt] at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact congrArg Value.tagged (by assumption)
  | succ fuel ih =>
    cases v with
    | scalar => rw [nameAt] at h; contradiction
    | tagged i =>
      rw [nameAt] at h
      split at h <;> try contradiction
      cases h
      exact congrArg Value.tagged (by assumption)
    | heap a =>
      rw [nameAt] at h
      obtain ⟨o, found, step⟩ := Option.bind_eq_some_iff.mp h
      split at step <;> try contradiction
      rename_i p c bytes data
      obtain ⟨pre, decodedPre, built⟩ := Option.bind_eq_some_iff.mp step
      have rest := ih decodedPre
      split at built
      · rename_i tag
        split at built <;> try contradiction
        rename_i b
        obtain ⟨⟨obj, text, cap⟩, seen, result⟩ := Option.bind_eq_some_iff.mp built
        obtain ⟨read, data', _, _⟩ := readText_sound seen
        obtain ⟨_, eq, result⟩ := Option.bind_eq_some_iff.mp result
        cases eq
        dsimp only at result
        split at result <;> try contradiction
        rename_i hash
        cases result
        exact ⟨p, .heap b, ⟨a, o, bytes, rfl, found, tag, data, hash⟩, rest,
          b, obj, _, cap, _, rfl, read, data'⟩
      · split at built <;> try contradiction
        rename_i tag
        obtain ⟨_, decoded, result⟩ := Option.bind_eq_some_iff.mp built
        obtain ⟨n, number, rfl⟩ := Option.map_eq_some_iff.mp decoded
        dsimp only at result
        split at result <;> try contradiction
        rename_i hash
        cases result
        exact ⟨p, c, ⟨a, o, bytes, rfl, found, tag, data, hash⟩, rest, natOf?_iff.mp number⟩

/-- Bound each prefix walk by the allocation frontier so a cyclic heap cannot loop. -/
@[no_expose] def decNames (s : State) (v w : Value) : Option (State × Value) := do
  let x ← nameAt s s.next v
  let y ← nameAt s s.next w
  return (s, .scalar (.uint8 (x.beq y).toUInt8))

/-- Name comparison has a step with the checked names and unchanged heap. -/
theorem decNames_sound {gives : ForeignAnswers} {p : Primitives} {v w r : Value}
    {s t : State} (h : decNames s v w = some (t, r)) :
    (p.withTables gives).call ``Name.beq [v, w] s t r ∧ t = s := by
  obtain ⟨x, left, step⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨y, right, answer⟩ := Option.bind_eq_some_iff.mp step
  cases answer
  exact ⟨.inr ⟨.fixed .names, NameOp.beq, rfl, EmitC.ToClight.nameHash, x, y, v, w,
    rfl, nameAt_sound left, nameAt_sound right, rfl, rfl⟩, rfl⟩

end CertiLean.EndToEnd.CellReplay

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Pack.Source
public import CertiLean.Program.Ground.Layout

/-! # Constructor reads and scalar writes during initializer replay -/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean Lean.Compiler.LCNF CertiLean.Runtime

/-- Write a scalar into the byte region of a constructor after checking the
word boundary, type, byte order and available space. -/
def store (s : State) (x : FVarId) (i offset : Nat) (y : FVarId) (ty : Expr) :
    Option State := do
  let .heap a ← s.read x | none
  let .scalar c ← s.read y | none
  let o ← s.heap a
  let .constructor fields words bytes := o.payload | none
  let data ← c.storedBytes? .little
  if i = fields.length + words.length ∧ Closing.Pack.wordTyped c ty = true ∧
      offset + data.length ≤ bytes.length then
    some (s.replaceObject a (o.withScalarBytes offset data))
  else none

/-- A successful byte write provides the reads and scalar setter step of the source model. -/
theorem store_sound {s t : State} {x y : FVarId} {i offset : Nat} {ty : Expr}
    (h : store s x i offset y ty = some t) :
    ∃ v w, s.read x = some v ∧ s.read y = some w ∧ ScalarSet .little v i offset w ty s t := by
  obtain ⟨v, read, rest⟩ := Option.bind_eq_some_iff.mp h
  split at rest <;> try contradiction
  obtain ⟨w, read', rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  obtain ⟨o, found, rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  rename_i fields words bytes payload
  obtain ⟨data, stored, answer⟩ := Option.bind_eq_some_iff.mp rest
  split at answer <;> try contradiction
  rename_i ok
  cases answer
  exact ⟨_, _, read, read', .constructor found payload ok.1
    (Closing.Pack.of_wordTyped ok.2.1) stored ok.2.2⟩

/-- Read the fields only if the local is a pointer to a constructor. -/
def fields (s : State) (x : FVarId) : Option (List Value × List UInt64 × List UInt8) := do
  let .heap a ← s.read x | none
  let o ← s.heap a
  let .constructor vs ws bs := o.payload | none
  return (vs, ws, bs)

/-- The three lists are exactly the fields of the constructor at the local. -/
theorem fields_sound {s : State} {x : FVarId} {vs ws bs} (h : fields s x = some (vs, ws, bs)) :
    ∃ a o, s.read x = some (.heap a) ∧ s.heap a = some o ∧ o.payload = .constructor vs ws bs := by
  obtain ⟨v, read, rest⟩ := Option.bind_eq_some_iff.mp h
  split at rest <;> try contradiction
  obtain ⟨o, found, answer⟩ := Option.bind_eq_some_iff.mp rest
  split at answer <;> try contradiction
  cases answer
  exact ⟨_, o, read, found, by assumption⟩

/-- Decode the candidate word from exactly the bytes of its type.
The projection checks the candidate by encoding it again. -/
def decode (ty : Expr) (bs : List UInt8) : Option Scalar :=
  let word (n : Nat) := EmitC.ToClight.wordOfBytes ((bs.take n).map UInt8.toNat)
  if Closing.Pack.wordTyped (.uint8 0) ty then some (.uint8 (word 1).toUInt8)
  else if Closing.Pack.wordTyped (.uint16 0) ty then some (.uint16 (word 2).toUInt16)
  else if Closing.Pack.wordTyped (.uint32 0) ty then some (.uint32 (word 4).toUInt32)
  else if Closing.Pack.wordTyped (.uint64 0) ty then some (.uint64 (word 8).toUInt64)
  else none

/-- Read a reference-count flag, an object field or a typed scalar. -/
def project (s : State) (ty : Expr) : LetValue .impure → Option Value
  | .isShared x => do
    let .heap ptr ← s.read x | none
    let o ← s.heap ptr
    return .scalar (.uint8 o.header.references.sharedFlag)
  | .oproj i x => do
    let (vs, _, _) ← fields s x
    vs[i]?
  | .sproj i off x => do
    let (vs, ws, bs) ← fields s x
    let c ← decode ty (bs.drop off)
    let data ← c.storedBytes? .little
    if i = vs.length + ws.length ∧ Closing.Pack.wordTyped c ty = true ∧
        off + data.length ≤ bs.length ∧ (bs.drop off).take data.length = data then
      some (.scalar c)
    else none
  | _ => none

/-- Projection checks include the region, type and contents of the selected field. -/
theorem project_sound {s : State} {ty : Expr} {rhs : LetValue .impure} {v : Value}
    {p : Primitives} (little : p.byteOrder = .little) (h : project s ty rhs = some v) :
    EvalLet (model p) s ty rhs s v := by
  unfold project at h
  split at h
  · obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp h
    split at rest <;> try contradiction
    obtain ⟨o, found, result⟩ := Option.bind_eq_some_iff.mp rest
    cases result
    exact .isShared read (.heap found)
  · obtain ⟨⟨vs, ws, bs⟩, found, read⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, o, ptr, heap, payload⟩ := fields_sound found
    exact .objectProjection ptr (.constructor heap payload read)
  · obtain ⟨⟨vs, ws, bs⟩, found, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, o, ptr, heap, payload⟩ := fields_sound found
    obtain ⟨c, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨data, encoded, step⟩ := Option.bind_eq_some_iff.mp rest
    split at step <;> try contradiction
    rename_i ok
    cases step
    refine .scalarProjection ptr ?_
    simp only [model, little]
    exact .constructor heap payload ok.1 (Closing.Pack.of_wordTyped ok.2.1)
      encoded ok.2.2.1 ok.2.2.2
  · contradiction

end CertiLean.EndToEnd.CellReplay

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellScalar
public import CertiLean.Program.Ground.Layout

/-! # Checked unboxing during initialization

Tagged values cover the small widths. Boxed values must have the right
constructor layout and store the exact bytes of the returned scalar.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay

open Lean CertiLean.Runtime CertiLean.Source CertiLean.EmitC

/-- Decode one scalar in its tagged or heap representation. -/
def unpackAt (ty : Expr) (s : State) : Value → Option Value
  | .tagged n =>
    match Correspondence.SupportedType.ofExpr? ty with
    | some .uint8 => some (.scalar (.uint8 n.toUInt8))
    | some .uint16 => some (.scalar (.uint16 n.toUInt16))
    | some .uint32 => some (.scalar (.uint32 n.toUInt32))
    | _ => none
  | .heap a => do
    let o ← s.heap a
    if o.header.tag = 0 then
      match o.payload with
      | .constructor [] [w] [] =>
        match Correspondence.SupportedType.ofExpr? ty with
        | some .usize => some (.scalar (.usize w))
        | _ => none
      | .constructor [] [] bytes =>
        let word := ToClight.wordOfBytes (bytes.map UInt8.toNat)
        let verify : Scalar → Option Value := fun scalar : Scalar =>
          if scalar.storedBytes? .little = some bytes then some (.scalar scalar) else none
        match Correspondence.SupportedType.ofExpr? ty with
        | some .uint64 => verify (.uint64 word.toUInt64)
        | some .float => verify (.floatBits word.toUInt64)
        | some .float32 => verify (.float32Bits word.toUInt32)
        | _ => none
      | _ => none
    else none
  | .scalar _ => none

/-- Checked decoding is a source unboxing step with unchanged memory. -/
theorem unpackAt_sound {ty : Expr} {s : State} {v r : Value} (h : unpackAt ty s v = some r) :
    UnboxEvaluation .little ty v s s r := by
  cases v with
  | scalar => rw [unpackAt] at h; contradiction
  | tagged n =>
    rw [unpackAt] at h
    split at h <;> try contradiction
    all_goals
      rename_i found
      obtain rfl := Correspondence.SupportedType.ofExpr?_eq_some_iff.mp found
      cases h
      constructor
  | heap a =>
    rw [unpackAt] at h
    obtain ⟨o, found, step⟩ := Option.bind_eq_some_iff.mp h
    split at step <;> try contradiction
    rename_i tag
    split at step <;> try contradiction
    · rename_i w payload
      split at step <;> try contradiction
      rename_i tyEq
      obtain rfl := Correspondence.SupportedType.ofExpr?_eq_some_iff.mp tyEq
      cases step
      exact .usize found tag payload
    · rename_i bytes payload
      dsimp only at step
      split at step <;> try contradiction
      all_goals
        rename_i tyEq
        obtain rfl := Correspondence.SupportedType.ofExpr?_eq_some_iff.mp tyEq
        split at step <;> try contradiction
        rename_i checked
        cases step
        first | exact .uint64 found tag payload checked
              | exact .float found tag payload checked
              | exact .float32 found tag payload checked

end CertiLean.EndToEnd.CellReplay

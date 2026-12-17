/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Readback

/-! The `getObjTagNat` row of the source model, independently of its frozen predecessor.
These statements concern the model's partial tag summary, not native `lean_obj_tag` behavior. -/

namespace CertiLeanTest.Source.ObjectTagRow

open CertiLean

theorem primBase?_tagConsistency (state : Runtime.State) :
    Source.Model.primBase? `getObjTagNat [.erased, .tagged 0] state = some (state, .tagged 0) :=
  Source.Model.primBase?_of_prim (.objTagNat rfl) rfl rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The tag row still rejects a failed tag read at its exact arity. -/
theorem primBase?_tagFailure (state : Runtime.State) (ignored value : Runtime.Value)
    (failed : Source.Model.objectTag? state value = none) :
    Source.Model.primBase? `getObjTagNat [ignored, value] state = none := by
  change (Source.Model.objectTag? state value).map (fun tag => (state, Runtime.Value.tagged tag)) = none
  rw [failed]
  rfl

example (state : Runtime.State) (value other : Runtime.Value) :
    Source.Model.primBase? `getObjTagNat [value] state = none ∧
    Source.Model.primBase? `getObjTagNat [value, other, value] state = none := ⟨rfl, rfl⟩

example (state : Runtime.State) (ignored : Runtime.Value) :
    Source.Model.primBase? `getObjTagNat [ignored, .scalar (.uint32 0)] state = none := rfl

example (state : Runtime.State) (ignored : Runtime.Value) (address : Runtime.Address)
    (object : Runtime.HeapObject) (lookup : state.heap address = some object)
    (fields : List Runtime.Value) (words : List UInt64) (bytes : List UInt8)
    (constructor : object.payload = .constructor fields words bytes) :
    Source.Model.primBase? `getObjTagNat [ignored, .heap address] state =
      some (state, .tagged object.header.tag) := by
  change (Source.Model.objectTag? state (.heap address)).map
    (fun tag => (state, Runtime.Value.tagged tag)) = _
  simp only [Source.Model.objectTag?, lookup, Option.bind_some, constructor, Option.map_some]
  rfl

end CertiLeanTest.Source.ObjectTagRow

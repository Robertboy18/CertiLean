/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Covered.Cases

/-!
# Constructor values of the locals of object type

`ConstructorsTagged` asks every local to hold a constructor value, so it fails in every state with a
local that holds an unboxed scalar, such as the result of a scalar field read
`let y := sproj[n, k] x` (`Runtime.ScalarProjection` gives `.scalar`). `ObjectsTagged context` asks
it only of the locals of object type in `context` and of the object fields.

* `ConstructorsTagged.objectsTagged`: `ConstructorsTagged` gives `ObjectsTagged`.
* `ObjectsTagged.write`: writing a value that is a constructor value when the written local has
  object type keeps `ObjectsTagged`.
* `ObjectsTagged.write_scalarLocal`: writing any value to a local of no object type
  (`ScalarLocal`) keeps `ObjectsTagged`.
* `ObjectsTagged.write_projection`: writing an object field read by a projection keeps it.
* `ObjectsTagged.objectLocalsBoxed`: no local of object type holds an unboxed scalar
  (`ObjectLocalsBoxed`, for every list of locals).

They hold for every context, state, local and value.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean
open CertiLean.EmitC

/-- `ObjectsTagged context state`: every local of object type in `context` that has a value in
`state`, and every object field of a constructor object of its heap, holds a constructor value. -/
structure ObjectsTagged (context : Direct.Context) (state : CertiLean.Runtime.State) :
    Prop where
  /-- Every local of object type holds a constructor value. -/
  locals : ∀ ⦃fvarId : FVarId⦄ ⦃value : CertiLean.Runtime.Value⦄ ⦃type : Expr⦄,
    state.read fvarId = some value → context.localType fvarId = some type →
      Direct.isObjectType type = true → ObjectTagDiscriminant state value
  /-- Every object field of a constructor object holds a constructor value. -/
  fields : ∀ ⦃address : CertiLean.Runtime.Address⦄ ⦃object : CertiLean.Runtime.HeapObject⦄
      ⦃objectFields : List CertiLean.Runtime.Value⦄ ⦃usizeFields : List UInt64⦄
      ⦃scalarBytes : List UInt8⦄,
    state.heap address = some object →
      object.payload = .constructor objectFields usizeFields scalarBytes →
        ∀ value ∈ objectFields, ObjectTagDiscriminant state value

/-- Every local holding a constructor value gives `ObjectsTagged`, for every context. -/
theorem ConstructorsTagged.objectsTagged {context : Direct.Context}
    {state : CertiLean.Runtime.State} (tagged : ConstructorsTagged state) :
    ObjectsTagged context state where
  locals _ _ _ read _ _ := tagged.locals read
  fields := tagged.fields

/-- Writing `value` to `written` keeps `ObjectsTagged` when `value` is a constructor value in case
`written` has object type (`valueTagged`): the write keeps the heap and every other local. -/
theorem ObjectsTagged.write {context : Direct.Context} {state : CertiLean.Runtime.State}
    {written : FVarId} {value : CertiLean.Runtime.Value} (tagged : ObjectsTagged context state)
    (valueTagged : ∀ ⦃type : Expr⦄, context.localType written = some type →
      Direct.isObjectType type = true → ObjectTagDiscriminant state value) :
    ObjectsTagged context (state.write written value) where
  locals fvarId found type read lookup objectType := by
    rw [CertiLean.Runtime.State.read_write] at read
    split at read
    · rename_i same
      cases read
      obtain ⟨name⟩ := fvarId
      obtain ⟨writtenName⟩ := written
      dsimp only at same
      subst same
      exact (valueTagged lookup objectType).of_heap_eq (by rfl)
    · exact (tagged.locals read lookup objectType).of_heap_eq (by rfl)
  fields _ _ _ _ _ lookup constructor value member :=
    (tagged.fields lookup constructor value member).of_heap_eq (by rfl)

/-- Writing any value to a local of no object type (`ScalarLocal`) keeps `ObjectsTagged`. -/
theorem ObjectsTagged.write_scalarLocal {context : Direct.Context}
    {state : CertiLean.Runtime.State} {written : FVarId} {value : CertiLean.Runtime.Value}
    (tagged : ObjectsTagged context state) (scalarLocal : ScalarLocal context written) :
    ObjectsTagged context (state.write written value) :=
  tagged.write fun _ lookup objectType => by
    rw [scalarLocal _ lookup] at objectType
    cases objectType

/-- Writing an object field read by a projection keeps `ObjectsTagged`: the field holds a
constructor value (`ObjectsTagged.fields`). -/
theorem ObjectsTagged.write_projection {context : Direct.Context}
    {state : CertiLean.Runtime.State} {written : FVarId} {index : Nat}
    {object result : CertiLean.Runtime.Value} (tagged : ObjectsTagged context state)
    (projection : CertiLean.Runtime.ObjectProjection index object state state result) :
    ObjectsTagged context (state.write written result) := by
  cases projection with
  | constructor lookup payload field =>
      exact tagged.write fun _ _ _ => tagged.fields lookup payload _ (List.mem_of_getElem? field)

/-- No local of object type holds an unboxed scalar at `ObjectsTagged`: a constructor value is no
scalar. -/
theorem ObjectsTagged.objectLocalsBoxed {context : Direct.Context} {owned : List FVarId}
    {state : CertiLean.Runtime.State} (tagged : ObjectsTagged context state) :
    ObjectLocalsBoxed context owned state := by
  intro _ _ type _ read lookup
  cases objectType : Direct.isObjectType type
  · rfl
  · cases tagged.locals read lookup objectType

end CertiLean.CompCert.V318.Concrete.Runtime

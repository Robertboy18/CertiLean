/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Tactic.Certify.Debug.PrintSource

/-!
# The asserted IO result and its owned reference

Lean 4.37.0 `lean.h:3305` tests the packed tag for zero.
The subsequent `lean_dec` at `object.cpp:2933` consumes the reference,
including the last-reference case.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Debug

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation
open CertiLean.EndToEnd

namespace Print

/-- The target IO result passes `lean_io_result_is_ok` at its actual address. -/
def TagZero (memory : Memory.State) (word : Value) : Prop :=
  ∃ block, word = .pointer block Offset.zero ∧
    Memory.dereference ScalarClight.signedIntType memory block Layout.packedHeaderOffset
      (.bits .i32 .unsigned 24 8) (.int 0)

/-- The returned constructor's own tag supplies the target assertion.
Its fields and reference count are still present when the release starts. -/
theorem drop {ids : ProjectionHeaderClight.Identifiers}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {reserved : Block → Prop} {allocation : BlockAllocation}
    {state later : CertiLean.Runtime.State} {memory : Memory.State}
    {result : SourceValue} {word : Value}
    (releases : ReleasesObjects good)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (held : good allocation state memory)
    (related : allocation.ValueRelation result word)
    (ok : Ok state result)
    (release : CertiLean.Runtime.SynchronousRelease [result] state [] later) :
    TagZero memory word ∧ ∃ out, Contract.DecrementWord memory word out ∧
      StepsTo good ids reserved allocation memory allocation later out := by
  obtain ⟨address, object, rfl, found, payload, tag⟩ := ok
  refine ⟨?_, releases.exists_decrementWord relation held related trivial release⟩
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
  have read := (relation.constructors address object _ _ _ found payload).layout.tagRead
  rw [tag] at read
  exact ⟨_, rfl, read⟩

end Print

end CertiLean.CompCert.V318.Concrete.Runtime.Debug

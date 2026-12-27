/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.MixHash
public import CertiLean.Contract.Rows.Inline.Row
public import CertiLean.Contract.Rows.Inline.Sample
public import CertiLean.Runtime.Header.Inline.Run

/-!
# The claims of the bodies of `lean.h` that call nothing

A `static inline` function whose body calls no other function computes its result from its arguments
and the memory that they point to, and a call of it changes no block of the caller.
`clightCallRunAt_of_returns` turns such a call into the run that `Refines` asks for, at every
invariant that a step keeping every block keeps. `refines_mixHash` is the claim of
`lean_uint64_mix_hash` and `lean_uint32_mix_hash`. The Lean functions `mixHash` and `mixHash32` are
`opaque`, so their source step is the transcription of the body in Lean
(`CertiLean.EmitC.ToClight.mixHash64`, `mixHash32`), and the claim says that the C function computes
it.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline (Computes Returned)
open CertiLean.EmitC
open CertiLean.Source.Model (HashWord NumberOp)

/-- **A call that changes no block of the caller and no source state.** Let the call of `function`
on every list of values related to `arguments`, from every memory related to `state` where `good`
holds, return a value that every later world relates to `result`, in a memory that keeps the
existing blocks (`returns`). Then the source step from `state` to itself with the result `result`
has a `ClightCallRunAt good` of `function`, for every invariant `good` that such a step keeps
(`keeps`). -/
theorem clightCallRunAt_of_returns {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (keeps : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃memory laterMemory : Memory.State⦄,
      AllocationStateRelation ids reserved allocation state memory → good allocation state memory →
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          good laterAllocation state laterMemory)
    (returns : ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄
      ⦃values : List Value⦄,
      AllocationStateRelation ids reserved allocation state memory → good allocation state memory →
        allocation.ArgumentsRelation arguments values →
          Returned program runtime function values memory fun _ value =>
            ∀ later : BlockAllocation, allocation.Extends later → later.ValueRelation result value)
    (typed : resultTyped result) :
    ClightCallRunAt good program runtime ids function resultTyped arguments state state result := by
  intro reserved allocation memory values caller callerLocals callerTemps continuation temporary
    relation holds valid related _
  obtain ⟨value, finalMemory, preserved, relates, run⟩ := returns relation holds related
  obtain ⟨traces, steps⟩ := run caller temporary callerLocals callerTemps continuation
  obtain ⟨later, extension, _, laterRelation⟩ := relation.preserveTarget preserved
  exact ⟨value, finalMemory, later, traces, steps, extension,
    preserved.preservesReservedBlocks valid, laterRelation,
    keeps relation holds extension preserved, relates later extension, typed⟩

/-- The C code of a hash function, which calls nothing. -/
def mixHashCode (w : HashWord) : Code where
  symbol := w.symbol
  function := Contract.MixHash.body LP64ClightContext.sourceIdentifier w

/-- **`lean_uint64_mix_hash` and `lean_uint32_mix_hash` compute the source steps of `mixHash` and
`mixHash32`** on every pair of words. -/
@[inline_family HashWord.all HashWord.name]
theorem refines_mixHash (w : HashWord) :
    Refines (NumberOp.table.Step (.mixHash w)) MpzTied (mixHashCode w) where
  run := by
    intro program _ ids runtime ghost entry route _ _ arguments state finalState result taken
    obtain ⟨a, b, rfl, rfl, rfl⟩ := taken
    refine clightCallRunAt_of_returns (MpzTied.of_preservesExistingBlocks route.framed)
      (fun _ _ memory _ _ _ related => ?_) trivial
    have words : Source.RowKind.words? [w.kind, w.kind] [w.scalar a, w.scalar b] =
        some (a, b, ()) := by cases w <;> rfl
    obtain rfl := Header.argumentValues_of_words? words related
    exact (Contract.MixHash.Call.computes (program := program) (runtime := runtime)
      LP64ClightContext.sourceIdentifier_injective (w := w) (memory := memory)
      ⟨a, b, rfl, rfl, rfl⟩).1.returned memory fun _ later _ =>
        Header.scalarValue_related later _ _
  foreign := by simp [mixHashCode]
  covered := by
    refine Sample.covers (by cases w <;> decide +kernel) (by cases w <;> decide +kernel)
      Sample.mpzTied ?_
    cases w
    · exact ⟨[.scalar (.uint64 0), .scalar (.uint64 0)], _, _,
        ⟨(0 : UInt64), (0 : UInt64), rfl, rfl, rfl⟩, by passes⟩
    · exact ⟨[.scalar (.uint32 0), .scalar (.uint32 0)], _, _,
        ⟨(0 : UInt32), (0 : UInt32), rfl, rfl, rfl⟩, by passes⟩

end CertiLean.Tactic.Header.Inline

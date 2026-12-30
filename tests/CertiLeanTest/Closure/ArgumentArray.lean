/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Simulation.Concrete.Closure.ArrayEntry
import CertiLean.Tactic.Axioms

/-! # The actual boxed entry of the seventeen-argument example

`first._boxed` is emitted and lowered in `Concrete.Laws.SeventeenArguments`.
Here the caller prepares all seventeen words. They are read by the
generated prologue, and every named parameter contains the prescribed
word when control reaches the body.
-/

namespace CertiLeanTest.Closure.ArgumentArray

open Lean Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.ArgumentArray
open CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

private theorem arity : declaration.params.size = 17 := by decide +kernel

private theorem unique : (declaration.params.toList.zipIdx.map parameterId).Nodup := by
  decide +kernel

/-- The actual lowered wrapper copies all the arguments, including the
seventeenth. No assumption about the contents of the caller's memory
or the state of uninitialized locals is needed. -/
theorem copies (program : CheckedProgram) (runtime : Runtime.Interface) (before : Memory.State)
    (source : Nat → SourceValue) (values : Nat → Value) (blocks : SourceAddress → Block)
    (relation : ∀ i < 17, ValueRelation blocks (source i) (values i))
    (objects : ∀ i < 17, CertiLean.Runtime.Value.IsObject (source i)) :
    ∃ prepared locals initial body,
      prepare before values 17 = some prepared ∧
      Loaded prepared values locals declaration.params.toList.zipIdx initial body ∧
      Prefix before values 17 17 body ∧
      ∃ freed, body.free before.nextBlock 0 (bytes 17) = some freed ∧
        before.PreservesExistingBlocks freed := by
  obtain ⟨placement, eq⟩ := placementOfLowering (program := program) (runtime := runtime)
    boxedEntryEmission lowerFunction_eq .stop
  have emission : BoxedEntryEmission
      { context with currentFunction := declaration.name, currentParameters := declaration.params }
      context declaration LP64ClightContext.context placement.definition info code
      (LP64ClightContext.sourceIdentifier "_args") argumentType := by
    rw [eq]
    exact boxedEntryEmission
  rw [← arity] at relation objects ⊢
  obtain ⟨prepared, locals, _, initial, _, body, stored, _, ready, assigned, _⟩ :=
    startRepresented placement rfl emission lowered_namesNodup unique
      (by rw [arity]; decide) before relation objects
  have saved := ready.extend assigned.kept
  exact ⟨prepared, locals, initial, body, stored, assigned, saved, saved.release⟩

/-- Distinct tagged words in the first sixteen slots and a pointer in
the last one reach the actual Clight locals without overwriting the first. -/
theorem mixed (program : CheckedProgram) (runtime : Runtime.Interface) (before : Memory.State)
    (address : SourceAddress) (block : Block) :
    ∃ current : Memory.State, ∃ first last : Block,
      first ≠ last ∧ current.load .int64 first 0 = some (.long (taggedWord 0)) ∧
      current.load .int64 last 0 = some (.pointer block Offset.zero) ∧
      before.PreservesExistingBlocks current := by
  let source : Nat → SourceValue := fun i => if i = 16 then .heap address else .tagged i
  let values : Nat → Value := fun i =>
    if i = 16 then .pointer block Offset.zero else .long (taggedWord i)
  have relation : ∀ i < 17, ValueRelation (fun _ => block) (source i) (values i) := by
    intro i below
    by_cases last : i = 16
    · simp only [source, values, ite_eq_left last]
      exact .heap address
    · simp only [source, values, ite_eq_right last]
      exact .tagged i (Nat.lt_trans below (by decide +kernel))
  obtain ⟨_, _, _, body, _, copied, ready, _⟩ :=
    copies program runtime before source values (fun _ => block) relation
      (fun i _ => by unfold source; split <;> trivial)
  have member (i : Nat) (h : i < 17) : ∃ p, (p, i) ∈ declaration.params.toList.zipIdx := by
    have valid : i < declaration.params.toList.zipIdx.length := by simpa [arity] using h
    have mem := List.getElem_mem valid
    simp only [List.getElem_zipIdx, Nat.zero_add] at mem
    exact ⟨_, mem⟩
  obtain ⟨_, one⟩ := member 0 (by decide)
  obtain ⟨_, two⟩ := member 16 (by decide)
  obtain ⟨first, _, read₁⟩ := copied.read _ one
  obtain ⟨last, _, read₂⟩ := copied.read _ two
  refine ⟨body, first, last, ?_, read₁, read₂, ready.preserve⟩
  intro same
  subst last
  have impossible := Option.some.inj (read₁.symm.trans read₂)
  simp [values] at impossible

/-- Two unequal arguments cannot both be recovered from the same local. -/
theorem noAlias {prepared initial body : Memory.State} {values : Nat → Value}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {entries : List (Param .impure × Nat)} {left right : Param .impure × Nat}
    (one : left ∈ entries) (two : right ∈ entries) (alias : parameterId left = parameterId right)
    (different : values left.2 ≠ values right.2) :
    ¬ Loaded prepared values locals entries initial body := by
  intro copied
  obtain ⟨b, first, load₁⟩ := copied.read left one
  obtain ⟨c, second, load₂⟩ := copied.read right two
  rw [alias] at first
  cases Option.some.inj (first.symm.trans second)
  exact different (Option.some.inj (load₁.symm.trans load₂))

/-- At the original block-and-offset convention the generalized
initialization proof gives the original invariant after every store
outside the argument array. -/
theorem pointerStore {m : ClightSemantics.Model} {ctx : ToClight.Context}
    {array localBlock : m.Block} {start dst : m.Offset} {count : Nat}
    {values : Nat → m.Block × m.Offset} {before after : m.Memory} {v : m.Value}
    (laws : ClightSemantics.PointerMemoryLaws m)
    (ready : ArgumentWords.pointers.Initialized m ctx count array start values before)
    (apart : localBlock ≠ array)
    (store : m.assign (ToClight.pointerType ctx.leanObjectType)
      before localBlock dst m.fullBitfield v after) :
    InitializedBoxedArgumentArray m ctx count array start values after :=
  InitializedBoxedArgumentArray.preservedByPointerAssignment laws ready apart store

-- A truncated 32-bit scalar is not a Lean object argument on LP64.
example : ¬ Scalar.CanonicalFor (.pointer .void {}) (.int 1) := by
  simp [Scalar.CanonicalFor]

#assert_axioms copies mixed noAlias pointerStore startRepresented placementOfLowering loaded Prefix.dereference
  Prefix.release GeneratedBoxedArgumentDestinationLocals.existsStoreResources

end CertiLeanTest.Closure.ArgumentArray

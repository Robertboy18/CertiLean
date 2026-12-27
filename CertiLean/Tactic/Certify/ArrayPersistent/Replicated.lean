/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Tagged.Publication
public import CertiLean.Source.Claim.ArrayCall

/-!
# Source execution that builds a replicated array

The first of two source executions of checked initializer calls: from the empty source state,
`Array.replicate` of a scalar constructor allocates an array at address 0, the only object, with a
positive count (`literal`), and `lean_mark_persistent` of it gives the state in which the second
execution starts (`markArray`, `arrayPersistent`). The second execution, which builds a record
containing the array, is in `CertiLean.Tactic.Certify.ArrayPersistent.Wrapped`.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Replicated

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime
open TaggedPublication

/-- Values used by the source literal and the publication walk. -/
def elements (n tag : Nat) : List SourceValue := List.replicate n (.tagged tag)

/-- The state after allocating, in the empty source state `source`, the array object of capacity `n` holding
`elements n tag`, with count `singleThreaded 1`, at address 0. -/
def allocated (n tag : Nat) :=
  (source.allocate (Source.Model.arrayObject n (elements n tag))).1

/-- `allocated n tag` with the array at address 0 replaced by the same array with count `uncounted`. -/
def marked (n tag : Nat) :=
  (allocated n tag).replaceObject 0
    ((Source.Model.arrayObject n (elements n tag)).withReferences .uncounted)

private theorem skipTags (n tag : Nat) (state : CertiLean.Runtime.State) :
    CertiLean.Runtime.MarkPersistentRun (elements n tag) state [] state := by
  unfold elements
  induction n with
  | zero => exact .refl [] state
  | succ n ih =>
    rw [List.replicate_succ]
    exact .tail (.tagged _ _ _) ih

/-- `lean_mark_persistent` of the array at address 0 takes `allocated n tag` to `marked n tag`: it marks the
array and then pops its `n` tagged elements. -/
theorem markArray (n tag : Nat) :
    CertiLean.Runtime.MarkPersistent (.heap 0) (allocated n tag) (marked n tag) := by
  refine .tail (.mark (object := Source.Model.arrayObject n (elements n tag))
    (children := elements n tag) rfl (by intro h; cases h) rfl) ?_
  rw [List.append_nil, elements, List.reverse_replicate]
  exact skipTags n tag _

/-- In `marked n tag`, address 0 holds an object with count `uncounted`. -/
theorem arrayPersistent (n tag : Nat) : (marked n tag).Persistent (.heap 0) := by
  intro a eq
  cases eq
  exact ⟨_, rfl, rfl⟩

/-- Every object of the heap of `allocated n tag` is an array object. -/
theorem arrayKinds (n tag : Nat) {a o} (lookup : (allocated n tag).heap a = some o) :
    ∃ size cap fields, o.payload = .array size cap fields := by
  simp [allocated, source, GroundStatics.initialSource, GroundStatics.initialSourceOf,
    CertiLean.Runtime.State.allocate, CertiLean.Runtime.Heap.insert] at lookup
  obtain ⟨_, rfl⟩ := lookup
  exact ⟨_, _, _, rfl⟩

/-- The source execution needed by the counted array module. -/
def Literal (input : Input) (n tag : Nat) : Prop :=
  ∃ final, Exec (CertiLean.Runtime.model
      (Source.Model.prims.withArrayCalls.closeCalls [input.declaration]))
    .empty (Source.Model.enter source) input.code (.returned (.heap 0) final) ∧
    Source.Model.leave source final = allocated n tag

/-- If `input.code` is `let first := info []` for a scalar constructor `info`, then `let size := n` for a `Nat`
literal `n`, then `let result := Array.replicate _ size first`, then `return result`, where `first` and `size` have
distinct names and `24 + 8 * n < 2 ^ 64`, then `Literal input n info.cidx` holds. -/
theorem literal (input : Input) (first size result : LetDecl .impure) (info : CtorInfo) (n : Nat)
    (code : input.code = .let first (.let size (.let result (.return result.fvarId))))
    (value : first.value = .ctor info #[])
    (length : size.value = .lit (.nat n))
    (call : result.value = .fap ``Array.replicate
      #[.erased, .fvar size.fvarId, .fvar first.fvarId])
    (scalar : info.isScalar = true)
    (apart : first.fvarId.name ≠ size.fvarId.name)
    (fits : 24 + 8 * n < 2 ^ 64) : Literal input n info.cidx := by
  let tag := CertiLean.Runtime.Value.tagged info.cidx
  let start := Source.Model.enter source
  let one := start.write first.fvarId tag
  let two := one.write size.fvarId (.tagged n)
  let array := Source.Model.arrayObject n (elements n info.cidx)
  let later := (two.allocate array).1
  unfold Literal
  rw [code]
  refine ⟨later.write result.fvarId (.heap 0), ?_, rfl⟩
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨start, tag, ?_, ?_⟩
  · rw [value]
    refine .constructor .nil ?_
    change CertiLean.Runtime.ConstructorAllocation info [] start start tag
    simp [CertiLean.Runtime.ConstructorAllocation, scalar, tag]
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨one, .tagged n, ?_, ?_⟩
  · rw [length]
    exact .literal (.natImmediate (by rw [CertiLean.Runtime.smallNatBound_lean64]; omega))
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨later, .heap 0, ?_, ?_⟩
  · rw [call]
    refine .fullApply (values := [CertiLean.Runtime.Value.erased,
      CertiLean.Runtime.Value.tagged n, tag]) ?_ ?_
    · refine .cons .erased (.cons (.fvar ?_) (.cons (.fvar ?_) .nil)) <;>
        simp [CertiLean.Runtime.model, one, CertiLean.Runtime.State.read,
          CertiLean.Runtime.State.write, apart]
    · apply Source.closedCall_prim
      apply (Source.Model.call_withArrayCalls_prims .replicate).mpr
      exact ⟨.erased, n, tag, later, rfl, fits, trivial,
        .inl ⟨_, rfl⟩, rfl, .taggedChecked _ _ _⟩
  exact .return (read_write_of_name_eq rfl)

end CertiLean.EndToEnd.Closing.Replicated

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.ArrayPersistent.Replicated

/-! # Constructing a record with a scalar field and a previously published array -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Replicated

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318.Concrete.Runtime

/-- The constructor object of `info` with the object fields `.tagged k` and the pointer to address 0, the array,
with count `singleThreaded 1`. -/
def record (info : CtorInfo) (k : Nat) :=
  CertiLean.Runtime.HeapObject.initialConstructor info [.tagged k, .heap 0]

/-- The state `marked n tag` after allocating `record info k`, at address 1. -/
def wrapped (n tag : Nat) (info : CtorInfo) (k : Nat) :=
  ((marked n tag).allocate (record info k)).1

/-- `wrapped n tag info k` with the record at address 1 replaced by the same record with count `uncounted`. -/
def sealedRecord (n tag : Nat) (info : CtorInfo) (k : Nat) :=
  (wrapped n tag info k).replaceObject 1 ((record info k).withReferences .uncounted)

/-- The first visit clears the record. The array already has a zero count. -/
theorem markRecord (n tag : Nat) (info : CtorInfo) (k : Nat) :
    CertiLean.Runtime.MarkPersistent (.heap 1) (wrapped n tag info k)
      (sealedRecord n tag info k) := by
  refine .tail (.mark (object := record info k) (children := [.tagged k, .heap 0])
    rfl (by intro h; cases h) rfl) ?_
  exact .tail (.persistent (object :=
    (Source.Model.arrayObject n (elements n tag)).withReferences .uncounted) rfl rfl)
    (.tail (.tagged _ _ _) (.refl _ _))

/-- In `sealedRecord n tag info k`, address 1 holds an object with count `uncounted`. -/
theorem recordPersistent (n tag : Nat) (info : CtorInfo) (k : Nat) :
    (sealedRecord n tag info k).Persistent (.heap 1) := by
  intro a eq
  cases eq
  exact ⟨_, rfl, rfl⟩

/-- Every object of the heap of `wrapped n tag info k` whose count is not `uncounted` is a constructor object: only
the record at address 1 has such a count. -/
theorem recordKinds (n tag : Nat) (info : CtorInfo) (k : Nat) {a o}
    (lookup : (wrapped n tag info k).heap a = some o) (live : o.header.references ≠ .uncounted) :
    ∃ fields us bytes, o.payload = .constructor fields us bytes := by
  change (if a = 1 then some (record info k) else (marked n tag).heap a) = some o at lookup
  split at lookup
  · cases lookup
    exact ⟨_, _, _, rfl⟩
  · change (if a = 0 then some ((Source.Model.arrayObject n (elements n tag)).withReferences
      .uncounted) else (allocated n tag).heap a) = some o at lookup
    split at lookup
    · cases lookup; exact (live rfl).elim
    · rename_i ne
      change (if a = 0 then _ else none) = some o at lookup
      simp [ne] at lookup

/-- The constructor initializer runs in the warm table of the array alone. -/
def Wrap (input : Input) (read : input.ObjectColdRead) (n tag : Nat)
    (info : CtorInfo) (k : Nat) : Prop :=
  let P := [input.declaration]
  let stored := tablesStored [] [read.entry] (fun _ => .heap 0)
  ∃ final, Exec (CertiLean.Runtime.model
    ((Source.Model.prims.withWarmCells stored).closeCallsAt (GlobalInfo.ofDecls P) P))
      .empty (Source.Model.enter (marked n tag)) input.code (.returned (.heap 1) final) ∧
    Source.Model.leave (marked n tag) final = wrapped n tag info k

/-- If `input.code` binds the once read `read.declaration` (`read.name` applied to no arguments), then
`let size := k` for a `Nat` literal `k`, then an `inc` of the read value by `amount` with its `persistent` flag set,
then binds `result` to the non-scalar constructor `info` of `size` and the read value, then returns `result`, where the
read and `size` have distinct names and `k < 2 ^ 63`, then `Wrap input read n tag info k` holds. The read returns the
persistent array at address 0, and an `inc` with the `persistent` flag set leaves the state unchanged. -/
theorem wrap (input : Input) (read : input.ObjectColdRead) (n tag : Nat)
    (size result : LetDecl .impure) (info : CtorInfo) (k amount : Nat) (check : Bool)
    (code : input.code = .let read.declaration (.let size
      (.inc read.declaration.fvarId amount check true (.let result (.return result.fvarId)))))
    (load : read.declaration.value = .fap read.name #[])
    (sizeValue : size.value = .lit (.nat k))
    (value : result.value = .ctor info #[.fvar size.fvarId, .fvar read.declaration.fvarId])
    (boxed : info.isScalar = false)
    (apart : read.declaration.fvarId.name ≠ size.fvarId.name)
    (small : k < 2 ^ 63) : Wrap input read n tag info k := by
  let start := Source.Model.enter (marked n tag)
  let one := start.write read.declaration.fvarId (.heap 0)
  let two := one.write size.fvarId (.tagged k)
  let later := (two.allocate (record info k)).1
  have found := tablesStored_of_cell (pointers := []) (entry := read.entry)
    (value := fun _ => .heap 0) (List.mem_singleton_self read.entry)
  change tablesStored [] [read.entry] (fun _ => .heap 0) read.name = some (.heap 0) at found
  have prior : two.read read.declaration.fvarId = some (.heap 0) := by
    simp [two, one, CertiLean.Runtime.State.read, CertiLean.Runtime.State.write, apart]
  unfold Wrap
  rw [code]
  refine ⟨later.write result.fvarId (.heap 1), ?_, rfl⟩
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨start, .heap 0, ?_, ?_⟩
  · rw [load]
    refine .fullApply .nil ?_
    apply Source.closedCall_prim
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_stored found]
    exact .read found (arrayPersistent n tag)
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨one, .tagged k, ?_, ?_⟩
  · rw [sizeValue]
    exact .literal (.natImmediate (by rw [CertiLean.Runtime.smallNatBound_lean64]; omega))
  refine .increment prior (CertiLean.Runtime.Increment.persistent _ _ _ _) ?_
  refine (Exec.let_iff _ _ _ _ _ _).mpr ⟨later, .heap 1, ?_, ?_⟩
  · rw [value]
    refine .constructor (.cons (.fvar (read_write_of_name_eq rfl)) (.cons (.fvar prior) .nil)) ?_
    change CertiLean.Runtime.ConstructorAllocation info [.tagged k, .heap 0] two later (.heap 1)
    rw [CertiLean.Runtime.ConstructorAllocation, boxed]
    rfl
  exact .return (read_write_of_name_eq rfl)

end CertiLean.EndToEnd.Closing.Replicated

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.ArrayPersistent

/-! # The persistence walk on arrays, constructors and atomic objects

Reuse the constructor walk verbatim for tagged values, already marked objects
and constructors. An array takes a distinct branch that clears the count before
reading the size and slots. A counted atomic object has no children.
The disjoint tag checks keep every old run unique.
-/
namespace CertiLean.Tactic.Certify.ArrayCall

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The three runtime object tags whose payload contains no object pointers. -/
def atomTag (word : UInt32) : Prop :=
  let tag := Memory.extractBitfield .i32 .unsigned 24 8 word
  tag = UInt32.ofNat LeanHeader.constants.scalarArrayTag ∨
    tag = UInt32.ofNat LeanHeader.constants.stringTag ∨
    tag = UInt32.ofNat LeanHeader.constants.mpzTag

/-- All atomic tags lie above the constructor and array ranges. -/
private theorem atomTag.large {word : UInt32} (tag : atomTag word) :
    246 < (Memory.extractBitfield .i32 .unsigned 24 8 word).toNat := by
  rcases tag with eq | eq | eq <;> rw [eq] <;> decide

/-- One iteration of the worklist, including arrays and atomic objects. -/
inductive MarkStep (input : Clight.ProgramInput) :
    List Value → Memory.State → List Value → Memory.State → Prop where
  | base {xs m ys n} (step : MarkPersistentMemoryStep input xs m ys n) :
      MarkStep input xs m ys n
  | array {block : Block} {rest next : List Value} {memory marked : Memory.State}
      {count word : UInt32}
      (counted : memory.load .int32 block 0 = some (.int count)) (nonzero : count ≠ 0)
      (heap : ∀ identifier, (Global.ofProgram input).findSymbol identifier ≠ some block)
      (header : memory.load .int32 block 4 = some (.int word))
      (tag : Memory.extractBitfield .i32 .unsigned 24 8 word =
        UInt32.ofNat LeanHeader.constants.arrayTag)
      (store : memory.store .int32 block 0 (.int 0) = some marked)
      (push : pushArrayChildren marked block rest = some next) :
      MarkStep input (.pointer block Offset.zero :: rest) memory next marked
  | atom {block : Block} {rest : List Value} {memory marked : Memory.State}
      {count word : UInt32}
      (counted : memory.load .int32 block 0 = some (.int count)) (nonzero : count ≠ 0)
      (heap : ∀ identifier, (Global.ofProgram input).findSymbol identifier ≠ some block)
      (header : memory.load .int32 block 4 = some (.int word))
      (tag : atomTag word)
      (store : memory.store .int32 block 0 (.int 0) = some marked) :
      MarkStep input (.pointer block Offset.zero :: rest) memory rest marked

/-- A finite sequence permits pausing at an arbitrary suffix of the worklist. -/
inductive MarkRun (input : Clight.ProgramInput) :
    List Value → Memory.State → List Value → Memory.State → Prop where
  | refl (xs m) : MarkRun input xs m xs m
  | tail {xs m ys n zs p} (step : MarkStep input xs m ys n)
      (rest : MarkRun input ys n zs p) : MarkRun input xs m zs p

variable {input : Clight.ProgramInput} {xs ys zs : List Value} {m n p : Memory.State}

/-- The original walk remains valid without any restrictions on its worklist. -/
theorem MarkRun.of_base (run : MarkPersistentMemoryRun input xs m ys n) :
    MarkRun input xs m ys n := by
  induction run with
  | refl => exact .refl _ _
  | tail step _ ih => exact .tail (.base step) ih

/-- A counted special object matches neither a zero-count read nor a constructor read. -/
private theorem noBase {block : Block} {count word : UInt32}
    (counted : m.load .int32 block 0 = some (.int count)) (nonzero : count ≠ 0)
    (header : m.load .int32 block 4 = some (.int word))
    (tag : (Memory.extractBitfield .i32 .unsigned 24 8 word).toNat ≥ 244)
    (step : MarkPersistentMemoryStep input (.pointer block Offset.zero :: xs) m ys n) : False := by
  cases step with
  | persistent read => exact nonzero (Value.int.inj (Option.some.inj (counted.symm.trans read)))
  | mark _ _ _ loaded small =>
    rw [← Value.int.inj (Option.some.inj (header.symm.trans loaded))] at small
    exact Nat.not_lt.mpr tag small

/-- Reading the same header cannot select both the array and atomic paths. -/
private theorem notArray {block : Block} {a b : UInt32}
    (header : m.load .int32 block 4 = some (.int a))
    (tag : Memory.extractBitfield .i32 .unsigned 24 8 a =
      UInt32.ofNat LeanHeader.constants.arrayTag)
    (other : m.load .int32 block 4 = some (.int b))
    (leaf : atomTag b) : False := by
  have large := leaf.large
  rw [← Value.int.inj (Option.some.inj (header.symm.trans other)), tag] at large
  exact (by decide : ¬ 246 < (UInt32.ofNat LeanHeader.constants.arrayTag).toNat) large

/-- Both the updated memory and every slot placed on the stack are determined. -/
theorem MarkStep.deterministic (a : MarkStep input xs m ys n) (b : MarkStep input xs m zs p) :
    ys = zs ∧ n = p := by
  cases a with
  | base old =>
    cases b with
    | base other => exact old.deterministic other
    | array read nz _ header tag => exact (noBase read nz header (by rw [tag]; decide) old).elim
    | atom read nz _ header tag =>
      exact (noBase read nz header (by have := tag.large; omega) old).elim
  | atom read nz _ header tag store =>
    cases b with
    | base old => exact (noBase read nz header (by have := tag.large; omega) old).elim
    | array _ _ _ h t => exact (notArray h t header tag).elim
    | atom _ _ _ _ _ other => exact ⟨rfl, Option.some.inj (store.symm.trans other)⟩
  | array read nz _ header tag store push =>
    cases b with
    | base old => exact (noBase read nz header (by rw [tag]; decide) old).elim
    | atom _ _ _ h t => exact (notArray header tag h t).elim
    | array _ _ _ _ _ store' push' =>
      cases Option.some.inj (store.symm.trans store')
      exact ⟨Option.some.inj (push.symm.trans push'), rfl⟩

/-- Extending the tag coverage preserves the unique final memory of every
terminating run, including any run obtained from the constructor walk. -/
theorem MarkRun.deterministic (a : MarkRun input xs m [] n) (b : MarkRun input xs m [] p) :
    n = p := by
  generalize eq : ([] : List Value) = last at a
  induction a generalizing p with
  | refl =>
    subst eq
    cases b with
    | refl => rfl
    | tail step _ => cases step with | base old => cases old
  | tail step _ ih =>
    subst eq
    cases b with
    | refl => cases step with | base old => cases old
    | tail other rest =>
      obtain ⟨rfl, rfl⟩ := step.deterministic other
      exact ih rest rfl

open CertiLean.Source.Claim

/-- A successful allocation of any capacity can be marked directly, provided
the fresh block is disjoint from global symbols. Marking the result again
is a read-only operation. Both conclusions use the same walk. -/
theorem markEmpty {input : Clight.ProgramInput}
    {memory finalMemory : Memory.State} {arguments : List Value} {result : Value}
    (alloc : Contract.ArrayEmptyAllocates arguments memory result finalMemory)
    (fresh : ∀ id, (Global.ofProgram input).findSymbol id ≠ some memory.nextBlock) :
    ∃ marked, MarkRun input [result] finalMemory [] marked ∧
      MarkRun input [result] marked [] marked := by
  obtain ⟨capacity, _, _, fits, allocated, rfl⟩ := alloc
  obtain ⟨marked, store, kept, read⟩ := clearFreshArray allocated fits
  obtain ⟨_, allocEq, fields, count, _, _⟩ := arrayAllocationMemory_exists memory fits
  rw [allocated] at allocEq
  cases allocEq
  obtain ⟨_, header⟩ := fields.1
  refine ⟨marked, .tail (.array count (by decide) fresh header ?_ store (kept.pushChildren []))
    (.refl _ _), .of_base (read input)⟩
  rw [extractBitfield_setHeaderTagOther _ _ _ (by decide)]

end CertiLean.Tactic.Certify.ArrayCall

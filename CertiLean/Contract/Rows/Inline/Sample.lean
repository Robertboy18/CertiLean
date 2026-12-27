/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.Inline.Claim

/-!
# One memory for the ties of the inline claims

A claim `Refines step tie code` includes `Covers step tie code`: one source step in one memory in
which the tie holds. This module makes one state and one memory for all rows. The state has five
objects with one owner each: an array, a byte array, a float array, a string and a thunk
(`Sample.objects`), and the memory has the blocks that `lean.h` gives them (`Sample.memory`).

* `Sample.relation`: the memory represents the state.
* `Sample.mpzTied`, `Sample.counts`, `Sample.counted`: the ties of the big numbers and of the counts
  hold. The module of each other tie has the proof that it holds here, such as `Sample.tied`.
* `Sample.covers`: a source step from the state whose arguments the C function takes is a call that
  the claim covers.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Runtime (HeapObject SpecialTag stringRuntimeBytes)
open CertiLean.Source.Model (ScalarKind arrayObject NatRep IntRep)

namespace Sample

/-- A scalar array with one element, 0. -/
def scalars (kind : ScalarKind) : HeapObject where
  header := { references := .singleThreaded 1, tag := SpecialTag.scalarArray.encode
              other := kind.width }
  payload := .scalarArray kind.width 1 1 (List.replicate kind.width 0)

/-- The string `"a"`. -/
def string : HeapObject where
  header := { references := .singleThreaded 1, tag := SpecialTag.string.encode, other := 0 }
  payload := .string 2 2 1 [97, 0]

/-- A thunk with the value `box(0)`. -/
def thunk : HeapObject where
  header := { references := .singleThreaded 1, tag := SpecialTag.thunk.encode, other := 0 }
  payload := .thunk (some (.tagged 0)) none

/-- The objects of the sample: the array `#[box(0)]`, a byte array, a float array, a string and a
thunk. Each has one owner. -/
def objects : List HeapObject :=
  [arrayObject 1 [.tagged 0], scalars .byte, scalars .float, string, thunk]

/-- The state with the objects at the addresses 0 to 4. -/
def state : CertiLean.Runtime.State where
  locals := fun _ => none
  heap := fun a => objects[a]?
  next := 5

/-- A store: its chunk, its offset and its value. -/
abbrev Store : Type := Clight.MemoryChunk × Int × Value

/-- The stores that make the objects, one list for each block. -/
def stores : List (List Store) :=
  let start (tag other : UInt32) : List Store :=
    [(.int32, 0, .int 1), (.int32, 4, .int (tag * 0x1000000 + other * 0x10000))]
  [ start 246 0 ++ [(.int64, 8, .long 1), (.int64, 16, .long 1), (.int64, 24, .long 1)],
    start 248 1 ++ [(.int64, 8, .long 1), (.int64, 16, .long 1), (.int8Unsigned, 24, .int 0)],
    start 248 8 ++ [(.int64, 8, .long 1), (.int64, 16, .long 1), (.float64, 24, .float 0)],
    start 249 0 ++ [(.int64, 8, .long 2), (.int64, 16, .long 2), (.int64, 24, .long 1),
      (.int8Unsigned, 32, .int 97), (.int8Unsigned, 33, .int 0)],
    start 251 0 ++ [(.int64, 8, .long 1), (.int64, 16, .long 0)] ]

/-- The memory with the objects in its first blocks. -/
def memory : Memory.State :=
  (stores.foldlM (init := Memory.empty) fun (before : Memory.State) (contents : List Store) => do
    let start ← before.malloc 40
    contents.foldlM (init := start) fun (now : Memory.State) (store : Store) =>
      now.store store.1 before.nextBlock store.2.1 store.2.2).getD Memory.empty

/-- The block of an address. -/
def block : CertiLean.Runtime.Address → Block
  | 0 => .one
  | 1 => .bit0 .one
  | 2 => .bit1 .one
  | 3 => .bit0 (.bit0 .one)
  | _ => .bit1 (.bit0 .one)

/-- The addresses and the blocks. -/
def allocation : BlockAllocation where
  sourceNext := 5
  targetNext := memory.nextBlock
  digits := .witness
  embedding := {
    toBlock := block
    maps_below := fun {a} below => by
      match a, below with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel
    injective_below := fun {a b} left right same =>
      (by decide : ∀ a < 5, ∀ b < 5, block a = block b → a = b) a left b right same }

/-- A property of the five objects at their addresses is one of every object of the state. -/
theorem all {P : CertiLean.Runtime.Address → HeapObject → Prop}
    (array : P 0 (arrayObject 1 [.tagged 0])) (bytes : P 1 (scalars .byte))
    (floats : P 2 (scalars .float)) (text : P 3 string) (lazy : P 4 thunk) :
    ∀ a o, state.heap a = some o → P a o := by
  intro a o found
  match a, found with
  | 0, found | 1, found | 2, found | 3, found | 4, found => cases found; assumption
  | _ + 5, found => cases found

/-- The memory represents the state. -/
theorem relation (ids : ProjectionHeaderClight.Identifiers) :
    AllocationStateRelation ids (fun _ => False) allocation state memory where
  sourceNext_eq := rfl
  targetNext_eq := rfl
  sourceWellFormed := {
    heapBelowNext := all (P := fun a _ => a < 5) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    validObjects := all (P := fun _ o => o.Valid CertiLean.RuntimeLimits.lean64)
      ⟨by simp [arrayObject, CertiLean.Runtime.RefCount.Live], rfl, .inl rfl, by decide, rfl, by
        simp [CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject]⟩
      ⟨by simp [scalars, CertiLean.Runtime.RefCount.Live], rfl, .inl rfl, by decide, by decide, rfl⟩
      ⟨by simp [scalars, CertiLean.Runtime.RefCount.Live], rfl, .inl rfl, by decide, by decide, rfl⟩
      ⟨by simp [string, CertiLean.Runtime.RefCount.Live], rfl, .inl rfl, by decide, by decide, rfl⟩
      ⟨by simp [thunk, CertiLean.Runtime.RefCount.Live], rfl, rfl, trivial, trivial⟩ }
  avoidsReserved := fun _ _ no => no
  constructors := fun a o fields words bytes found payload => by
    revert payload
    exact all (P := fun _ o => o.payload = .constructor fields words bytes → _) nofun nofun nofun
      nofun nofun a o found

/-- The ghost that reads the MPZ objects of the state, of which there are none. -/
noncomputable def ghost : MpzGhost := .withWord allocation state.heap

instance : ghost.Route allocation := MpzGhost.withWord_route _ _

/-- The tie of the big numbers holds. -/
theorem mpzTied : MpzTied ghost allocation allocation state memory :=
  ⟨.refl _, fun a o value _ found payload => by
    revert payload
    exact all (P := fun _ o => o.payload = .mpz value → _) nofun nofun nofun nofun nofun a o found⟩

/-- The count of every object is 1, and writable. -/
theorem counts : CountsReady 0 allocation state memory := by
  have ready {o : HeapObject} (one : o.header.references = .singleThreaded 1) (a : Nat)
      (count : memory.load .int32 (block a) 0 = some (.int 1))
      (writable : memory.validAccess .int32 (block a) 0 .writable = true) :
      (∃ rc : Int32, DecRef.CountAt memory (allocation.embedding a) Offset.zero rc ∧
        o.header.references.Encodes rc) ∧ o.header.references.IncrementFits 0 ∧
        (o.header.references ≠ .uncounted →
          memory.validAccess .int32 (allocation.embedding a) 0 .writable = true) := by
    rw [one]
    exact ⟨⟨1, count, ⟨by decide, by decide⟩⟩, show 1 + 0 < 2 ^ 31 by decide, fun _ => writable⟩
  exact all (P := fun a o => _) (ready rfl 0 (by decide +kernel) (by decide +kernel))
    (ready rfl 1 (by decide +kernel) (by decide +kernel))
    (ready rfl 2 (by decide +kernel) (by decide +kernel))
    (ready rfl 3 (by decide +kernel) (by decide +kernel))
    (ready rfl 4 (by decide +kernel) (by decide +kernel))

/-- The tie of the big numbers with the counts holds. -/
theorem counted : Counted ghost allocation allocation state memory := ⟨counts, mpzTied⟩

/-- The C value of a source value in the sample. -/
def value : CertiLean.Runtime.Value → Value
  | .tagged n => .long (taggedWord n)
  | .heap a => .pointer (block a) Offset.zero
  | .scalar (.uint8 w) => .int w.toUInt32
  | .scalar (.uint16 w) => .int w.toUInt32
  | .scalar (.uint32 w) => .int w
  | .scalar (.uint64 w) | .scalar (.usize w) => .long w
  | .scalar (.floatBits w) => .float w
  | .scalar (.float32Bits w) => .single w

/-- The source value is one that the sample represents: a small number, an object of the state or a
scalar. -/
def shown : CertiLean.Runtime.Value → Bool
  | .tagged n => n < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64
  | .heap a => a < 5
  | .scalar _ => true

/-- The C value represents it. -/
theorem related {v : CertiLean.Runtime.Value} (is : shown v = true) :
    allocation.ValueRelation v (value v) := by
  cases v with
  | tagged n => exact ⟨.tagged n (of_decide_eq_true is), trivial⟩
  | heap a => exact EmbeddedValueRelation.heap_iff.mpr ⟨of_decide_eq_true is, rfl⟩
  | scalar s => cases s <;> exact ⟨by constructor, trivial⟩

/-- The C values represent the arguments. -/
theorem related_all : ∀ {vs : List CertiLean.Runtime.Value}, vs.all shown = true →
    allocation.ArgumentsRelation vs (vs.map value)
  | [], _ => .nil
  | _ :: _, is => by
    rw [List.all_cons, Bool.and_eq_true] at is
    exact .cons (related is.1) (related_all is.2)

/-- The function of `code` takes the C values of the arguments. -/
def Passed (code : Code) (arguments : List CertiLean.Runtime.Value) : Prop :=
  (presentBy code.dropped arguments).all shown = true ∧
    ∀ (program : CheckedProgram) (runtime : Runtime.Interface),
      ArgumentsCasted program runtime memory (code.function.parameters.map Prod.snd)
        ((presentBy code.dropped arguments).map value)

/-- **A source step from the state of the sample is a call that the claim covers**, when the tie
holds in the sample. -/
theorem covers {step : Step} {tie : Tie} {code : Code}
    (names : (code.definitions.map Prod.fst).Nodup) (placed : code.placed = true)
    (tied : tie ghost allocation allocation state memory)
    (call : ∃ arguments finalState result, step arguments state finalState result ∧
      Passed code arguments) : Covers step tie code := by
  obtain ⟨program, within⟩ := Code.exists_in names placed
  obtain ⟨arguments, finalState, result, taken, shown, casted⟩ := call
  exact ⟨program, EndToEnd.dispatcherIds, ghost, allocation, _, allocation,
    memory, arguments, state, finalState, result, _, within, inferInstance, taken, relation _, tied,
    fun _ no => no.elim, related_all shown, casted program⟩

/-- Proves `Passed code arguments` for given arguments. -/
macro "passes" : tactic =>
  `(tactic| exact ⟨by decide +kernel, fun _ _ => by
      repeat first | exact ArgumentsCasted.nil | refine ArgumentsCasted.cons rfl ?_⟩)

/-- The scalar object of 0 is the natural number 0. -/
theorem natZero : NatRep state 0 (.tagged 0) := .inl ⟨by decide, rfl⟩

/-- The scalar object of 0 is the integer 0. -/
theorem intZero : IntRep state 0 (.tagged 0) := .inl ⟨by decide, rfl⟩

end Sample

end CertiLean.Tactic.Header.Inline

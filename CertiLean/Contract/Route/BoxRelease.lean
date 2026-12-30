/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Route.Nodes
public import CertiLean.Simulation.Concrete.Heap.Decrement.Call

/-!
# Dropping scalar boxes during constructor initialization

A heap box has no object fields and at most one word of payload. A pending
constructor of a different layout cannot be that box, even if the caller has
aliases. A final decrement releases just the box. A non-final decrement changes
only a reference count. In either case the pending object's initialized slots
and all other live scalar fields retain their readback.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean CertiLean.EmitC

/-- Layouts disjoint from every successful heap unbox. -/
def outsideBox (info : CtorInfo) : Bool :=
  info.size != 0 || decide (8 < 8 * info.usize + info.ssize)

/-- A local naming a live object. This condition tracks the pending object
through the generic decrement rule, which can erase heap entries. -/
def LiveLocal (x : FVarId) (s : CertiLean.Runtime.State) : Prop :=
  ∃ i o, s.read x = some (.heap i) ∧ s.heap i = some o

/-- A live object at `x` and a distinct constructor with no children at `y`. -/
def SeparateBox (x y : FVarId) (s : CertiLean.Runtime.State) : Prop :=
  ∃ i p j o words bytes, s.read x = some (.heap i) ∧ s.heap i = some p ∧
    s.read y = some (.heap j) ∧ s.heap j = some o ∧
    o.payload = .constructor [] words bytes ∧ i ≠ j

namespace ScalarsBut

variable {x y : FVarId} {info : CtorInfo} {mask : ScalarMask}
    {a : BlockAllocation} {s : CertiLean.Runtime.State} {mem : Memory.State}

/-- The pending object cannot also have the layout of a box. -/
private theorem different {i j : Nat} {o p : SourceHeapObject}
    {fields : List SourceValue} {ws words : List UInt64} {bs bytes : List UInt8}
    (large : outsideBox info = true) (pending : s.heap i = some p)
    (kind : p.payload = .constructor fields ws bs)
    (nf : fields.length = info.size) (nw : ws.length = info.usize) (nb : bs.length = info.ssize)
    (found : s.heap j = some o) (payload : o.payload = .constructor [] words bytes)
    (size : 8 * words.length + bytes.length ≤ 8) : i ≠ j := by
  intro eq
  subst j
  rw [pending] at found
  cases found
  rw [kind] at payload
  cases payload
  simp [outsideBox, ← nf, ← nw, ← nb, Nat.not_lt_of_ge size] at large

/-- The complete scalar relation on other objects suffices for every heap unbox. -/
theorem boxReads (h : ScalarsBut x info mask a s mem) (large : outsideBox info = true) :
    BoxReads a s mem := by
  obtain ⟨i, p, fs, ws, bs, _, pending, kind, nf, nw, nb, _, others⟩ := h
  intro j o words bytes found payload size
  have ne := different large pending kind nf nw nb found payload size
  exact others _ _ _ _ _ ne.symm found payload

/-- An unboxed value with the layout of a scalar box can be dropped independently. -/
theorem separate (h : ScalarsBut x info mask a s mem) (large : outsideBox info = true)
    {j : Nat} {o : SourceHeapObject} {words : List UInt64} {bytes : List UInt8}
    (read : s.read y = some (.heap j)) (found : s.heap j = some o)
    (payload : o.payload = .constructor [] words bytes) (size : 8 * words.length + bytes.length ≤ 8) :
    SeparateBox x y s := by
  obtain ⟨i, p, fs, ws, bs, r, pending, kind, nf, nw, nb, _⟩ := h
  exact ⟨_, _, _, _, _, _, r, pending, read, found, payload,
    different large pending kind nf nw nb found payload size⟩

end ScalarsBut

/-- Releasing a box has no child decrements. Its count may be final, shared,
uncounted or stuck. All cases preserve the pending object. -/
theorem SeparateBox.live {x y : FVarId} {check : Bool} {s t : CertiLean.Runtime.State} {value : SourceValue}
    (separate : SeparateBox x y s) (read : s.read y = some value)
    (step : CertiLean.Runtime.ReferenceDecrement value 1 check false none s t) : LiveLocal x t := by
  obtain ⟨i, p, j, o, ws, bs, r, pending, box, found, payload, ne⟩ := separate
  rw [box] at read
  cases read
  cases step with
  | genericHeap _ release =>
    by_cases final : o.header.references.Final
    · have free : CertiLean.Runtime.SynchronousRelease [.heap j] s [] (s.eraseObject j) :=
        .tail (.final (children := []) found final (by rw [payload]; rfl)) (.refl _ _)
      rw [release.final_unique free]
      refine ⟨i, p, r, ?_⟩
      simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase, ne] using pending
    · cases release.decrementNonfinal_of_not_final found final check none with
      | heap =>
        exact ⟨i, p, r, (CertiLean.Runtime.Heap.insert_other _ _ _ _ ne).trans pending⟩

/-- A decrement of a childless constructor satisfies the checked release condition. -/
theorem SeparateBox.frees {x y : FVarId} {s : CertiLean.Runtime.State}
    {a : BlockAllocation} {mem : Memory.State} (separate : SeparateBox x y s) :
    DecrementFreesAt y a s mem := by
  obtain ⟨_, _, _, _, _, _, _, _, box, found, payload, _⟩ := separate
  intro _ _ read lookup _
  rw [box] at read
  cases read
  rw [found] at lookup
  cases lookup
  exact .inl ⟨[], _, _, payload, by simp [CertiLean.Runtime.KeptFields]⟩

/-- A count write changes only the first four bytes, before all scalar data. -/
theorem ScalarReads.countStore {m : ScalarMask} {fs ws bs} {mem out : Memory.State}
    {b target : Block} {v : Value} (r : ScalarReads m fs ws bs mem b)
    (stored : mem.store .int32 target 0 v = some out) : ScalarReads m fs ws bs out b := by
  by_cases eq : b = target
  · subst target
    constructor
    · intro i w found known
      rw [Memory.State.load_store_other_same_block stored
        (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
      exact r.word i w found known
    · intro i byte found known
      rw [Memory.State.load_store_other_same_block stored
        (by left; simp only [Memory.chunkSize, Int.ofNat_eq_natCast]; omega)]
      exact r.byte i byte found known
  exact r.agrees (Memory.State.store_agreesAt_of_ne eq stored)

namespace ScalarsBut

variable {x : FVarId} {info : CtorInfo} {mask : ScalarMask}
    {a : BlockAllocation} {s : CertiLean.Runtime.State} {mem out : Memory.State}
    {j : Nat} {o : SourceHeapObject}

/-- The stored count and the source count change preserve all readable payloads. -/
theorem decrement {references : CertiLean.Runtime.RefCount}
    (h : ScalarsBut x info mask a s mem) (lookup : s.heap j = some o)
    (effect : DecrementMemory mem (a.embedding j) out) :
    ScalarsBut x info mask a (s.replaceObject j (o.withReferences references)) out := by
  obtain ⟨i, p, fs, ws, bs, r, pending, kind, nf, nw, nb, reads, others⟩ := h
  obtain ⟨_, _, _, _, stored⟩ := effect
  have same : ∃ q, (s.heap.insert j (o.withReferences references)) i = some q ∧
      q.payload = .constructor fs ws bs := by
    by_cases eq : i = j
    · subst i
      rw [lookup] at pending
      cases pending
      exact ⟨_, CertiLean.Runtime.Heap.insert_self .., kind⟩
    exact ⟨_, (CertiLean.Runtime.Heap.insert_other _ _ _ _ eq).trans pending, kind⟩
  obtain ⟨q, found, payload⟩ := same
  refine ⟨i, q, fs, ws, bs, r, found, payload, nf, nw, nb, reads.countStore stored, ?_⟩
  intro l u fields words bytes ne h' kind'
  apply ConstructorScalarRelation.store_int32_zero _ stored
  change (s.heap.insert j (o.withReferences references)) l = some u at h'
  by_cases eq : l = j
  · subst l
    rw [CertiLean.Runtime.Heap.insert_self] at h'
    cases h'
    exact others _ _ _ _ _ ne lookup kind'
  rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ eq] at h'
  exact others _ _ _ _ _ ne h' kind'

/-- Releasing a block different from the pending one preserves partial readback. -/
theorem release {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {low high : Int} (h : ScalarsBut x info mask a s mem)
    (rel : AllocationStateRelation ids reserved a s mem) (lookup : s.heap j = some o)
    (freed : mem.free (a.embedding j) low high = some out)
    (live : LiveLocal x (s.eraseObject j)) :
    ScalarsBut x info mask a (s.eraseObject j) out := by
  obtain ⟨i, p, fs, ws, bs, r, pending, kind, nf, nw, nb, reads, others⟩ := h
  obtain ⟨l, u, read, present⟩ := live
  change s.read x = some (.heap l) at read
  rw [r] at read
  cases read
  have ne : i ≠ j := by
    intro eq
    subst j
    simp [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase] at present
  have agrees : ∀ k v, k ≠ j → s.heap k = some v → mem.AgreesAt out (a.embedding k) :=
    fun k v diff found => Memory.State.free_agreesAt_of_ne
      (fun same => diff (a.embedding.injective_below (rel.heapAddressBelow found)
        (rel.heapAddressBelow lookup) same)) freed
  refine ⟨i, p, fs, ws, bs, r, ?_, kind, nf, nw, nb, reads.agrees (agrees _ _ ne pending), ?_⟩
  · simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase, ne] using pending
  intro k v fields words bytes diff found payload
  have other : k ≠ j := by
    intro eq
    subst j
    simp [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase] at found
  simp only [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase, other,
    ↓reduceIte] at found
  exact (others _ _ _ _ _ diff found payload).ofAgreesAt (agrees _ _ other found)

end ScalarsBut

/-- Generic decrements can erase arbitrary live objects. Their preservation
rule therefore carries conditional readback. For an actual box decrement
`SeparateBox.live` supplies the condition again on exit. -/
def WhileLive (x : FVarId) (p : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (a : BlockAllocation) (s : CertiLean.Runtime.State) (mem : Memory.State) : Prop :=
  LiveLocal x s → p a s mem

namespace WhileLive

variable {ids : ProjectionHeaderClight.Identifiers} {codes : Name → Value}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {x : FVarId} {info : CtorInfo} {mask : ScalarMask}

/-- Target-only frames leave the source local unchanged. -/
theorem preserve (keeps : KeepsPreserveTarget good) :
    KeepsPreserveTarget (WhileLive x good) :=
  fun rel ext frame held live => keeps rel ext frame (held live)

/-- A count change keeps the object and leaves every payload unchanged. -/
theorem decrement :
    KeepsDecrement (WhileLive x (Filling ids codes good x info mask)) := by
  intro _ _ a s t mem out j check known rel step effect held live
  have original : LiveLocal x s := by
    cases step with
    | heap lookup =>
      obtain ⟨i, q, read, present⟩ := live
      by_cases eq : i = j
      · subst i
        exact ⟨_, _, read, lookup⟩
      change (s.heap.insert j _) i = some q at present
      rw [CertiLean.Runtime.Heap.insert_other _ _ _ _ eq] at present
      exact ⟨_, _, read, present⟩
  obtain ⟨_, _, _, start, pending, rest⟩ := held original
  refine ⟨_, _, _, start, ?_, fun p laws h => laws.decrement rel step effect (rest p laws h)⟩
  intro ready
  cases step with
  | heap lookup => exact (pending ready).decrement lookup effect

/-- An erased object is distinct from every surviving pending constructor. -/
theorem release :
    KeepsRelease (WhileLive x (Filling ids codes good x info mask)) := by
  intro _ _ a s mem out j o lo hi rel lookup freed held live
  have original : LiveLocal x s := by
    obtain ⟨i, q, read, present⟩ := live
    by_cases eq : i = j
    · subst i
      exact ⟨_, _, read, lookup⟩
    refine ⟨i, q, read, ?_⟩
    simpa [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase, eq] using present
  obtain ⟨_, _, _, start, pending, rest⟩ := held original
  exact ⟨_, _, _, start, fun ready => (pending ready).release rel lookup freed live,
    fun p laws h => laws.release rel lookup freed (rest p laws h)⟩

end WhileLive

end CertiLean.CompCert.V318.Concrete.Runtime

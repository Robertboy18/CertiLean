/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Contract.CanonicalAnswer
import CertiLean.Contract.MallocGhost
import CertiLean.Tactic.Axioms

/-! # Runtimes that allocate their answers in other orders, with any C++ objects

The C functions do not all allocate the objects of an answer in one order. `lean_io_metadata` allocates the
record of a file before the two times in it, and each time before its seconds; the IO result comes last (Lean
4.37.0, src/runtime/io.cpp:1149-1169). And a function may allocate an object for itself and release it before
it returns, as `lean_uv_tcp_try_accept` does when no connection waits (src/runtime/uv/tcp.cpp:504-526). Then
the next block after the call is another one.

A new handle points to a C++ object that no other live handle has: `lean_io_basemutex_new` makes one with
`new mutex` (src/runtime/mutex.cpp:25-27).

`runtime first pick` has such calls for every row of the table. Each constructor object for which `first`
holds comes before its children, with a block in between that the function allocates for itself and frees. The
others come after their children. A handle that is made in the memory `m` has the C++ object `pick m`.

* `meets`: this runtime meets the contracts of the rows, for every `first` and `pick`, with its own calls as
  the choice `gives.runs`.
* `newLock_fresh`: at `pick := fresh` a new lock has a C++ object that no live object of the memory has.
  `two_locks` makes two locks and keeps both. Both calls are calls of the contract with the same answer.
* `metadata_call`: a call of `lean_io_metadata` in the order of its C code is a call of the contract. It is no
  call of the canonical order, so a contract with that order alone would say nothing about it.
* The last example is a runtime with the calls of the canonical order. It meets the same contracts.
-/

namespace CertiLeanTest.Certify.ForeignOrder

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract
open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall foreignCalls Shape IntSmall)
open CertiLean.Source.Model.ForeignCall (OnPath)

variable {first : Answer → Bool} {pick : Memory.State → Nat} {ghost : MpzGhost} {args : List Value}

/-! ## The order -/

mutual

/-- Build an answer where the constructors with `first` come before their children, each with a block after
it that the function allocates for itself and frees. -/
inductive Ordered (first : Answer → Bool) (pick : Memory.State → Nat) (ghost : MpzGhost) (args : List Value) :
    Answer → Memory.State → Value → Memory.State → Prop
  | leaf {x m v out} (plain : ∀ tag xs area, x ≠ .node tag xs area)
      (built : Builds pick ghost args x m v out) : Ordered first pick ghost args x m v out
  | before {tag xs area m allocated extended freed vs mid} (on : first (.node tag xs area) = true)
      (parent : ConstructorAllocationMemory m allocated tag xs.length 0 area.length)
      (own : allocated.malloc 8 = some extended)
      (gone : extended.mallocFree allocated.nextBlock = some freed)
      (children : OrderedAll first pick ghost args xs freed vs mid) :
      Ordered first pick ghost args (.node tag xs area) m (.pointer m.nextBlock Offset.zero)
        (storeNode m.nextBlock vs area mid)
  | after {tag xs area m vs mid} (off : first (.node tag xs area) = false)
      (children : OrderedAll first pick ghost args xs m vs mid) :
      Ordered first pick ghost args (.node tag xs area) m (.pointer mid.nextBlock Offset.zero)
        (answerRecord tag vs area mid)

/-- Build the answers of a list one after the other. -/
inductive OrderedAll (first : Answer → Bool) (pick : Memory.State → Nat) (ghost : MpzGhost)
    (args : List Value) : List Answer → Memory.State → List Value → Memory.State → Prop
  | nil {m} : OrderedAll first pick ghost args [] m [] m
  | cons {m x xs v vs mid out} (head : Ordered first pick ghost args x m v mid)
      (tail : OrderedAll first pick ghost args xs mid vs out) :
      OrderedAll first pick ghost args (x :: xs) m (v :: vs) out

end

/-- A block that is allocated and freed changes no earlier block. -/
theorem own_kept {m extended freed : Memory.State} {size : Int} (own : m.malloc size = some extended)
    (gone : extended.mallocFree m.nextBlock = some freed) : m.PreservesExistingBlocks freed where
  frontierMonotone := by
    rw [Memory.State.nextBlock_mallocFree gone]
    exact (Memory.State.malloc_preservesExistingBlocks own).frontierMonotone
  agrees b valid := ((Memory.State.malloc_preservesExistingBlocks own).agrees b valid).trans
    (Memory.State.mallocFree_agreesAt_of_ne
      (fun same => absurd (same ▸ valid) (by simp [Memory.State.validBlock])) gone)

mutual

/-- **Every answer that fits is built in this order**, in a memory that the contract allows. -/
theorem exists_ordered (first : Answer → Bool) (pick : Memory.State → Nat) (framed : ghost.Framed) :
    ∀ (x : Answer) {m : Memory.State}, Roomy ghost m → x.Fits →
      (∀ i ∈ x.kept, IsWord (args.getD i (.long (taggedWord 0)))) →
      ∃ v out, Ordered first pick ghost args x m v out ∧ Returned ghost args x m v out ∧
        (x.boxed = true → IsWord v)
  | .node tag xs area, m, room, fits, shares => by
    rw [Answer.kept] at shares
    cases order : first (.node tag xs area) with
    | true =>
      obtain ⟨allocated, parent⟩ :=
        ConstructorAllocationMemory.exists_transition m tag xs.length 0 area.length
      obtain ⟨extended, own⟩ := Memory.State.malloc_exists allocated 8 (by decide)
      have gone := Memory.State.mallocFree_malloc own (by decide) (by decide)
      have between := own_kept own gone
      obtain ⟨vs, mid, children, kept, made, words, count⟩ := exists_orderedAll first pick framed xs
        (room.later (parent.preservesExistingBlocks.trans between)) fits.2.2.2 shares
      exact ⟨_, _, .before order parent own gone children,
        .nodeFirst framed (count.symm ▸ parent) between kept made words, fun _ => .inr ⟨_, _, rfl⟩⟩
    | false =>
      obtain ⟨vs, mid, children, kept, made, words, -⟩ :=
        exists_orderedAll first pick framed xs room fits.2.2.2 shares
      exact ⟨_, _, .after order children, .nodeLast framed area kept made words,
        fun _ => .inr ⟨_, _, rfl⟩⟩
  | .argument i, _, room, fits, shares => leaf first pick framed (.argument i) room fits shares nofun
  | .scalar x, _, room, fits, shares => leaf first pick framed (.scalar x) room fits shares nofun
  | .tagged n, _, room, fits, shares => leaf first pick framed (.tagged n) room fits shares nofun
  | .integer i, _, room, fits, shares => leaf first pick framed (.integer i) room fits shares nofun
  | .natural n, _, room, fits, shares => leaf first pick framed (.natural n) room fits shares nofun
  | .text s, _, room, fits, shares => leaf first pick framed (.text s) room fits shares nofun
  | .bytes capacity data, _, room, fits, shares =>
    leaf first pick framed (.bytes capacity data) room fits shares nofun
  | .array capacity xs, _, room, fits, shares =>
    leaf first pick framed (.array capacity xs) room fits shares nofun
  | .external cls shared, _, room, fits, shares =>
    leaf first pick framed (.external cls shared) room fits shares nofun
where
  /-- Every other object is built as in the canonical order. -/
  leaf (first : Answer → Bool) (pick : Memory.State → Nat) (framed : ghost.Framed) (x : Answer)
      {m : Memory.State} (room : Roomy ghost m) (fits : x.Fits)
      (shares : ∀ i ∈ x.kept, IsWord (args.getD i (.long (taggedWord 0))))
      (plain : ∀ tag xs area, x ≠ .node tag xs area) :
      ∃ v out, Ordered first pick ghost args x m v out ∧ Returned ghost args x m v out ∧
        (x.boxed = true → IsWord v) :=
    have ⟨v, out, built, rest⟩ := exists_builds pick framed x room fits shares
    ⟨v, out, .leaf plain built, rest⟩

/-- The answers of a list are built in this order. -/
theorem exists_orderedAll (first : Answer → Bool) (pick : Memory.State → Nat) (framed : ghost.Framed) :
    ∀ (xs : List Answer) {m : Memory.State}, Roomy ghost m → Answer.AllFit xs →
      (∀ i ∈ Answer.allKept xs, IsWord (args.getD i (.long (taggedWord 0)))) →
      ∃ vs out, OrderedAll first pick ghost args xs m vs out ∧ m.PreservesExistingBlocks out ∧
        (∃ bs, NewBlocks m out bs ∧ MadeAll ghost args out xs bs vs) ∧ (∀ v ∈ vs, IsWord v) ∧
        vs.length = xs.length
  | [], m, _, _, _ =>
    ⟨[], m, .nil, Memory.State.PreservesExistingBlocks.refl m, ⟨[], .nil, .nil⟩, by simp, rfl⟩
  | x :: xs, m, room, fits, shares => by
    rw [Answer.allKept] at shares
    obtain ⟨v, mid, head, ⟨kept, bs, new, shown⟩, word⟩ := exists_ordered first pick framed x room fits.2.1
      fun i inside => shares i (List.mem_append_left _ inside)
    obtain ⟨vs, out, tail, rest, ⟨cs, more, others⟩, words, count⟩ :=
      exists_orderedAll first pick framed xs (room.later kept) fits.2.2
        fun i inside => shares i (List.mem_append_right _ inside)
    refine ⟨v :: vs, out, .cons head tail, kept.trans rest,
      ⟨_, new.append kept rest more, .cons (shown.agrees framed x (new.kept rest)) others⟩, ?_,
      congrArg (· + 1) count⟩
    intro y member
    rcases List.mem_cons.mp member with rfl | member
    · exact word fits.1
    · exact words y member

end

/-! ## The runtime -/

/-- **The runtime whose calls are these**: the functions of all rows build each answer that the row allows in
the order `first` and with the C++ objects of `pick`, and there is no other call. -/
def runtime (first : Answer → Bool) (pick : Memory.State → Nat) (ghost : MpzGhost) : Interface where
  Trace := Unit
  emptyTrace := ()
  externalCall external args m _ v out := ∃ c ∈ foreignCalls, external = (foreignEntry .none c).external ∧
    ∃ inputs x w, Called ghost c inputs x args m w ∧ Ordered first pick ghost args x w v out

/-- **It meets the contracts of all rows**, at all answers, with its own calls. -/
theorem meets (framed : ghost.Framed) (first : Answer → Bool) (pick : Memory.State → Nat)
    (has : ForeignCall → List Answer → Answer → Prop) :
    ContractLayer.IncludesOf (foreignCalls.map (foreignEntry ⟨has, runsOf (runtime first pick ghost)⟩))
      (runtime first pick ghost) ghost :=
  includesOf_foreign fun c inside inputs x _ _ _ w called =>
    have ⟨v, out, built, returned, _⟩ := exists_ordered first pick framed x called.room called.fits
      fun i shared => called.reads.isWord i (List.mem_filter.mp (called.typed.shared i shared)).2
    ⟨v, out, ⟨c, inside, rfl, inputs, x, w, called, built⟩, returned⟩

/-! ## The metadata of a file -/

/-- The order of `lean_io_metadata`: the constructors with scalar fields, which are the record and the times,
come before their children, and the IO result comes last. -/
def scalarsFirst : Answer → Bool
  | .node _ _ area => !area.isEmpty
  | _ => false

def stat : ForeignCall := (foreign_calls% [System.FilePath.metadata])[0]

theorem stat_mem : stat ∈ foreignCalls := .tail _ (.tail _ (.head _))

/-- An empty file from the first second of 1970. -/
def file : Answer := .metadata ⟨0, 0⟩ ⟨0, 0⟩ 0 0 0

private theorem record_next (tag : Nat) (vs : List Value) (area : List UInt8) (m : Memory.State) :
    (answerRecord tag vs area m).nextBlock.toNat = m.nextBlock.toNat + 1 := by
  rw [answerRecord, ConstructorImage.nextBlock_place, (ConstructorImage.allocate_transition _ m).nextBlock,
    CertiLean.CompCert.V318.FrontendHelpers.positiveSucc_toNat]

/-- The canonical order takes four blocks for this answer. -/
private theorem builds_next {m out : Memory.State} {v : Value} (built : Builds pick ghost args file m v out) :
    out.nextBlock.toNat = m.nextBlock.toNat + 4 := by
  have time {n out : Memory.State} {v : Value}
      (built : Builds pick ghost args (.node 0 [.integer 0] [0, 0, 0, 0]) n v out) :
      out.nextBlock.toNat = n.nextBlock.toNat + 1 := by
    cases built with | node children =>
    cases children with | cons head tail =>
    cases tail
    cases head with
    | small => exact record_next ..
    | big large => exact absurd (by unfold IntSmall; decide) large
  cases built with | node children =>
  cases children with | cons head tail =>
  cases tail
  cases head with | node children =>
  cases children with | cons one tail =>
  cases tail with | cons two tail =>
  cases tail
  rw [record_next, record_next, time two, time one]

/-- The order of the C code with the freed blocks takes seven. -/
private theorem ordered_next {m out : Memory.State} {v : Value}
    (built : Ordered scalarsFirst pick ghost args file m v out) :
    out.nextBlock.toNat = m.nextBlock.toNat + 7 := by
  have parent {n allocated extended freed : Memory.State} {tag fields bytes : Nat}
      (parent : ConstructorAllocationMemory n allocated tag fields 0 bytes)
      (own : allocated.malloc 8 = some extended)
      (gone : extended.mallocFree allocated.nextBlock = some freed) :
      freed.nextBlock.toNat = n.nextBlock.toNat + 2 := by
    rw [Memory.State.nextBlock_mallocFree gone, Memory.State.nextBlock_malloc own, parent.nextBlock,
      CertiLean.CompCert.V318.FrontendHelpers.positiveSucc_toNat,
      CertiLean.CompCert.V318.FrontendHelpers.positiveSucc_toNat]
  have time {n out : Memory.State} {v : Value}
      (built : Ordered scalarsFirst pick ghost args (.node 0 [.integer 0] [0, 0, 0, 0]) n v out) :
      out.nextBlock.toNat = n.nextBlock.toNat + 2 := by
    cases built with
    | leaf plain => exact absurd rfl (plain _ _ _)
    | after off => cases off
    | before _ made own gone children =>
      cases children with | cons head tail =>
      cases tail
      cases head with | leaf _ built =>
      cases built with
      | small => rw [storeNode_nextBlock, parent made own gone]
      | big large => exact absurd (by unfold IntSmall; decide) large
  cases built with
  | leaf plain => exact absurd rfl (plain _ _ _)
  | before on => cases on
  | after _ children =>
    cases children with | cons head tail =>
    cases tail
    cases head with
    | leaf plain => exact absurd rfl (plain _ _ _)
    | after off => cases off
    | before _ made own gone children =>
      cases children with | cons one tail =>
      cases tail with | cons two tail =>
      cases tail
      rw [record_next, storeNode_nextBlock, time two, time one, parent made own gone]

/-- **The call of `lean_io_metadata` in the order of its C code is a call of the contract**, on every path
without a NUL byte, and no call of the canonical order. -/
theorem metadata_call (framed : ghost.Framed) {m : Memory.State} (room : Roomy ghost m) {path : String}
    {key : Value} (held : CertiLean.Source.Claim.stringObjectRep.holds m path key)
    (valid : path.contains '\x00' = false) {has : ForeignCall → List Answer → Answer → Prop}
    (given : has stat [.text path] file) :
    ∃ v out, Ordered scalarsFirst pick ghost [key] file m v out ∧
      (foreignEntry ⟨has, runsOf (runtime scalarsFirst pick ghost)⟩ stat).rule ghost [key] m v out ∧
      ¬ Builds pick ghost [key] file m v out := by
  obtain ⟨typed, fits⟩ := Shape.sample_has stat.strings (shape := stat.result) (by decide +kernel)
  have called : Called ghost stat [.text path] file [key] m m := by
    refine ⟨⟨key, [], .text path, [], rfl, rfl, ⟨.inl ⟨path, rfl⟩, held⟩, rfl, rfl⟩, typed, ?_, fits,
      ⟨m, rfl, rfl⟩, room⟩
    rw [ForeignCall.Narrow, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left (show stat.name = ``System.FilePath.metadata from rfl)]
    rintro _ same
    cases same
    rw [OnPath, ite_eq_right (by rw [valid]; exact Bool.false_ne_true)]
    exact .inl ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, 0, 0, by decide, rfl⟩
  obtain ⟨v, out, built, returned, -⟩ := exists_ordered scalarsFirst pick framed file (args := [key]) room fits
    (by intro i inside; cases inside)
  refine ⟨v, out, built, ⟨_, _, m, given, called, returned,
    .inl ⟨stat, stat_mem, rfl, _, _, m, called, built⟩⟩, fun canonical => ?_⟩
  have same := (ordered_next built).symm.trans (builds_next canonical)
  omega

/-- The ghost of the claims has room for new numbers in every memory, so the call needs only the path. -/
example (m : Memory.State) : ∃ ghost : MpzGhost, ghost.Framed ∧ Roomy ghost m :=
  ⟨(MpzGhost.withMalloc (.entry m.nextBlock) .empty).headed, (MpzGhost.withMalloc_framed _ _).headed,
    fun _ _ => (mallocHeaded_satisfiable fun _ below => absurd below (Nat.not_lt_zero _)).allocates⟩

/-! ## The C++ objects of handles -/

/-- A C++ object that none of the first `n` blocks of the memory has at byte 16, where a handle has the
pointer to its own. -/
def unused (m : Memory.State) : Nat → Nat
  | 0 => 0
  | n + 1 => max (unused m n) ((m.load .int64 (FrontendHelpers.positiveAdvance .one n) 16).elim 0
      fun word => RefCountRuntimeLayer.classOf word + 1)

private theorem below_unused {m : Memory.State} {i object : Nat}
    (found : m.load .int64 (FrontendHelpers.positiveAdvance .one i) 16 =
      some (.pointer (FrontendHelpers.positiveAdvance .one object) Offset.zero)) :
    ∀ {n : Nat}, i < n → object < unused m n
  | n + 1, inside => by
    rw [unused]
    rcases Nat.lt_succ_iff_lt_or_eq.mp inside with less | rfl
    · exact Nat.lt_of_lt_of_le (below_unused found less) (Nat.le_max_left _ _)
    · rw [found]
      exact Nat.lt_of_lt_of_le
        (Nat.lt_succ_of_le (Nat.le_of_eq (RefCountRuntimeLayer.classOf_classWord object).symm))
        (Nat.le_max_right _ _)

/-- A C++ object that no block of the memory has at this place. `runtime first fresh` takes it for each handle
that a row makes, at the memory in which the handle is made. -/
def fresh (m : Memory.State) : Nat := unused m m.nextBlock.toNat

/-- **No live handle of the memory has this C++ object.** -/
theorem fresh_ne {m : Memory.State} {b : Block} (live : m.validBlock b) : m.load .int64 b 16 ≠
    some (.pointer (FrontendHelpers.positiveAdvance .one (fresh m)) Offset.zero) := by
  intro found
  have positive := Clight.Positive.toNat_pos b
  have place : b = FrontendHelpers.positiveAdvance .one (b.toNat - 1) :=
    Clight.Positive.toNat_injective (by
      rw [FrontendHelpers.positiveAdvance_toNat]
      change b.toNat = 1 + (b.toNat - 1)
      omega)
  rw [place] at found
  exact Nat.lt_irrefl _ (below_unused found (Nat.lt_of_le_of_lt (Nat.sub_le _ _) live))

def newLock : ForeignCall := (foreign_calls% [Std.BaseMutex.new])[0]

theorem newLock_mem : newLock ∈ foreignCalls := List.mem_of_getElem? (i := 41) rfl

/-- **A new lock has a C++ object that no live object of the memory has**, at every call of the runtime with
the choice `fresh`. -/
theorem newLock_fresh {inputs : List Answer} {x : Answer} {m w out : Memory.State} {v : Value}
    (called : Called ghost newLock inputs x [] m w) (built : Ordered first fresh ghost [] x w v out) :
    ∃ b object, v = .pointer b Offset.zero ∧ out.load .int64 b 16 = some object ∧
      ∀ old, m.validBlock old → out.load .int64 old 16 ≠ some object := by
  obtain ⟨cls, rfl⟩ := called.typed
  obtain ⟨_, rfl, rfl⟩ := called.counts
  cases built with | leaf _ built =>
  cases built with | external made =>
  obtain ⟨allocated, -, object⟩ := made.block
  exact ⟨_, _, rfl, object, fun old live found => fresh_ne live
    (((allocated.preservesExistingBlocks.agrees old live).load _ _).trans found)⟩

/-- **Two locks that are alive together.** From every memory with room, this runtime makes a lock and then
another one, and both calls are calls of the contract with the same answer. The second lock has another C++
object than the first, which is still there. So an answer that named the C++ object of the first lock would
be none of the second call. -/
theorem two_locks (framed : ghost.Framed) (first : Answer → Bool) {m : Memory.State} (room : Roomy ghost m)
    {cls : Nat} (plain : CertiLean.Runtime.PlainClass cls)
    {has : ForeignCall → List Answer → Answer → Prop} (given : has newLock [] (.external cls false)) :
    ∃ b mid c out,
      (foreignEntry ⟨has, runsOf (runtime first fresh ghost)⟩ newLock).rule ghost [] m
        (.pointer b Offset.zero) mid ∧
      (foreignEntry ⟨has, runsOf (runtime first fresh ghost)⟩ newLock).rule ghost [] mid
        (.pointer c Offset.zero) out ∧
      mid.PreservesExistingBlocks out ∧ ExternalAt out b cls ∧ ExternalAt out c cls ∧
      out.load .int64 b 16 ≠ out.load .int64 c 16 := by
  have call {n : Memory.State} (room : Roomy ghost n) : ∃ b next,
      (foreignEntry ⟨has, runsOf (runtime first fresh ghost)⟩ newLock).rule ghost [] n
        (.pointer b Offset.zero) next ∧ n.PreservesExistingBlocks next ∧ next.validBlock b ∧
      ExternalAt next b cls ∧ ∀ old, n.validBlock old → next.load .int64 old 16 ≠ next.load .int64 b 16 := by
    have called : Called ghost newLock [] (.external cls false) [] n n :=
      ⟨⟨rfl, rfl⟩, ⟨cls, rfl⟩, trivial, .inr plain, ⟨n, rfl, rfl⟩, room⟩
    obtain ⟨v, next, built, returned, -⟩ := exists_ordered first fresh framed (.external cls false)
      (args := []) room (.inr plain) (fun _ inside => nomatch inside)
    obtain ⟨b, object, rfl, held, other⟩ := newLock_fresh called built
    obtain ⟨bs, new, made⟩ := returned.made
    cases made with | external made =>
    exact ⟨b, next, ⟨_, _, n, given, called, returned,
      .inl ⟨newLock, newLock_mem, rfl, _, _, n, called, built⟩⟩, returned.kept,
      (new.new b List.mem_cons_self).2, made.words, fun old live same => other old live (same.trans held)⟩
  obtain ⟨b, mid, made, kept, live, words, -⟩ := call room
  obtain ⟨c, out, again, still, -, words', other⟩ := call (room.later kept)
  exact ⟨b, mid, c, out, made, again, still, words.agrees (still.agrees b live), words', other b live⟩

/-- There is a plain class, as `two_locks` asks for. -/
example : CertiLean.Runtime.PlainClass 0 := rfl

/-- The runtime that never repeats a live C++ object meets the contracts of all rows at the relation with every
answer. -/
example (framed : ghost.Framed) (first : Answer → Bool) :
    ContractLayer.IncludesOf (foreignCalls.map
      (foreignEntry ⟨fun _ _ _ => True, runsOf (runtime first fresh ghost)⟩)) (runtime first fresh ghost) ghost :=
  meets framed first fresh _

/-! ## The canonical order -/

/-- There is a runtime with the calls of the canonical order, and it meets the same contracts. -/
example (base : Interface) (framed : ghost.Framed) (has : ForeignCall → List Answer → Answer → Prop) :
    ∃ runtime : Interface, ContractLayer.IncludesOf (foreignCalls.map (canonicalEntry pick)) runtime ghost ∧
      ContractLayer.IncludesOf (foreignCalls.map (foreignEntry ⟨has, runsOf runtime⟩)) runtime ghost :=
  have canonical : ContractLayer.IncludesOf (foreignCalls.map (canonicalEntry pick))
      (externalUnion base (ContractLayer.Call (foreignCalls.map (canonicalEntry pick)) ghost base)) ghost :=
    ⟨fun call => by
      cases call with
      | entry member external_eq trace_eq rule =>
        exact Or.inr (.entry member external_eq trace_eq rule)⟩
  ⟨_, canonical, includesOf_of_canonical framed canonical has⟩

/-! ## The premise of a claim -/

/-- What a claim asks of a runtime about the foreign calls, at a ghost with the frame law: for each answer of `has`
and from each memory where the model has a call with the inputs and this answer (`Contract.Called`), the runtime has
some call that returns the answer. Both runtimes have one. -/
example (framed : ghost.Framed) (first : Answer → Bool) (pick : Memory.State → Nat)
    (has : ForeignCall → List Answer → Answer → Prop) :
    ∀ c ∈ foreignCalls, ∀ inputs x, has c inputs x → CanGive (runtime first pick ghost) ghost c inputs x :=
  (includesOf_foreign_iff framed).mp ⟨_, meets framed first pick has⟩

#assert_axioms own_kept exists_ordered exists_orderedAll meets metadata_call fresh_ne newLock_fresh two_locks

end CertiLeanTest.Certify.ForeignOrder

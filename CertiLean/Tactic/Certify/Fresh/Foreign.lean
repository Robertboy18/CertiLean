/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Byte.Copy
public import CertiLean.Contract.CanonicalAnswer
public import CertiLean.Simulation.Concrete.Heap.NewObjects
public import CertiLean.Source.Claim.TableHeap
public import CertiLean.Tactic.Certify.Calls.Name
public import CertiLean.Tactic.Certify.Calls.Ref
public import CertiLean.Tactic.Certify.CopiedString
public import CertiLean.Tactic.Certify.ReadyReleases
public import CertiLean.Tactic.Certify.Route.Share

/-! # Refinement of a foreign call that only allocates its answer

`call`: the calls of the rows of `Source.Model.foreignCalls` refine, for every answer that the source step
chooses among those of `gives`, and for every `gives`. The proof has three parts.

* `spells`, `readsParams`: what the source step reads in the heap, the C function reads in memory. The
  tie must hold the kinds of objects that the row names (`Holds`).
* `returns`: every memory that the contract allows after the call (`Contract.Returned`) is related to the
  state with the objects of the answer, whatever the order in which the C function allocated them. The new
  addresses go to their blocks at once, and the objects enter the heap one by one (`fill`). The tie must
  accept these objects (`Laws`).
  `eachAt` handles a local answer with just its own object laws. `eachOf` adds the counted heap for
  address conversions and build texts.
* `call` itself: a call reads its arguments, takes a reference to each string that it shares, releases its
  owned arguments, and gives thread-shared counts to what a new task takes over (`SharesObjects`). Every call with
  the answer of the source step refines this step, so the runtime chooses the memory after it.

`laws` and `access` give both conditions at the tie of the counted route. `call` is about the step of the
calling thread alone. A call that starts a task also has changes of other threads before and after it, which are
added for all tables at once (`TableCallsRefineAt.beside`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.ForeignCalls

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Runtime (allObjectValues)
open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall ForeignOp ForeignParam IntSmall Shape
  ScalarFields arrayObject intObject intPayload)
open CertiLean.Tactic.Certify.ArrayCall (ArrayBlock ArrayTieAt)
open CertiLean.Tactic.Certify.ByteArrayCall (ByteArrayHeld PayloadTie)
open CertiLean.Tactic.Certify.StringCall (StringTie)

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {w : BlockAllocation} {s t : CertiLean.Runtime.State} {m : Memory.State}
  {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
  {ghost : MpzGhost} {base : BlockAllocation}

/-! ## The new objects of an answer -/

/-- What a tie must accept: each kind of new object at its block. An external object has any class, and
a count of its thread or an atomic one. At a plain class (`PlainClass`) it has the header that its
release reads. -/
structure Laws (ghost : MpzGhost) (base : BlockAllocation)
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  insert : KeepsInsert fresh good
  number : ∀ {w m b} {i : Int}, ghost.mpzOf m b = some i → fresh w (intObject i) m b
  text : ∀ {w m b} {s : String}, Contract.TextBlock m b s → fresh w (.initialString s) m b
  bytes : ∀ {w m b capacity data}, Contract.BytesBlock m b capacity data →
    fresh w (Answer.byteObject capacity data) m b
  record : ∀ {w m b tag area} {xs : List SourceValue}, ConstructorScalarRelation xs [] area m b →
    fresh w (Answer.record tag xs area) m b
  array : ∀ {w m b capacity} {xs : List SourceValue} {vs : List Value},
    ArrayBlock m b (.singleThreaded 1) xs.length capacity vs → SpecialHeader .array m b →
    w.ArgumentsRelation xs vs → fresh w (arrayObject capacity xs) m b
  external : ∀ {w m b cls shared}, Contract.ExternalBlock m b cls shared →
    fresh w (Answer.externalObject cls shared) m b
  /-- A new task has no value yet. -/
  task : ∀ {w m b} {kept : Bool} {state : CertiLean.Runtime.TaskState}, (∀ value, state ≠ .finished value) →
    Contract.TaskStart m b (if kept then -2 else -1) → fresh w (Answer.taskObject kept state) m b
  promise : ∀ {w m b shared} {t : Block} {task : SourceAddress},
    w.ValueRelation (.heap task) (.pointer t Offset.zero) →
    Contract.PromiseStart m b t shared → fresh w (Answer.promiseObject shared task) m b
  table : TableKeeps ghost base good

mutual
/-- Only the objects in an answer need to enter the tie. In particular, a text or
a byte array needs neither a table of digits nor a rule for task objects. -/
def Accepts (ghost : MpzGhost)
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop) :
    Answer → Prop
  | .argument _ | .scalar _ | .tagged _ => True
  | .integer _ | .natural _ =>
      ∀ {w m b} {i : Int}, ghost.mpzOf m b = some i → fresh w (intObject i) m b
  | .text s => ∀ {w m b}, Contract.TextBlock m b s → fresh w (.initialString s) m b
  | .bytes c data => ∀ {w m b}, Contract.BytesBlock m b c data → fresh w (Answer.byteObject c data) m b
  | .node tag children area => AcceptsAll ghost fresh children ∧
      ∀ {w m b} {xs : List SourceValue}, ConstructorScalarRelation xs [] area m b →
        fresh w (Answer.record tag xs area) m b
  | .array capacity children => AcceptsAll ghost fresh children ∧
      ∀ {w m b} {xs : List SourceValue} {vs : List Value},
        ArrayBlock m b (.singleThreaded 1) xs.length capacity vs → SpecialHeader .array m b →
        w.ArgumentsRelation xs vs → fresh w (arrayObject capacity xs) m b
  | .external cls shared => ∀ {w m b}, Contract.ExternalBlock m b cls shared →
      fresh w (Answer.externalObject cls shared) m b
  | .task kept => ∀ {w m b}, Contract.TaskStart m b (if kept then -2 else -1) →
      fresh w (Answer.taskObject kept .running) m b
  | .promise shared =>
      (∀ {w m b}, Contract.TaskStart m b (-1) → fresh w (Answer.taskObject false .promised) m b) ∧
      ∀ {w m b t task}, w.ValueRelation (.heap task) (.pointer t Offset.zero) →
        Contract.PromiseStart m b t shared → fresh w (Answer.promiseObject shared task) m b

/-- Each child of a compound answer can be inserted. -/
def AcceptsAll (ghost : MpzGhost)
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop) :
    List Answer → Prop
  | [] => True
  | x :: xs => Accepts ghost fresh x ∧ AcceptsAll ghost fresh xs
end

mutual
/-- The full foreign interface admits every answer. -/
theorem Laws.accepts (law : Laws ghost base fresh good) : ∀ x, Accepts ghost fresh x
  | .argument _ | .scalar _ | .tagged _ => trivial
  | .integer _ | .natural _ => law.number
  | .text _ => law.text
  | .bytes .. => law.bytes
  | .node _ xs _ => ⟨law.acceptsAll xs, law.record⟩
  | .array _ xs => ⟨law.acceptsAll xs, law.array⟩
  | .external .. => law.external
  | .task _ => law.task nofun
  | .promise _ => ⟨law.task (kept := false) (state := .promised) nofun, law.promise⟩

/-- Apply the same laws recursively to all fields. -/
theorem Laws.acceptsAll (law : Laws ghost base fresh good) : ∀ xs, AcceptsAll ghost fresh xs
  | [] => trivial
  | x :: xs => ⟨law.accepts x, law.acceptsAll xs⟩
end

/-- The arguments `is` are objects of the caller, at related words. -/
def Shares (w : BlockAllocation) (args : List SourceValue) (words : List Value) (is : List Nat) :
    Prop :=
  ∀ i ∈ is, (args.getD i (.tagged 0)).IsObject ∧
    w.ValueRelation (args.getD i (.tagged 0)) (words.getD i (.long (taggedWord 0)))

/-- The blocks of new objects are those of the next addresses. -/
private def Placed (w : BlockAllocation) (next : SourceAddress) (bs : List Block) : Prop :=
  next + bs.length ≤ w.sourceNext ∧ ∀ i b, bs[i]? = some b → w.embedding (next + i) = b

private theorem Placed.left {next : SourceAddress} {bs cs : List Block}
    (placed : Placed w next (bs ++ cs)) : Placed w next bs :=
  ⟨Nat.le_trans (Nat.add_le_add_left (by rw [List.length_append]; exact Nat.le_add_right _ _) _)
    placed.1, fun i b found => placed.2 i b (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1]; exact found)⟩

private theorem Placed.right {next : SourceAddress} {bs cs : List Block}
    (placed : Placed w next (bs ++ cs)) : Placed w (next + bs.length) cs :=
  ⟨by have := placed.1; rwa [List.length_append, ← Nat.add_assoc] at this, fun i b found => by
    rw [Nat.add_assoc]
    exact placed.2 _ b (by rw [List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]; exact found)⟩

/-- A new object carries its initial count even when the caller only tracks payloads. -/
def Counted (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (w : BlockAllocation) (o : CertiLean.Runtime.HeapObject) (m : Memory.State) (b : Block) : Prop :=
  CountsReady.Fresh 0 w o m b ∧ fresh w o m b

/-- What the state is after some objects of the answer: the next address, the value of the last one at
its word, and that a field can hold it. -/
private structure Added (ids : ProjectionHeaderClight.Identifiers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) (w : BlockAllocation)
    (m : Memory.State) (next : SourceAddress) (t : CertiLean.Runtime.State) (r : SourceValue) (v : Value)
    (boxed : Prop) : Prop where
  filling : PartialHeap ids good w t m
  next : t.next = next
  value : w.ValueRelation r v
  object : boxed → r.IsObject

/-- One new object at its block. -/
private theorem one (insert : KeepsInsert (Counted fresh) good) (filling : PartialHeap ids good w s m)
    {b : Block} (placed : Placed w s.next [b]) {object : CertiLean.Runtime.HeapObject} {boxed : Prop}
    (valid : object.Valid CertiLean.RuntimeLimits.lean64)
    (block : ∀ fields sizes area, object.payload = .constructor fields sizes area →
      EmbeddedConstructorBlockRelation ids w.embedding object.header fields sizes area m b)
    (count : CountsReady.Fresh 0 w object m b) (accepted : fresh w object m b) :
    Added ids good w m (s.next + 1) (s.allocate object).1 (s.allocate object).2 (.pointer b Offset.zero)
      boxed :=
  have at_ : w.embedding s.next = b := placed.2 0 b rfl
  ⟨.insert insert filling valid (at_ ▸ block)
    (at_ ▸ ⟨count, accepted⟩), rfl,
    EmbeddedValueRelation.heap_iff.mpr ⟨placed.1, by rw [at_]⟩, fun _ => trivial⟩

/-- The block of a new constructor is the one of the object with the related fields. -/
private theorem node {b : Block} {tag : Nat} {xs : List SourceValue} {vs : List Value} {area : List UInt8}
    (block : Contract.NodeBlock m b tag vs area) (live : m.validBlock b)
    (related : w.ArgumentsRelation xs vs) (tagFits : tag ≤ CertiLean.RuntimeLimits.lean64.maxCtorTag)
    (arity : xs.length < CertiLean.RuntimeLimits.lean64.maxCtorFields) :
    EmbeddedConstructorBlockRelation ids w.embedding (Answer.record tag xs area).header xs [] area m b := by
  have small : tag < 256 := Nat.lt_of_le_of_lt tagFits (by decide)
  have header := block.header
  rw [← related.length_eq] at header
  refine { layout := ⟨live, Nat.lt_trans small (by decide),
      DecRefRuntimeLayer.tagRead_of_headerLoad header.headerWordRead small, fun i x found => ?_⟩
           objectFieldsAllocated := fun i x found => ?_
           headerRead := header }
  · obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp found
    have below : i < vs.length := related.length_eq ▸ inside
    refine ⟨vs[i], (related.getElem inside below).representation, ?_⟩
    have read := block.fields i vs[i] (List.getElem?_eq_getElem below)
    rw [← constructorObjectFieldOffset_intOfNat i (Nat.lt_trans inside arity),
      ← Memory.State.loadPointer_eq] at read
    exact read
  · obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp found
    exact (related.getElem inside (related.length_eq ▸ inside)).allocated

/-- A new object with an atomic count when it is `shared`. -/
private theorem shared_count {b : Block} {shared : Bool} {tag other : Nat}
    {payload : CertiLean.Runtime.Payload}
    (block : Contract.CountWord m b (if shared then -1 else 1)) : CountsReady.Fresh 0 w
      ⟨⟨if shared then .multiThreaded 1 else .singleThreaded 1, tag, other⟩, payload⟩ m b := by
  have ⟨count, writable⟩ := block
  cases shared with
  | false => exact .one rfl count writable
  | true => exact ⟨⟨-1, count, by decide, by decide, by decide⟩, (show 1 + 0 < 0x60000000 by decide),
      fun _ => writable⟩

private theorem task_count {b : Block} {kept : Bool} {state : CertiLean.Runtime.TaskState}
    (block : Contract.TaskStart m b (if kept then -2 else -1)) :
    CountsReady.Fresh 0 w (Answer.taskObject kept state) m b := by
  have ⟨count, writable⟩ := block.count
  cases kept with
  | false => exact ⟨⟨-1, count, by decide, by decide, by decide⟩, (show 1 + 0 < 0x60000000 by decide),
      fun _ => writable⟩
  | true => exact ⟨⟨-2, count, by decide, by decide, by decide⟩, (show 2 + 0 < 0x60000000 by decide),
      fun _ => writable⟩

mutual

/-- **The objects of an answer enter the heap**, at the world and the memory after the call. The memory shows
the answer in the blocks `bs`, and these are the blocks of the next addresses. -/
private theorem fill (insert : KeepsInsert (Counted fresh) good) (frontier : m.nextBlock = w.targetNext)
    {args : List SourceValue} {words : List Value} : ∀ (x : Answer) {s : CertiLean.Runtime.State}
      {bs : List Block} {v : Value}, PartialHeap ids good w s m →
      Contract.Made ghost words m x bs v → Placed w s.next bs → Shares w args words x.kept → x.Fits → Accepts ghost fresh x →
      Added ids good w m (s.next + bs.length) (x.run args s).1 (x.run args s).2 v (x.boxed = true)
  | .argument i, _, _, _, filling, .argument, _, shares, _, _ =>
    have share := shares i (by simp [Answer.kept])
    ⟨filling, rfl, share.2, fun _ => share.1⟩
  | .scalar x, _, _, _, filling, .scalar, _, _, _, _ =>
    ⟨filling, rfl, ⟨EndToEnd.valueRelation_scalarValue _ x, trivial⟩, nofun⟩
  | .tagged n, _, _, _, filling, .tagged, _, _, fits, _ =>
    ⟨filling, rfl, ⟨.tagged n fits, trivial⟩, fun _ => trivial⟩
  | .integer i, _, _, _, filling, .small small, _, _, _, _ => by
    rw [Answer.run, ite_eq_left small]
    exact ⟨filling, rfl, ⟨.tagged _ (Nat.lt_trans (CertiLean.Source.Model.intPayload_lt i) (by decide)),
      trivial⟩, fun _ => trivial⟩
  | .integer i, _, _, _, filling, .big big made, placed, _, _, accept => by
    rw [Answer.run, ite_eq_right big]
    exact one insert filling placed (CertiLean.Tactic.Header.IntArithRun.intObject_valid i)
      (fun _ _ _ => nofun) (.one rfl made.count.count made.count.writable) (accept made.number)
  | .natural n, _, _, _, filling, .word small, _, _, _, _ => by
    rw [Answer.run, ite_eq_left small]
    exact ⟨filling, rfl, ⟨.tagged _ small, trivial⟩, fun _ => trivial⟩
  | .natural n, _, _, _, filling, .number big made, placed, _, _, accept => by
    rw [Answer.run, ite_eq_right big]
    exact one insert filling placed (CertiLean.Tactic.Header.IntArithRun.intObject_valid n)
      (fun _ _ _ => nofun) (.one rfl made.count.count made.count.writable) (accept made.number)
  | .text text, _, _, _, filling, .text made, placed, _, _, accept =>
    one insert filling placed (CertiLean.Runtime.HeapObject.initialString_valid text) (fun _ _ _ => nofun)
      (.one rfl made.count.count made.count.writable) (accept made)
  | .bytes capacity data, _, _, _, filling, .bytes made, placed, _, fits, accept =>
    one insert filling placed
      ⟨by simp [Answer.byteObject, CertiLean.Runtime.RefCount.Live], rfl, .inl rfl, by decide, fits.1,
        (Nat.one_mul _).symm⟩ (fun _ _ _ => nofun)
      (.one rfl made.buffer.count (made.buffer.valid (by decide)).1) (accept made)
  | .node tag xs area, _, _, _, filling, .node (b := b) children made, placed, shares, fits, accept => by
    obtain ⟨more, next, related, objects, count⟩ := fills insert frontier xs filling children placed.left
      (by rwa [Answer.kept] at shares) fits.2.2.2 accept.1
    have last := placed.right
    rw [← next] at last
    have live : m.validBlock b := by
      unfold Memory.State.validBlock
      rw [frontier, ← last.2 0 _ rfl]
      exact w.embedding.maps_below last.1
    have arity : (Answer.runs args xs _).2.length < CertiLean.RuntimeLimits.lean64.maxCtorFields :=
      count.symm ▸ fits.2.1
    have area (i : Nat) (byte : UInt8) (found : area[i]? = some byte) := made.area i byte found
    rw [← related.length_eq] at area
    rw [Answer.run, List.length_append, List.length_singleton, ← Nat.add_assoc, ← next]
    exact one insert more last
      ⟨by simp [Answer.record, CertiLean.Runtime.RefCount.Live], fits.1, rfl, arity,
        by simpa using fits.2.2.1, objects⟩
      (fun _ _ _ eq => by cases eq; exact node made live related fits.1 arity)
      ⟨made.header.rcRead, (show 1 + 0 < 2 ^ 31 by decide), fun _ => made.header.countWritable nofun⟩
      (accept.2 ⟨fun _ _ => nofun, area⟩)
  | .array capacity xs, _, _, _, filling, .array children made, placed, shares, fits, accept => by
    obtain ⟨more, next, related, objects, count⟩ := fills insert frontier xs filling children placed.left
      (by rwa [Answer.kept] at shares) fits.2.2 accept.1
    have last := placed.right
    rw [← next] at last
    have sized := made.fields
    rw [← related.length_eq] at sized
    rw [Answer.run, List.length_append, List.length_singleton, ← Nat.add_assoc, ← next]
    exact one insert more last (CertiLean.Source.Model.ArrayOp.arrayObject_valid (count.symm ▸ fits.1) objects)
      (fun _ _ _ => nofun) (.one rfl made.count.count made.count.writable)
      (accept.2 ⟨sized, related.length_eq.symm, made.slots, fun _ => made.writable,
        fun _ => made.count.count⟩ made.header related)
  | .external cls shared, _, _, _, filling, .external made, placed, _, _, accept =>
    one insert filling placed
      ⟨by cases shared <;> simp [Answer.externalObject, CertiLean.Runtime.RefCount.Live], rfl, rfl⟩
      (fun _ _ _ => nofun) (shared_count made.count) (accept made)
  | .task kept, _, _, _, filling, .task made, placed, _, _, accept =>
    one insert filling placed
      ⟨by cases kept <;> simp [Answer.taskObject, CertiLean.Runtime.RefCount.Live], rfl, rfl, trivial⟩
      (fun _ _ _ => nofun) (task_count made) (accept made)
  | .promise shared, _, _, _, filling, .promise (t := t) (b := b) task made, placed, _, _, accept => by
    have placed : Placed w _ ([t] ++ [b]) := placed
    have first := one (object := Answer.taskObject false .promised) (boxed := True) insert filling placed.left
      ⟨by simp [Answer.taskObject, CertiLean.Runtime.RefCount.Live], rfl, rfl, trivial⟩
      (fun _ _ _ => nofun) (task_count (kept := false) task) (accept.1 task)
    have last := placed.right
    rw [List.length_singleton, ← first.next] at last
    rw [Answer.run, List.length_cons, List.length_singleton, ← Nat.add_assoc, ← first.next]
    exact one insert first.filling last
      ⟨by cases shared <;> simp [Answer.promiseObject, CertiLean.Runtime.RefCount.Live], rfl, rfl⟩
      (fun _ _ _ => nofun) (shared_count made.count) (accept.2 first.value made)

/-- The objects of the answers of a list enter the heap, one answer after the other. -/
private theorem fills (insert : KeepsInsert (Counted fresh) good) (frontier : m.nextBlock = w.targetNext)
    {args : List SourceValue} {words : List Value} : ∀ (xs : List Answer) {s : CertiLean.Runtime.State}
      {bs : List Block} {vs : List Value}, PartialHeap ids good w s m →
      Contract.MadeAll ghost words m xs bs vs → Placed w s.next bs →
      Shares w args words (Answer.allKept xs) → Answer.AllFit xs → AcceptsAll ghost fresh xs →
      PartialHeap ids good w (Answer.runs args xs s).1 m ∧
        (Answer.runs args xs s).1.next = s.next + bs.length ∧
        w.ArgumentsRelation (Answer.runs args xs s).2 vs ∧
        allObjectValues (Answer.runs args xs s).2 ∧ (Answer.runs args xs s).2.length = xs.length
  | [], _, _, _, filling, .nil, _, _, _, _ =>
    ⟨filling, rfl, .nil, by simp [Answer.runs, allObjectValues], rfl⟩
  | x :: xs, _, _, _, filling, .cons head tail, placed, shares, fits, accept => by
    rw [Answer.allKept] at shares
    have first := fill insert frontier x filling head placed.left
      (fun i inside => shares i (List.mem_append_left _ inside)) fits.2.1 accept.1
    obtain ⟨more, next, related, objects, count⟩ := fills insert frontier xs first.filling tail
      (by rw [first.next]; exact placed.right)
      (fun i inside => shares i (List.mem_append_right _ inside)) fits.2.2 accept.2
    rw [Answer.runs]
    refine ⟨more, by rw [next, first.next, List.length_append, Nat.add_assoc],
      .cons first.value related, ?_, congrArg (· + 1) count⟩
    intro y member
    rcases List.mem_cons.mp member with rfl | member
    · exact first.object fits.1
    · exact objects y member

end

/-- **Every outcome that the contract allows is related to the state with the answer.** The memory `out` can
have the new objects at any new blocks `bs`, and further blocks that the C function allocated for itself. The
world after the call has the next addresses at the blocks of the objects. -/
private theorem place (insert : KeepsInsert (Counted fresh) good) (jump : KeepsJumpUp good) {args : List SourceValue} {words : List Value}
    {x : Answer} {v : Value} {bs : List Block} {out : Memory.State}
    (rel : AllocationStateRelation ids reserved w s m) (held : good w s m)
    (live : ∀ b, reserved b → m.validBlock b) (shares : Shares w args words x.kept) (fits : x.Fits)
    (kept : m.PreservesExistingBlocks out) (new : Contract.NewBlocks m out bs)
    (made : Contract.Made ghost words out x bs v) (accept : Accepts ghost fresh x) :
    ∃ later, StepsTo good ids reserved w m later (x.run args s).1 out ∧
      later.ValueRelation (x.run args s).2 v ∧ later.sourceNext = s.next + bs.length ∧
        ∀ i b, bs[i]? = some b → later.embedding (s.next + i) = b := by
  have bound : w.targetNext.toNat ≤ out.nextBlock.toNat := rel.targetNext_eq ▸ kept.frontierMonotone
  have above : ∀ b ∈ bs, w.targetNext.toNat ≤ b.toNat ∧ b.toNat < out.nextBlock.toNat := fun b inside =>
    ⟨rel.targetNext_eq ▸ Nat.le_of_not_lt (new.new b inside).1, (new.new b inside).2⟩
  have ext : w.Extends (w.extendTo bs out.nextBlock bound new.distinct above) :=
    BlockAllocation.extendTo_extends
  have done := fill insert rfl x
    (.start (ids := ids) jump rel held
      ext kept)
    made ⟨by rw [rel.sourceNext_eq]; exact Nat.le_refl _, fun i b found => by
      rw [rel.sourceNext_eq]; exact BlockAllocation.extendTo_new found⟩
    (fun i inside => ⟨(shares i inside).1, .transport ext (shares i inside).2⟩) fits accept
  refine ⟨_, ⟨ext, kept.preservesReservedBlocks live, done.filling.finish
    (by rw [done.next, rel.sourceNext_eq]; rfl) rfl fun a below taken => ?_, done.filling.tied⟩, done.value,
    by rw [rel.sourceNext_eq]; rfl, fun i b found => by
      rw [rel.sourceNext_eq]
      exact BlockAllocation.extendTo_new found⟩
  by_cases old : a < w.sourceNext
  · exact rel.avoidsReserved a old (ext.toBlock_eq old ▸ taken)
  · have fresh := ext.fresh (Nat.le_of_not_lt old) below
    have valid := live _ taken
    unfold Memory.State.validBlock at valid
    rw [rel.targetNext_eq] at valid
    exact absurd fresh (Nat.not_le_of_lt valid)

/-- The full interface supplies the insertion and frame laws for every answer. -/
theorem returnsAt (law : Laws ghost base fresh good) {args : List SourceValue} {words : List Value}
    {x : Answer} {v : Value} {bs : List Block} {out : Memory.State}
    (rel : AllocationStateRelation ids reserved w s m) (held : WithCounts 0 good w s m)
    (live : ∀ b, reserved b → m.validBlock b) (shares : Shares w args words x.kept) (fits : x.Fits)
    (kept : m.PreservesExistingBlocks out) (new : Contract.NewBlocks m out bs)
    (made : Contract.Made ghost words out x bs v) :
    ∃ later, StepsTo (WithCounts 0 good) ids reserved w m later (x.run args s).1 out ∧
      later.ValueRelation (x.run args s).2 v ∧ later.sourceNext = s.next + bs.length ∧
        ∀ i b, bs[i]? = some b → later.embedding (s.next + i) = b :=
  place (fresh := fresh) ((CountsReady.keepsInsert 0).and law.insert)
    (KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0)) law.table.jump) rel held live shares fits kept new made
    (law.accepts x)

/-- When a row constructs its own witness, only insertion, the frame law and the
objects in that row matter. Each permitted output layout refines the same step. -/
theorem eachAt (insert : KeepsInsert (Counted fresh) good) (jump : KeepsJumpUp good) {x : Answer}
    {args : List SourceValue} {words : List Value} (rel : AllocationStateRelation ids reserved w s m)
    (held : good w s m) (live : ∀ b, reserved b → m.validBlock b) (kept : x.kept = [])
    (fits : x.Fits) (accept : Accepts ghost fresh x)
    (existsReturn : ∃ v out, Contract.Returned ghost words x m v out) :
    EachSteps good ids reserved w m (x.run args s).1 (x.run args s).2
      (Contract.Returned ghost words x m) := by
  refine ⟨existsReturn, ?_⟩
  rintro v out ⟨unchanged, bs, new, made⟩
  have ⟨later, steps, value, _⟩ := place (fresh := fresh) (args := args) insert jump rel held live
    (fun i inside => by rw [kept] at inside; cases inside) fits unchanged new made accept
  exact ⟨later, steps, value⟩

/-- A counted tie checks the new counts in addition to its own object laws. -/
theorem eachOf (insert : KeepsInsert fresh good) (jump : KeepsJumpUp good) {x : Answer}
    {args : List SourceValue} {words : List Value} (rel : AllocationStateRelation ids reserved w s m)
    (held : WithCounts 0 good w s m) (live : ∀ b, reserved b → m.validBlock b) (kept : x.kept = [])
    (fits : x.Fits) (accept : Accepts ghost fresh x)
    (existsReturn : ∃ v out, Contract.Returned ghost words x m v out) :
    EachSteps (WithCounts 0 good) ids reserved w m (x.run args s).1 (x.run args s).2
      (Contract.Returned ghost words x m) :=
  eachAt (fresh := fresh) ((CountsReady.keepsInsert 0).and insert)
    (KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0)) jump) rel held live kept fits accept existsReturn

/-- `returnsAt` for some new blocks. -/
theorem returns (law : Laws ghost base fresh good) {args : List SourceValue} {words : List Value}
    {x : Answer} {v : Value} {out : Memory.State} (rel : AllocationStateRelation ids reserved w s m)
    (held : WithCounts 0 good w s m) (live : ∀ b, reserved b → m.validBlock b)
    (shares : Shares w args words x.kept) (fits : x.Fits)
    (returned : Contract.Returned ghost words x m v out) :
    ∃ later, StepsTo (WithCounts 0 good) ids reserved w m later (x.run args s).1 out ∧
      later.ValueRelation (x.run args s).2 v :=
  have ⟨kept, _, new, made⟩ := returned
  have ⟨later, steps, value, _⟩ := returnsAt law rel held live shares fits kept new made
  ⟨later, steps, value⟩

/-- The ghost has room for new big numbers in the memory of every related state. -/
theorem roomy [route : ghost.Route base] (law : Laws ghost base fresh good)
    (rel : AllocationStateRelation ids reserved w s m) (held : good w s m) : Contract.Roomy ghost m :=
  fun later above => (route.satisfiable fun address below => by
    have entry := (law.table.tie held).1
    rw [← entry.toBlock_eq below]
    refine Nat.lt_of_lt_of_le (w.embedding.maps_below (Nat.lt_of_lt_of_le below entry.sourceBound)) ?_
    rw [← rel.targetNext_eq]
    exact above).allocates

/-- **A call that returns the answer `x` refines the step that allocates it**, when `x` shares no argument. From every
related memory there is such a call, and each one refines the step: the function may allocate its objects in any
order, and allocate and free further blocks. -/
theorem eachSteps [route : ghost.Route base] (law : Laws ghost base fresh good) {x : Answer}
    {args : List SourceValue} {words : List Value} (rel : AllocationStateRelation ids reserved w s m)
    (held : WithCounts 0 good w s m) (live : ∀ b, reserved b → m.validBlock b) (kept : x.kept = [])
    (fits : x.Fits) :
    EachSteps (WithCounts 0 good) ids reserved w m (x.run args s).1 (x.run args s).2
      (Contract.Returned ghost words x m) :=
  have none {P : Nat → Prop} (i : Nat) (inside : i ∈ x.kept) : P i := by rw [kept] at inside; cases inside
  have ⟨v, out, _, returned, _⟩ :=
    Contract.exists_builds (args := words) (fun _ => 0) route.framed x (roomy law rel held.2) fits none
  eachOf law.insert law.table.jump rel held live kept fits (law.accepts x) ⟨v, out, returned⟩

/-- **Every answer that fits can be built** at every related state, when it shares no argument. -/
theorem exists_answer [route : ghost.Route base] (law : Laws ghost base fresh good) {x : Answer}
    (rel : AllocationStateRelation ids reserved w s m) (held : WithCounts 0 good w s m)
    (live : ∀ b, reserved b → m.validBlock b) (kept : x.kept = []) (fits : x.Fits) :
    ∃ v later out, StepsTo (WithCounts 0 good) ids reserved w m later (x.run [] s).1 out ∧
      later.ValueRelation (x.run [] s).2 v :=
  have ⟨⟨v, out, returned⟩, each⟩ := eachSteps (args := []) (words := []) law rel held live kept fits
  have ⟨later, steps, value⟩ := each v out returned
  ⟨v, later, out, steps, value⟩

/-! ## Reading the arguments -/

/-- The tie holds each kind of object that a function reads: `on p` says whether some shape that it
reads has a part with the property `p`. -/
structure Holds (on : (Shape → Bool) → Bool) (w : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop where
  text : on Shape.isText = true → @StringTie .constant w s m
  array : on Shape.isArray = true → @ArrayTieAt .constant (fun _ => .uncounted) w s m
  bytes : on Shape.isBytes = true → PayloadTie ByteArrayHeld w s m
  area : on Shape.hasArea = true → ScalarHeapReady w s m

/-- A function that reads fewer parts asks less. -/
theorem Holds.mono {on part : (Shape → Bool) → Bool} (holds : Holds on w s m)
    (inside : ∀ p, part p = true → on p = true) : Holds part w s m :=
  ⟨fun h => holds.text (inside _ h), fun h => holds.array (inside _ h),
    fun h => holds.bytes (inside _ h), fun h => holds.area (inside _ h)⟩

/-- One word for each value of a list. -/
private theorem choose : ∀ {vs : List SourceValue} {P : Nat → Value → Prop},
    (∀ i v, vs[i]? = some v → ∃ word, w.ValueRelation v word ∧ P i word) →
      ∃ words, w.ArgumentsRelation vs words ∧ ∀ i word, words[i]? = some word → P i word
  | [], _, _ => ⟨[], .nil, by simp⟩
  | _ :: _, _, each => by
    obtain ⟨word, head, one⟩ := each 0 _ rfl
    obtain ⟨words, tail, rest⟩ := choose fun i v found => each (i + 1) v found
    exact ⟨word :: words, .cons head tail, fun
      | 0, _, found => by cases found; exact one
      | i + 1, _, found => rest i _ found⟩

private theorem length : ∀ {xs : List Answer} {vs : List SourceValue}, Answer.AllAt s xs vs →
    xs.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (length h.2)

mutual

/-- **A tree of the heap is a tree of the memory**, at the word of its value. -/
theorem spells (rel : AllocationStateRelation ids reserved w s m) (numbers : ghost.Ties w s.heap m) :
    ∀ (shape : Shape) {x : Answer} {v : SourceValue} {word : Value},
      Holds (fun p => shape.any p) w s m → shape.Has [] x → x.At s v → w.ValueRelation v word →
      Contract.Spells ghost m x word
  | .nullary _, _, _, _, _, has, held, related => by
    rw [Shape.Has] at has
    subst has
    rw [Answer.At] at held
    subst held
    exact related.bound_of_tagged.2
  | .small _, _, _, _, _, ⟨_, _, eq⟩, held, related => by
    subst eq
    rw [Answer.At] at held
    subst held
    exact related.bound_of_tagged.2
  | .scalar .., _, _, _, _, ⟨_, _, eq⟩, held, related => by
    subst eq
    rw [Answer.At] at held
    subst held
    exact related.representation.target_unique (EndToEnd.valueRelation_scalarValue _ _)
  | .integer, _, _, _, _, ⟨_, eq⟩, held, related => by
    subst eq
    rw [Answer.At] at held
    rw [Contract.Spells]
    split at held
    next small =>
      subst held
      rw [ite_eq_left small]
      exact related.bound_of_tagged.2
    next big =>
      obtain ⟨_, _, rfl, found, payload⟩ := held
      obtain ⟨below, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
      rw [ite_eq_right big]
      exact ⟨_, rfl, numbers below found payload⟩
  | .natural, _, _, _, _, ⟨_, eq⟩, held, related => by
    subst eq
    rw [Answer.At] at held
    refine MpzGhost.natOf_of_natRep (state := s) numbers ?_ related
    split at held
    next small => exact .inl ⟨small, held⟩
    next big => exact .inr ⟨Nat.le_of_not_lt big, held⟩
  | .text, _, _, _, holds, has, held, related => by
    rcases has with ⟨_, rfl⟩ | ⟨_, member, _⟩
    · exact @CertiLean.Source.Model.StringAt.holds _ _ _ _ .constant _ _ held (holds.text rfl) related
    · cases member
  | .bytes, _, _, _, holds, ⟨_, _, eq⟩, held, related => by
    subst eq
    obtain ⟨_, _, _, _, rfl, found, payload⟩ := held
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    exact holds.bytes rfl _ _ found _ _ _ payload
  | .external _, _, _, _, _, ⟨_, eq⟩, held, _ => by
    subst eq
    exact held.elim
  | .task _, _, _, _, _, has, held, _ | .promise _, _, _, _, _, has, held, _ => by
    rw [Shape.Has] at has
    subst has
    exact held.elim
  | .array _ element, _, _, _, holds, ⟨_, xs, eq, _, all⟩, held, related => by
    subst eq
    obtain ⟨_, _, _, capacity, vs, rfl, found, payload, each⟩ := held
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    obtain ⟨words, ⟨fields, sized, slots, -, -⟩, relateds⟩ :=
      holds.array (by rw [Shape.any]; rfl) _ _ _ _ _ found payload
    have valid := rel.sourceWellFormed.validObjects _ _ found
    rw [CertiLean.Runtime.HeapObject.Valid, payload] at valid
    have inner : Holds (fun p => element.any p) w s m :=
      holds.mono fun p on => by rw [Shape.any, on, Bool.or_true]
    have slotwise : ∀ (xs : List Answer) {vs : List SourceValue} {words : List Value},
        (∀ y ∈ xs, element.Has [] y) → Answer.AllAt s xs vs → w.ArgumentsRelation vs words →
        Contract.SpellsAll ghost m xs words := by
      intro xs
      induction xs with
      | nil =>
        intro vs words _ each relateds
        cases vs with
        | nil => cases relateds; trivial
        | cons => exact each.elim
      | cons y ys ih =>
        intro vs words all each relateds
        cases vs with
        | nil => exact each.elim
        | cons =>
          cases relateds with
          | cons one more =>
            exact ⟨spells rel numbers element inner (all y List.mem_cons_self) each.1 one,
              ih (fun z inside => all z (List.mem_cons_of_mem _ inside)) each.2 more⟩
    exact ⟨_, capacity, words, rfl, sized.symm ▸ fields, slots,
      slotwise xs all each (.of_getElem (valid.2.2.2.2.1.trans sized.symm) relateds)⟩
  | .node tag shapes scalars, _, _, _, holds, ⟨xs, area, eq, all, bytes⟩, held, related => by
    subst eq
    obtain ⟨a, _, vs, rfl, found, tagged, payload, each⟩ := held
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    have block := rel.constructors _ _ _ _ _ found payload
    obtain ⟨words, relateds, loads⟩ := choose (w := w)
      (P := fun i word => m.load .int64 (w.embedding a) (Int.ofNat (8 + 8 * i)) = some word)
      fun i v field => by
        obtain ⟨word, one, load⟩ := rel.objectFieldLoad found payload field
        exact ⟨word, ⟨one, block.objectFieldsAllocated i v field⟩, load⟩
    refine ⟨_, words, rfl, tagged ▸ ⟨block.layout.validBlock, block.layout.tagFits,
      block.layout.tagRead⟩, loads, fun i byte found' => ?_,
      spellsAll rel numbers shapes (holds.mono fun p on => by rw [Shape.any, on, Bool.or_true]) all
        each relateds⟩
    cases scalars with
    | nil =>
      rw [ScalarFields] at bytes
      subst bytes
      cases found'
    | cons =>
      have read := (holds.area (by rw [Shape.any]; rfl) _ _ _ _ _ found payload).scalarRead i byte
        found'
      rw [length each]
      simpa using read
  | .either left _, _, _, _, holds, .inl has, held, related =>
    spells rel numbers left (holds.mono fun p on => by rw [Shape.any, on, Bool.true_or]) has held
      related
  | .either _ right, _, _, _, holds, .inr has, held, related =>
    spells rel numbers right (holds.mono fun p on => by rw [Shape.any, on, Bool.or_true]) has held
      related

/-- The trees of a list, one by one. -/
theorem spellsAll (rel : AllocationStateRelation ids reserved w s m)
    (numbers : ghost.Ties w s.heap m) :
    ∀ (shapes : List Shape) {xs : List Answer} {vs : List SourceValue} {words : List Value},
      Holds (fun p => Shape.anyOf p shapes) w s m → Shape.HasAll [] shapes xs → Answer.AllAt s xs vs →
      w.ArgumentsRelation vs words → Contract.SpellsAll ghost m xs words
  | [], _, vs, _, _, eq, each, relateds => by
    rw [Shape.HasAll] at eq
    subst eq
    cases vs with
    | nil => cases relateds; trivial
    | cons => exact each.elim
  | shape :: shapes, _, vs, _, holds, ⟨_, _, eq, head, tail⟩, each, relateds => by
    subst eq
    cases vs with
    | nil => exact each.elim
    | cons =>
      cases relateds with
      | cons one more =>
        exact ⟨spells rel numbers shape (holds.mono fun p on => by rw [Shape.anyOf, on, Bool.true_or])
            head each.1 one,
          spellsAll rel numbers shapes
            (holds.mono fun p on => by rw [Shape.anyOf, on, Bool.or_true]) tail each.2 more⟩

end

/-- What the source step reads at an argument, the C function reads at its word. -/
theorem readsParam (rel : AllocationStateRelation ids reserved w s m)
    (numbers : ghost.Ties w s.heap m) {p : ForeignParam} {v : SourceValue} {x : Answer} {word : Value}
    (tags : p.isHandle = true → OtherHeaders w.embedding s.heap m ∧ PayloadPart ExternalHeld false w s m)
    (tasks : p.readsTask = true → TasksHeld w s m)
    (holds : Holds (fun q => p.any q) w s m) (read : p.Reads s v x) (related : w.ValueRelation v word) :
    Contract.ReadsParam ghost m p word x := by
  cases p with
  | erased => exact read.elim
  | scalar kind count =>
    obtain ⟨n, below, rfl, rfl⟩ := read
    exact ⟨n, below,
      related.representation.target_unique (EndToEnd.valueRelation_scalarValue _ _), rfl⟩
  | borrowedData =>
    obtain ⟨layout, ⟨shape, has⟩, held⟩ := read
    exact ⟨layout, ⟨shape, has⟩, spells rel numbers shape (holds.mono fun _ _ => rfl) has held related⟩
  | borrowed shape | owned shape =>
    exact ⟨read.1, spells rel numbers shape holds read.1 read.2 related⟩
  | sent shape =>
    obtain ⟨y, which, has, held⟩ := read
    exact ⟨y, which, has, spells rel numbers shape holds has held related⟩
  | given =>
    refine read.2.imp id fun ⟨same, _, _, state, eq, found, counted, payload, waits⟩ => ?_
    subst eq
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    have block := (tasks rfl).taskBlock found counted
    rw [payload] at block
    cases state with
    | finished value => exact (waits value rfl).elim
    | _ =>
      obtain ⟨header, empty, ⟨data, load, there⟩, -⟩ := block
      exact ⟨same, _, data, rfl, header, empty, load, there⟩
  | task =>
    obtain ⟨_, _, state, rfl, found, counted, payload, rfl⟩ := read
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    have block := (tasks rfl).taskBlock found counted
    rw [payload] at block
    cases state with
    | finished value =>
      obtain ⟨header, ⟨word, related, load⟩, freed⟩ := block
      have valid := rel.sourceWellFormed.validObjects _ _ found
      simp only [CertiLean.Runtime.HeapObject.Valid, payload] at valid
      exact ⟨_, word, _, rfl, header, load, freed,
        .inr ⟨CertiLean.Tactic.Certify.RefCall.ne_null valid.2.2.2 related, rfl, rfl⟩⟩
    | _ =>
      obtain ⟨header, empty, ⟨data, load, there⟩, -⟩ := block
      exact ⟨_, _, data, rfl, header, empty, load, .inl ⟨rfl, there, rfl⟩⟩
  | handle shared =>
    obtain ⟨_, _, cls, data, rfl, found, tag, payload, rfl⟩ := read
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    have ⟨headers, words⟩ := tags rfl
    exact ⟨_, cls, rfl, tag ▸ headers _ _ found
      (by rintro ⟨_, _, _, eq⟩; rw [payload] at eq; cases eq) (rel.heapBlockValid found),
      words _ _ found nofun cls data payload, rfl⟩

/-- The arguments of a call, for the parameters that the C function has. -/
theorem readsParams (rel : AllocationStateRelation ids reserved w s m)
    (numbers : ghost.Ties w s.heap m) : ∀ {ps : List ForeignParam} {vs args : List SourceValue}
      {inputs : List Answer} {words : List Value},
      ((ps.filter fun p => !p.isErased).any ForeignParam.isHandle = true →
        OtherHeaders w.embedding s.heap m ∧ PayloadPart ExternalHeld false w s m) →
      ((ps.filter fun p => !p.isErased).any ForeignParam.readsTask = true → TasksHeld w s m) →
      Holds (fun q => (ps.filter fun p => !p.isErased).any (·.any q)) w s m →
      ForeignCall.Reads s ps vs args inputs → w.ArgumentsRelation args words →
      Contract.ReadsParams ghost m (ps.filter fun p => !p.isErased) words inputs
  | [], _, _, _, _, _, _, _, ⟨_, empty, unread⟩, related => by
    subst empty unread
    cases related
    exact ⟨rfl, rfl⟩
  | p :: ps, _, _, _, _, tags, tasks, holds, ⟨v, rest, _, more⟩, related => by
    cases erased : p.isErased
    · rw [erased] at more
      obtain ⟨args, x, inputs, rfl, rfl, one, more⟩ := more
      have shown : (p :: ps).filter (fun p => !p.isErased) = p :: ps.filter fun p => !p.isErased :=
        List.filter_cons_of_pos (by rw [erased]; rfl)
      rw [shown] at tags tasks holds ⊢
      cases related with
      | cons head tail =>
        exact ⟨_, _, _, _, rfl, rfl,
          readsParam rel numbers (fun on => tags (by rw [List.any_cons, on, Bool.true_or]))
            (fun on => tasks (by rw [List.any_cons, on, Bool.true_or]))
            (holds.mono fun q on => by rw [List.any_cons, on, Bool.true_or]) one head,
          readsParams rel numbers (fun on => tags (by rw [List.any_cons, on, Bool.or_true]))
            (fun on => tasks (by rw [List.any_cons, on, Bool.or_true]))
            (holds.mono fun q on => by rw [List.any_cons, on, Bool.or_true]) more tail⟩
    · rw [erased] at more
      have hidden : (p :: ps).filter (fun p => !p.isErased) = ps.filter fun p => !p.isErased :=
        List.filter_cons_of_neg (by rw [erased]; decide)
      rw [hidden] at tags tasks holds ⊢
      exact readsParams rel numbers tags tasks holds more related

/-- The arguments of the C call are those of the Lean call without the erased ones. -/
theorem present : ∀ {ps : List ForeignParam} {vs args : List SourceValue} {inputs : List Answer},
    ForeignCall.Reads s ps vs args inputs → presentBy (ps.map ForeignParam.isErased) vs = args
  | [], _, _, _, ⟨empty, same, _⟩ => by rw [empty, same]; rfl
  | p :: ps, _, _, _, ⟨_, _, rfl, more⟩ => by
    rw [List.map_cons, presentBy]
    cases erased : p.isErased
    · rw [erased] at more
      obtain ⟨_, _, _, rfl, _, _, more⟩ := more
      exact congrArg (_ :: ·) (present more)
    · rw [erased] at more
      exact present more

/-! ## The call -/

/-- The argument at a position is related to the word there, and beyond the last one both are `box(0)`. -/
theorem argumentAt {args : List SourceValue} {words : List Value}
    (related : w.ArgumentsRelation args words) (i : Nat) :
    w.ValueRelation (args.getD i (.tagged 0)) (words.getD i (.long (taggedWord 0))) := by
  induction related generalizing i with
  | nil => exact ⟨.tagged 0 (by decide), trivial⟩
  | cons head _ ih =>
    cases i with
    | zero => exact head
    | succ i => exact ih i

/-- One more reference to each of the values. -/
private theorem retain (increment : KeepsIncrementZero good) {vs : List SourceValue}
    (steps : CertiLean.Runtime.Increments vs s t) : ∀ {m : Memory.State} {words : List Value},
      AllocationStateRelation ids reserved w s m → WithCounts 0 good w s m →
      w.ArgumentsRelation vs words →
      ∃ out, Contract.IncrementWords words m out ∧
        StepsTo (WithCounts 0 good) ids reserved w m w t out := by
  induction steps with
  | nil =>
    intro _ _ rel held related
    cases related
    exact ⟨_, rfl, .refl rel held⟩
  | cons first _ ih =>
    intro _ _ rel held related
    cases related with
    | cons head tail =>
      obtain ⟨_, one, ran⟩ := StepsTo.exists_increment increment rel held head first
      obtain ⟨out, rest, more⟩ := ih one.relation one.tied tail
      exact ⟨out, ⟨_, ran.runs, rest⟩, one.trans more⟩

/-- The release of each of the values. -/
private theorem release (releases : ReleasesObjects (WithCounts 0 good)) :
    ∀ {vs : List SourceValue} {s : CertiLean.Runtime.State} {m : Memory.State} {words : List Value},
      ForeignCall.Releases vs s t → AllocationStateRelation ids reserved w s m →
      WithCounts 0 good w s m → w.ArgumentsRelation vs words →
      ∃ out, Contract.DecrementWords words m out ∧
        StepsTo (WithCounts 0 good) ids reserved w m w t out
  | [], _, _, _, same, rel, held, related => by
    cases same
    cases related
    exact ⟨_, rfl, .refl rel held⟩
  | v :: _, _, _, _, ⟨_, first, rest⟩, rel, held, related => by
    have object : v.IsObject := by
      cases v with
      | scalar => cases first with | tail step => cases step
      | _ => trivial
    cases related with
    | cons head tail =>
      obtain ⟨_, one, steps⟩ := releases.exists_decrementWord rel held head object first
      obtain ⟨out, more, later⟩ := release releases rest steps.relation steps.tied tail
      exact ⟨out, ⟨_, one, more⟩, steps.trans later⟩

/-- The arguments at the parameters with a property `p` are related. -/
private theorem takes_related (p : Answer → ForeignParam → Bool) {args : List SourceValue} {words : List Value}
    (related : w.ArgumentsRelation args words) : ∀ (ps : List ForeignParam) (inputs : List Answer),
    w.ArgumentsRelation (ForeignCall.takes p ps inputs args) (ForeignCall.takes p ps inputs words) := by
  suffices all : ∀ qs : List (ForeignParam × Answer),
      w.ArgumentsRelation ((qs.zip args).filterMap fun (q, v) => if p q.2 q.1 then some v else none)
        ((qs.zip words).filterMap fun (q, v) => if p q.2 q.1 then some v else none) from
    fun ps inputs => all (ps.zip inputs)
  induction related with
  | nil => intro qs; cases qs <;> exact .nil
  | cons head _ ih =>
    intro qs
    cases qs with
    | nil => exact .nil
    | cons q qs =>
      cases on : p q.2 q.1 <;>
        simp only [List.zip_cons_cons, List.filterMap_cons, on, ite_true, ite_false,
          Bool.false_eq_true]
      · exact ih qs
      · exact .cons head (ih qs)

/-- What a tie must say of the objects that a row reads, releases and gives to another thread. -/
structure Access (c : ForeignCall)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  releases : c.visible.any ForeignParam.isOwned = true → ReleasesObjects (WithCounts 0 good)
  shares : c.visible.any ForeignParam.isGiven = true → SharesObjects (WithCounts 0 good)
  tags : c.visible.any ForeignParam.isHandle = true → ∀ {w s m}, good w s m →
    OtherHeaders w.embedding s.heap m ∧ PayloadPart ExternalHeld false w s m
  tasks : c.visible.any ForeignParam.readsTask = true → ∀ {w s m}, good w s m → TasksHeld w s m
  holds : ∀ {w s m}, good w s m → Holds c.reads w s m

/-- **Every call of a row with the answer that the source step chose refines this step**, and from each related memory
there is one. -/
theorem call [route : ghost.Route base] {gives : ForeignAnswers} {c : ForeignCall}
    (law : Laws ghost base fresh good) (access : Access c good) {values : List SourceValue}
    {r : SourceValue} (step : c.Step gives values s t r) :
    ∃ part, (Contract.foreignEntry gives c).parts part ∧
      EachRefines (WithCounts 0 good) ids ((Contract.foreignEntry gives c).within part ghost)
        (presentBy c.dropped values) s t r := by
  obtain ⟨args, inputs, x, u, v, g, reads, has, ⟨own, narrow⟩, fits, inc, drop, share, eq⟩ := step
  refine ⟨_, ⟨inputs, x, own, rfl⟩, fun reserved w m words rel held live related => ?_⟩
  rw [show presentBy c.dropped values = args from present reads] at related
  have input := readsParams rel (law.table.tie held.2).2 (fun on => access.tags on held.2)
    (fun on => access.tasks on held.2) (access.holds held.2) reads related
  have shares : Shares w args words x.kept := fun i inside =>
    ⟨reads.isObject i (List.mem_filter.mp (has.shared i inside)).2, argumentAt related i⟩
  have kept : ∀ is : List Nat, w.ArgumentsRelation (is.map (args.getD · (.tagged 0)))
      (is.map (words.getD · (.long (taggedWord 0)))) := by
    intro is
    induction is with
    | nil => exact .nil
    | cons i _ ih => exact .cons (argumentAt related i) ih
  obtain ⟨mid, raised, first⟩ := retain law.table.increment inc rel held (kept x.kept)
  have second : ∃ last, Contract.DecrementWords (c.released inputs words) mid last ∧
      StepsTo (WithCounts 0 good) ids reserved w mid w v last := by
    cases on : c.visible.any ForeignParam.isOwned with
    | true =>
      exact release (access.releases on) drop first.relation first.tied
        (takes_related _ related _ _)
    | false =>
      rw [ForeignCall.released_eq_nil on] at drop ⊢
      cases drop
      exact ⟨mid, rfl, .refl first.relation first.tied⟩
  obtain ⟨last, lowered, second⟩ := second
  have before := first.trans second
  have third : ∃ shared, Contract.MarkRun (c.given inputs words) last shared ∧
      StepsTo (WithCounts 0 good) ids reserved w last w g shared := by
    cases on : c.visible.any ForeignParam.isGiven with
    | true =>
      exact access.shares on before.relation before.tied (takes_related _ related _ _) share
    | false =>
      rw [ForeignCall.given_eq_nil on] at share ⊢
      cases share
      exact ⟨last, .done, .refl before.relation before.tied⟩
  obtain ⟨shared, marked, third⟩ := third
  have both := before.trans third
  have called : Contract.Called ghost c inputs x words m shared :=
    ⟨input, has, narrow, fits, ⟨mid, last, raised, lowered, marked⟩, roomy law both.relation both.tied.2⟩
  obtain ⟨word, out, -, returned⟩ := called.exists_builds (fun _ => 0) route.framed
  refine ⟨⟨word, out, ⟨inputs, x, own, shared, called, returned⟩, shared, called, returned⟩, ?_⟩
  rintro word out ⟨-, _, called', returned⟩
  cases called.functional called'
  obtain ⟨later, steps, ptr⟩ := returns law both.relation both.tied
    (fun b h => both.frame.validBlock (live b h)) shares fits returned
  rw [eq] at steps ptr
  exact ⟨later, both.trans steps, ptr⟩

/-! ## The calls of a program -/

/-- The external function of a row. -/
def callee (c : ForeignCall) : Clight.Fundef :=
  (Contract.foreignEntry .none c).fundef

/-- What the kernel checks of the definitions of a program: its function at the C name of the row, if
there is one, is the external function of the row. -/
def Externals (c : ForeignCall) (program : CheckedProgram) : Prop :=
  functionAt program.input.definitions (LP64ClightContext.sourceIdentifier c.symbol) = none ∨
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier c.symbol) =
      some (callee c)

/-! ## The tie of the counted route -/

/-- **The tie of the counted route accepts every answer**, at every switch. With releases (`drops`) it
takes an external object of every class: the C loop frees one of a plain class (`PlainClass`), and the
source model has no step for the last release of another one, whose finalizer may release Lean
objects. -/
theorem laws {need : RouteConfig} {code : Name → Value} {strings : Prop} (framed : ghost.Framed) :
    Laws ghost.headed base
      (fun w o m b => RouteTie.Fresh need code strings ghost.headed w o m b true)
      (RouteTie need code strings ghost.headed base) where
  insert := RouteTie.keepsInsert true
  number := fun reading =>
    have h := RouteTie.Fresh.bigNumber reading
    { h with released := fun on => (h.released on).withContainers }
  text := .text
  bytes := by
    intro w m b capacity data made
    have buf := made.buffer
    have header := buf.special (by decide)
    exact {
      released := fun _ => ReleasedObjects.Fresh.withContainers (containers := false) <|
        .of_cascades (.inr (.inr (.inr (.inl ⟨rfl, .scalarArray,
          .inr (.inl ⟨rfl, _, _, _, _, rfl⟩)⟩))))
      scalarHeaders := by
        rintro _ _ (⟨_, _, _, _, _, e⟩ | ⟨rfl, -⟩ | ⟨_, _, _, e, _⟩) -
        · cases e
        · exact header
        · cases e
      others := fun _ _ valid => ⟨valid,
        (by decide : CertiLean.Runtime.SpecialTag.scalarArray.encode < UInt32.size), header.tagRead⟩
      byteArrays := fun _ _ _ _ payload => by cases payload; exact made.bytes
      byteSpace := fun _ _ _ _ payload => by
        cases payload
        exact ⟨buf.tag, buf.capacity, buf.fits⟩
      byteOwner := fun _ _ _ _ _ payload => by
        cases payload
        exact ⟨buf.allocation (by decide), buf.free (by decide), buf.write (by decide)⟩ }
  record := fun scalar => {
    released := fun _ => ReleasedObjects.Fresh.withContainers (containers := false) <|
      .of_cascades (.inl ⟨_, _, _, rfl⟩)
    scalarHeap := fun _ _ _ _ payload => by cases payload; exact scalar }
  array := fun array header related =>
    .countedArray array header fun _ below inside => related.getElem below inside
  external := by
    intro w m b cls shared made
    exact {
      externals := fun _ _ _ eq => by cases eq; exact made.words
      released := fun _ =>
        ReleasedObjects.Fresh.withContainers (containers := false) (.of_external rfl)
      scalarHeaders := by
        rintro _ _ (⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ | ⟨rfl, _, _, e, named⟩) -
        · cases e
        · cases e
        · cases e
          exact made.header named
      others := fun _ _ _ => made.tag
      tasks := fun _ _ => made.frees }
  task := by
    intro w m b kept state unfinished made
    exact {
      released := fun _ =>
        ReleasedObjects.Fresh.withContainers (containers := false) (.of_children_eq_none rfl)
      others := fun _ _ valid => ⟨valid,
        (by decide : CertiLean.Runtime.SpecialTag.task.encode < UInt32.size), made.header.tagRead⟩
      tasks := fun _ _ => by
        cases state with
        | finished value => exact absurd rfl (unfinished value)
        | _ => exact ⟨made.header, made.empty, made.data, made.value, made.implementation⟩ }
  promise := by
    intro w m b shared t task related made
    exact {
      released := fun _ =>
        ReleasedObjects.Fresh.withContainers (containers := false) (.of_children_eq_none rfl)
      others := fun _ _ valid => ⟨valid,
        (by decide : CertiLean.Runtime.SpecialTag.promise.encode < UInt32.size), made.header.tagRead⟩
      tasks := fun _ _ => ⟨made.header, _, related, made.result⟩ }
  table := RouteTie.tableKeeps framed

/-- The switches of the tie that a row needs for what it reads, releases and gives to a new task. The loop that
shares a value visits the children that a release of it would free, so it needs `drops` too. A row at which other
threads act needs the parts that survive this (`RouteNeeds.survives`). -/
def needs (c : ForeignCall) : RouteNeeds where
  drops := c.visible.any ForeignParam.isOwned || c.concurrent
  closures := false
  tags := c.visible.any ForeignParam.isHandle
  scalars := c.reads Shape.hasArea
  arrays := c.reads Shape.isText || c.reads Shape.isArray
  bytes := c.reads Shape.isBytes
  handles := c.visible.any ForeignParam.isHandle
  cells := c.concurrent
  tasks := c.concurrent

/-- The tie at the switches `need` has what the row reads, releases and shares. It accepts every answer. -/
def supports (need : RouteConfig) (c : ForeignCall) : Bool :=
  (!(needs c).drops || need.drops) && (!(needs c).tags || need.tags && need.handles) &&
    (!(needs c).scalars || need.scalars) && (!(needs c).arrays || need.arrays) &&
    (!(needs c).bytes || need.bytes) && (!c.concurrent || need.survives)

/-- The switches of a row at which other threads act have the parts of the tie that survive this. -/
theorem survives {need : RouteConfig} {c : ForeignCall} (on : supports need c = true)
    (acts : c.concurrent = true) : need.survives = true := by
  have last := (Bool.and_eq_true_iff.mp on).2
  rwa [acts, Bool.not_true, Bool.false_or] at last

/-- **The tie of the counted route has what a row reads, releases and shares**, at the switches of the row. -/
theorem access {need : RouteConfig} {code : Name → Value} {strings : Prop} {c : ForeignCall}
    (framed : ghost.Framed) (on : supports need c = true)
    (used : c.reads Shape.isText = true → strings) :
    Access c (RouteTie need code strings ghost.headed base) := by
  have acts (yes : c.visible.any ForeignParam.isGiven = true) :=
    RouteNeeds.survives_iff.mp (survives on (ForeignCall.concurrent_of_given yes))
  have row := on
  simp only [supports, needs, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at on
  obtain ⟨⟨⟨⟨⟨drops, tags⟩, scalars⟩, arrays⟩, bytes⟩, -⟩ := on
  have given {a b : Bool} (h : a = false ∨ b = true) (yes : a = true) : b = true :=
    h.resolve_left (by rw [yes]; exact nofun)
  exact {
    releases := fun yes => RouteTie.releasesObjects framed (given drops (by rw [yes]; rfl))
    shares := fun yes => RouteTie.sharesObjects framed (acts yes).1 (acts yes).2.1
    tags := fun yes _ _ _ held =>
      have both := tags.resolve_left (by rw [yes]; exact nofun)
      ⟨held.others both.1, held.externals both.2⟩
    tasks := fun yes _ _ _ held =>
      held.tasks (RouteNeeds.survives_iff.mp (survives row (ForeignCall.concurrent_of_task yes))).2.1
    holds := fun held => {
      text := fun yes => ((held.reads (given arrays (by rw [yes]; rfl))).2 (used yes)).1
      array := fun yes => (held.reads (given arrays (by rw [yes, Bool.or_true]))).1
      bytes := fun yes => held.byteArrays (given bytes yes)
      area := fun yes => held.scalarHeap (given scalars yes) } }

end CertiLean.CompCert.V318.Concrete.Runtime.ForeignCalls

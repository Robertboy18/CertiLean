/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.PromiseCall
public import CertiLean.Contract.Ref
public import CertiLean.Contract.StepsTo
public import CertiLean.Simulation.Concrete.Call.Present
public import CertiLean.Source.Claim.ForeignCall

/-!
# What other threads change in the memory of C

`Moves` is the step of a `Source.Model.Change` on the memory: the store of a count word, the free of a block,
the allocation and sharing of new objects, or the stores of a value. The changes of the source heap name an
object by its address, and a memory has its block. So `Moves` takes the block of each address, `names`.

`Entry.beside e dropped own others` is the contract `e` of a function beside other threads: its calls, each with the
changes of an interleaving before and after it.

**What it asks of the runtime.** The stacks and the programs of the other threads are not in the memory of the
model, and neither is the scheduler. So for a given memory the changes at a call can be different. The contract has
one part for each interleaving at a call that `others` has (`Source.Model.Interleaving`): changes, a step `own` of the
calling thread, and changes after it. From each memory that represents the first heap, the runtime has a call that
follows the interleaving (`Follows`). There the other threads make the same changes at the blocks of the same objects,
and the calling thread has a call of `e` that represents its step. Where new objects lie, and which bytes they leave
open, is the choice of the runtime. The whole is one call of the runtime. So it needs no call of the calling thread
alone where `others` has none without changes.

* `includesOf_beside_alone`: a runtime with the calls of `e` meets the contract where the calling thread is alone.
* `includesOf_beside`: with these calls and the changes that a runtime allows around them (`Interleaves`), it meets the
  contract for all interleavings of these changes.
* `includesOf_beside_iff`: the contract asks for each interleaving on its own.
* `Interface.beside`: the runtime with any number of other threads around its calls. It allows all changes
  (`interleaves_beside`).

A claim holds for every `others`. `Moves` says which blocks a change can be about: a shared object lies in a block that
`free` takes, with a shared count in its first word, a task, a reference or a thunk gets a value only at such a block
with its header, and only a word that another thread can have. docs/TRUST.md (Other threads) says what the contract
means for the real runtime.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.EmitC
open CertiLean.Source.Model (Answer CallStep CellKind Change ForeignAnswers ForeignCall Interleaving)

/-- The word of a value that may be missing: null when there is none. The object of an address lies at the block
that `names` gives. -/
def WordOf (names : SourceAddress → Block) : Option SourceValue → Value → Prop
  | none, word => word = .long 0
  | some v, word => ValueRelation names v word

/-- **The block `b` has a count that threads share**: a negative one that is not frozen (`LEAN_RC_STICKY_DROP`,
lean.h:672). Nothing says that the block holds an object. -/
def SharedAt (m : Memory.State) (b : Block) : Prop :=
  ∃ rc, DecRef.CountAt m b Offset.zero rc ∧ rc.toInt < 0 ∧ CertiLean.Runtime.RcModel.isDropStopped rc = false

/-- **A word that another thread can store**: a tagged one, a pointer to a block with the count of a persistent
object, or one to a block that `free` takes with a count that threads share (`Source.Model.Common`). A persistent object
can be a static, which `free` does not take. Nothing says that the block holds an object. -/
def CommonWord (m : Memory.State) (word : Value) : Prop :=
  (∃ n, word = .long (taggedWord n)) ∨
    ∃ b rc, word = .pointer b Offset.zero ∧ DecRef.CountAt m b Offset.zero rc ∧
      (rc.toInt = 0 ∨ rc.toInt < 0 ∧ (m.mallocFree b).isSome = true)

/-- **The step of a change on the memory**, where the object of an address lies at the block that `names` gives. It
asks for what the source step (`Change.Step`) says of the object: a task, a reference or a thunk that gets a value has
its header and a shared count that is not frozen, and each word that is stored is one that another thread can have
(`CommonWord`). So no change is about an object that only the calling thread has. A shared object lies in a block that
`free` takes: `malloc` gave it (`Memory.State.mallocFree`). So no change is about a static or a local variable of C.

* `count`: the count word of a shared object gets another negative value, and a frozen count stays frozen.
* `free`: the block of a shared object is freed.
* `make`: the objects of the tree are allocated, each in a new block, and `lean_mark_mt` shares them. The
  block of the first one is that of the address `start`, and so on in the order of the source step.
* `cell`: a new thunk, reference or finished task gets the word of its value, and `lean_mark_mt` shares it.
* `finish`: `m_value` of a task without a value gets the word, and `m_imp` null (`resolve_core`, object.cpp:948-957).
* `write`: `m_value` of a reference gets the word, or null (io.cpp:1525-1601).
* `force`: `m_closure` of a thunk without a value gets null, and `m_value` the word if there is one
  (`lean_thunk_get_core`, object.cpp:548-571). -/
inductive Moves (ghost : MpzGhost) (names : SourceAddress → Block) :
    Change → Memory.State → Memory.State → Prop
  | count {a : SourceAddress} {old rc : Int32} {m out : Memory.State}
      (read : DecRef.CountAt m (names a) Offset.zero old) (shared : old.toInt < 0)
      (frees : (m.mallocFree (names a)).isSome = true) (negative : rc.toInt < 0)
      (frozen : CertiLean.Runtime.RcModel.isDropStopped old = true →
        CertiLean.Runtime.RcModel.isDropStopped rc = true)
      (store : m.store .int32 (names a) 0 (.int rc.toUInt32) = some out) :
      Moves ghost names (.count a rc) m out
  | free {a : SourceAddress} {m out : Memory.State} (shared : SharedAt m (names a))
      (freed : m.mallocFree (names a) = some out) : Moves ghost names (.free a) m out
  | make {start : SourceAddress} {x : Source.Model.Answer} {parts : List SourceValue} {words : List Value}
      {m mid out : Memory.State} {v : Value} {bs : List Block}
      (related : List.Forall₂ (ValueRelation names) parts words) (common : ∀ word ∈ words, CommonWord m word)
      (kept : m.PreservesExistingBlocks mid)
      (new : NewBlocks m mid bs) (placed : ∀ i b, bs[i]? = some b → names (start + i) = b)
      (made : Made ghost words mid x bs v) (shares : MarkRun [v] mid out) :
      Moves ghost names (.make start x parts) m out
  | cell {start : SourceAddress} {k : CellKind} {v : SourceValue} {word : Value} {m mid out : Memory.State}
      (related : ValueRelation names v word) (common : CommonWord m word) (placed : names start = m.nextBlock)
      (made : RefCell.Make k [word] m (.pointer m.nextBlock Offset.zero) mid)
      (shares : MarkRun [.pointer m.nextBlock Offset.zero] mid out) : Moves ghost names (.cell start k v) m out
  | finish {task : SourceAddress} {v : SourceValue} {word : Value} {m out : Memory.State}
      (object : SpecialHeader .task m (names task)) (shared : SharedAt m (names task))
      (related : ValueRelation names v word) (common : CommonWord m word)
      (waits : m.load .int64 (names task) 8 = some (.long 0))
      (data : ∃ data, m.load .int64 (names task) 16 = some data ∧ data ≠ .long 0)
      (stores : PromiseCall.Stores (names task) word m out) : Moves ghost names (.finish task v) m out
  | write {a : SourceAddress} {v : Option SourceValue} {word : Value} {m out : Memory.State}
      (object : SpecialHeader .ref m (names a)) (shared : SharedAt m (names a)) (related : WordOf names v word)
      (common : ∀ x, v = some x → CommonWord m word) (store : m.store .int64 (names a) 8 word = some out) :
      Moves ghost names (.write a v) m out
  | force {a : SourceAddress} {v : Option SourceValue} {word : Value} {m out : Memory.State}
      (object : SpecialHeader .thunk m (names a)) (shared : SharedAt m (names a)) (related : WordOf names v word)
      (common : ∀ x, v = some x → CommonWord m word) (empty : m.load .int64 (names a) 8 = some (.long 0))
      (stores : PromiseCall.Stores (names a) word m out) : Moves ghost names (.force a v) m out

/-! ## An interleaving and the memories that follow it -/

/-- `names` gives the blocks of the world `w`. -/
def Names (names : SourceAddress → Block) (w : BlockAllocation) : Prop :=
  ∀ a < w.sourceNext, names a = w.embedding a

/-- **The memory `m` represents the state `s`, and the words represent the values `vs`**, at the tie `good`. The object
of each address of `s` lies at the block that `names` gives. -/
def Represents (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (ids : ProjectionHeaderClight.Identifiers) (names : SourceAddress → Block) (s : CertiLean.Runtime.State)
    (vs : List SourceValue) (m : Memory.State) (words : List Value) : Prop :=
  ∃ w, AllocationStateRelation ids (fun _ => False) w s m ∧ good w s m ∧ w.ArgumentsRelation vs words ∧ Names names w

/-- **The tie `good` survives the changes of other threads.** At every related world, heap and memory with the
tie, each list of changes on the heap is one on the memory, with the blocks of the later world, and the tie
holds after it. -/
def Survives (ghost : MpzGhost)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄ ⦃w : BlockAllocation⦄
    ⦃s t : CertiLean.Runtime.State⦄ ⦃m : Memory.State⦄ ⦃cs : List Change⦄,
    AllocationStateRelation ids reserved w s m → good w s m →
    (∀ b, reserved b → m.validBlock b) → Change.Run Change.Step cs s t →
    ∃ later out, StepsTo good ids reserved w m later t out ∧
      ∀ names, Names names later → Change.Run (Moves ghost names) cs m out

/-- A related memory represents the heap, at the blocks of the world. -/
theorem Represents.of_relation {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {w : BlockAllocation}
    {s : CertiLean.Runtime.State} {m : Memory.State} {vs : List SourceValue} {words : List Value}
    (relation : AllocationStateRelation ids reserved w s m) (tied : good w s m)
    (related : w.ArgumentsRelation vs words) : Represents good ids w.embedding.toBlock s vs m words :=
  ⟨w, ⟨relation.sourceNext_eq, relation.targetNext_eq, relation.sourceWellFormed, fun _ _ => False.elim,
    relation.constructors⟩, tied, related, fun _ _ => rfl⟩

/-- **The calls that follow the interleaving `x`**, where `calls` are those of the calling thread alone. The memory
before the call represents the first heap of `x`, with the object of each address at the block that `names` gives. The
other threads make the changes of `x` at the blocks of the objects. The call of the calling thread leaves a memory that
represents the heap after its step, and new objects lie in new blocks. The choice of these blocks is free. `dropped`
marks the arguments of the Lean function that the C function does not have. -/
def Follows (x : Interleaving) (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (ids : ProjectionHeaderClight.Identifiers) (names : SourceAddress → Block) (dropped : List Bool)
    (calls : Outcomes) : Outcomes :=
  fun ghost args m v out => Represents good ids names x.first (presentBy dropped x.arguments) m args ∧
    ∃ blocks mid last, (∀ a < x.first.next, blocks a = names a) ∧ Change.Run (Moves ghost blocks) x.before m mid ∧
      calls ghost args mid v last ∧ Represents good ids blocks x.left [x.result] last [v] ∧
        (∀ a, x.entered.next ≤ a → a < x.left.next → ¬ mid.validBlock (blocks a)) ∧
          Change.Run (Moves ghost blocks) x.after last out

variable {x : Interleaving} {own : CallStep} {others fewer : Interleaving → Prop} {dropped : List Bool}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {ghost : MpzGhost}
  {ids : ProjectionHeaderClight.Identifiers} {names : SourceAddress → Block} {m : Memory.State} {args : List Value}

/-- **From each memory that represents the first heap there is a call that follows the interleaving**, when the tie
survives the changes of other threads and each call of the calling thread refines its step. -/
theorem exists_follows {calls : Outcomes} (runs : x.Runs own) (survives : Survives ghost good)
    (refines : EachRefines good ids (calls ghost) (presentBy dropped x.arguments) x.entered x.left x.result)
    (start : Represents good ids names x.first (presentBy dropped x.arguments) m args) :
    ∃ v out, Follows x good ids names dropped calls ghost args m v out := by
  obtain ⟨w, relation, tied, related, agree⟩ := id start
  obtain ⟨middle, mid, steps, moves⟩ := survives relation tied (fun _ => False.elim) runs.enters
  obtain ⟨⟨v, last, ran⟩, each⟩ := refines steps.relation steps.tied (fun _ => False.elim)
    (related.transport steps.extension)
  obtain ⟨_, more, value⟩ := each v last ran
  obtain ⟨later, out, rest, changes⟩ := survives more.relation more.tied (fun _ => False.elim) runs.leaves
  have tail := more.extension.trans rest.extension
  have agrees : Names later.embedding.toBlock later := fun _ _ => rfl
  have earlier {w : BlockAllocation} (extension : w.Extends later) : Names later.embedding.toBlock w :=
    fun _ below => extension.toBlock_eq below
  refine ⟨v, out, start, later.embedding.toBlock, mid, last, fun a below => ?_, moves _ (earlier tail), ran,
    ⟨_, more.relation, more.tied, .cons value .nil, earlier rest.extension⟩, fun a above below valid => ?_,
    changes _ agrees⟩
  · have below := relation.sourceNext_eq ▸ below
    exact (earlier (steps.extension.trans tail) a below).trans (agree a below).symm
  · have fresh := more.extension.fresh (steps.relation.sourceNext_eq ▸ above) (more.relation.sourceNext_eq ▸ below)
    rw [← rest.extension.toBlock_eq (more.relation.sourceNext_eq ▸ below)] at fresh
    unfold Memory.State.validBlock at valid
    rw [steps.relation.targetNext_eq] at valid
    exact absurd valid (Nat.not_lt.mpr fresh)

/-! ## The contract beside other threads -/

/-- **The parts of a contract beside other threads**, one for each interleaving that `others` has. It has the calls
that follow the interleaving, for each way `good` to relate heaps and memories that survives the changes of other
threads, and at which each call in a part of `e` refines the step of the calling thread. -/
inductive BesideParts (e : Entry) (dropped : List Bool) (own : CallStep) (others : Interleaving → Prop) :
    Outcomes → Prop
  | run {p : Outcomes} (part : e.parts p) {x : Interleaving} (runs : x.Runs own) (allowed : others x)
      (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
      (ids : ProjectionHeaderClight.Identifiers) (names : SourceAddress → Block) :
      BesideParts e dropped own others fun ghost args m v out =>
        (Survives ghost good ∧
          EachRefines good ids (e.within p ghost) (presentBy dropped x.arguments) x.entered x.left x.result) ∧
          Follows x good ids names dropped (e.within p) ghost args m v out

/-- **The contract of a function beside other threads**: the calls that follow an interleaving of `others`. `own` has
the source steps of the function, and `dropped` marks the arguments that the C function does not have. Without an
interleaving in `others` the contract has no call and asks for none. -/
def Entry.beside (e : Entry) (dropped : List Bool) (own : CallStep) (others : Interleaving → Prop) : Entry :=
  { e with
    rule := fun ghost args m v out => ∃ part, BesideParts e dropped own others part ∧ part ghost args m v out
    parts := BesideParts e dropped own others }

variable {e : Entry} {p : Outcomes} {runtime alone : Runtime.Interface}

/-- Where the calling thread is alone, the calls are those of `e`. -/
theorem Entry.rule_of_beside (alone : ∀ x, others x → x.Alone) {v : Value} {out : Memory.State}
    (call : (e.beside dropped own others).rule ghost args m v out) : e.rule ghost args m v out := by
  obtain ⟨_, ⟨_, _, given, _, _, _⟩, -, -, _, _, _, -, enters, ran, -, -, leaves⟩ := call
  rw [(alone _ given).1] at enters
  rw [(alone _ given).2] at leaves
  rw [enters.eq_of_nil, ← leaves.eq_of_nil]
  exact ran.1

/-- **The changes that other threads can make around a call**: with the changes of `x` in front of a call of `alone` and
behind it, the whole is a call of the function `symbol` in `runtime`. The memory before it represents the first heap of
`x`, and the one after the call of `alone` the heap after its step, with the object of each address at the block that
`names` gives. It is a property of the calls of the two runtimes. -/
def Interleaves (alone runtime : Runtime.Interface) (ghost : MpzGhost) (symbol : String) (dropped : List Bool)
    (x : Interleaving) : Prop :=
  ∀ e : Entry, e.spec.name = symbol → ∀ ⦃ids names args m u v w out⦄,
    Represents (fun _ _ _ => True) ids names x.first (presentBy dropped x.arguments) m args →
      Change.Run (Moves ghost names) x.before m u → alone.externalCall e.external args u alone.emptyTrace v w →
        Represents (fun _ _ _ => True) ids names x.left [x.result] w [v] →
          Change.Run (Moves ghost names) x.after w out →
            runtime.externalCall e.external args m runtime.emptyTrace v out

/-- Every runtime has its own calls without a change. -/
theorem Interleaves.of_alone {symbol : String} (still : x.Alone) :
    Interleaves runtime runtime ghost symbol dropped x := by
  intro _ _ _ _ _ _ _ _ _ _ _ before call _ after
  rw [still.1] at before
  rw [still.2] at after
  rw [before.eq_of_nil, ← after.eq_of_nil]
  exact call

/-- What the premise asks for one part of a contract: wherever it has an outcome, the runtime has a call with an outcome
of it. -/
def Outcomes.Met (part : Outcomes) (runtime : Runtime.Interface) (ghost : MpzGhost)
    (external : Clight.ExternalFunction) : Prop :=
  ∀ ⦃args : List Value⦄ ⦃m : Memory.State⦄ ⦃v : Value⦄ ⦃out : Memory.State⦄, part ghost args m v out →
    ∃ v' out', part ghost args m v' out' ∧ runtime.externalCall external args m runtime.emptyTrace v' out'

/-- A runtime meets the contracts of a list when it meets each of them. -/
theorem includesOf_map_iff {ι : Type} {f : ι → Entry} {l : List ι} :
    ContractLayer.IncludesOf (l.map f) runtime ghost ↔ ∀ i ∈ l, ContractLayer.IncludesOf [f i] runtime ghost := by
  refine ⟨fun includes i inside => includes.mono fun _ found =>
    List.mem_singleton.mp found ▸ List.mem_map_of_mem inside, fun all => ⟨fun member _ is _ _ _ _ rule within => ?_⟩⟩
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp member
  exact (all i inside).call (.head _) is rule within

/-- A runtime meets a contract when it meets each part. -/
theorem includesOf_singleton_iff : ContractLayer.IncludesOf [e] runtime ghost ↔
    ∀ p, e.parts p → (e.within p).Met runtime ghost e.external := by
  refine ⟨fun includes p is _ _ _ _ found => ?_, fun all => ⟨fun member p is _ _ _ _ rule within => ?_⟩⟩
  · obtain ⟨v, out, rule, within, call⟩ := includes.call (.head _) is found.1 found.2
    exact ⟨v, out, ⟨rule, within⟩, call⟩
  · obtain rfl := List.mem_singleton.mp member
    obtain ⟨v, out, found, call⟩ := all p is ⟨rule, within⟩
    exact ⟨v, out, found.1, found.2, call⟩

/-- The same for a contract beside other threads, whose calls are those of its parts. -/
theorem includesOf_singleton_beside_iff : ContractLayer.IncludesOf [e.beside dropped own others] runtime ghost ↔
    ∀ p, BesideParts e dropped own others p → p.Met runtime ghost e.external := by
  refine includesOf_singleton_iff.trans (forall_congr' fun p => forall_congr' fun is =>
    ⟨fun all _ _ _ _ found => ?_, fun all _ _ _ _ found => ?_⟩)
  · obtain ⟨v, out, ran, call⟩ := all ⟨⟨p, is, found⟩, found⟩
    exact ⟨v, out, ran.2, call⟩
  · obtain ⟨v, out, ran, call⟩ := all found.2
    exact ⟨v, out, ⟨⟨p, is, ran⟩, ran⟩, call⟩

/-- When `alone` has a call for the step of the calling thread from each memory before it, and `runtime` allows the
changes of `x` around it, then `runtime` has a call that follows `x`. -/
private theorem exists_follows_call (runs : x.Runs own) (survives : Survives ghost good)
    (refines : EachRefines good ids (e.within p ghost) (presentBy dropped x.arguments) x.entered x.left x.result)
    (calls : ∀ {names args m}, Represents good ids names x.entered (presentBy dropped x.arguments) m args →
      ∃ v out, e.within p ghost args m v out ∧ alone.externalCall e.external args m alone.emptyTrace v out)
    (allowed : Interleaves alone runtime ghost e.spec.name dropped x)
    (start : Represents good ids names x.first (presentBy dropped x.arguments) m args) :
    ∃ v out, ((Survives ghost good ∧
        EachRefines good ids (e.within p ghost) (presentBy dropped x.arguments) x.entered x.left x.result) ∧
          Follows x good ids names dropped (e.within p) ghost args m v out) ∧
      runtime.externalCall e.external args m runtime.emptyTrace v out := by
  obtain ⟨v, out, -, blocks, mid, last, old, first, ⟨ran, call⟩, rest⟩ := exists_follows runs survives
    (calls := fun ghost' args m v out => e.within p ghost' args m v out ∧
      alone.externalCall e.external args m alone.emptyTrace v out)
    (fun _ _ _ _ relation tied live related =>
      have each := (refines relation tied live related).2
      have ⟨v, out, ran, call⟩ := calls (.of_relation relation tied related)
      ⟨⟨v, out, ran, call⟩, fun v out ran => each v out ran.1⟩) start
  obtain ⟨w, relation, _, related, agree⟩ := id start
  obtain ⟨later, relation', _, result, agree'⟩ := rest.1
  exact ⟨v, out, ⟨⟨survives, refines⟩, start, blocks, mid, last, old, first, ran, rest⟩, allowed _ rfl
    ⟨w, relation, trivial, related, fun a below => (old a (relation.sourceNext_eq.symm ▸ below)).trans (agree a below)⟩
    first call ⟨later, relation', trivial, result, agree'⟩ rest.2.2⟩

/-- **A runtime with the calls of `e` meets the contract where the calling thread is alone.** -/
theorem includesOf_beside_alone (includes : ContractLayer.IncludesOf [e] runtime ghost) :
    ContractLayer.IncludesOf [e.beside dropped own Interleaving.Alone] runtime ghost := by
  refine includesOf_singleton_beside_iff.mpr ?_
  rintro _ ⟨is, runs, still, good, ids, names⟩ args m _ _ ⟨⟨survives, refines⟩, start, -⟩
  refine exists_follows_call runs survives refines (alone := runtime) (fun ⟨_, relation, tied, related, _⟩ => ?_)
    (.of_alone still) start
  obtain ⟨⟨_, _, ran⟩, -⟩ := refines relation tied (fun _ => False.elim) related
  exact includesOf_singleton_iff.mp includes _ is ran

/-- **From the calling thread alone to all interleavings.** Let the runtime `alone` meet the contract where the calling
thread is alone, and let `runtime` allow the changes of `others` around these calls. Then `runtime` meets the contract
beside other threads. It can be the same runtime, or one that has no call without a change. -/
theorem includesOf_beside
    (includes : ContractLayer.IncludesOf [e.beside dropped own Interleaving.Alone] alone ghost)
    (allowed : ∀ x, others x → Interleaves alone runtime ghost e.spec.name dropped x) :
    ContractLayer.IncludesOf [e.beside dropped own others] runtime ghost := by
  refine includesOf_singleton_beside_iff.mpr ?_
  rintro _ ⟨is, runs, given, good, ids, names⟩ args m _ _ ⟨⟨survives, refines⟩, start, -⟩
  refine exists_follows_call runs survives refines (fun start => ?_) (allowed _ given) start
  -- The step of the calling thread is an interleaving without a change.
  have still : Interleaving.Runs ⟨_, [], [], _, _, _, _, _⟩ own := ⟨.nil, runs.step, .nil⟩
  obtain ⟨_, _, follows⟩ := exists_follows still survives refines start
  obtain ⟨v, out, ⟨-, -, _, _, _, -, first, ran, -, -, last⟩, call⟩ := includesOf_singleton_beside_iff.mp includes _
    (.run is still ⟨rfl, rfl⟩ good ids _) ⟨⟨survives, refines⟩, follows⟩
  obtain rfl := first.eq_of_nil
  obtain rfl := last.eq_of_nil
  exact ⟨v, _, ran, call⟩

/-- **With fewer interleavings the contract asks for less.** -/
theorem includesOf_beside_mono (includes : ContractLayer.IncludesOf [e.beside dropped own others] runtime ghost)
    (sub : ∀ x, fewer x → others x) : ContractLayer.IncludesOf [e.beside dropped own fewer] runtime ghost := by
  have all := includesOf_singleton_beside_iff.mp includes
  refine includesOf_singleton_beside_iff.mpr ?_
  rintro _ ⟨is, runs, given, good, ids, names⟩
  exact all _ (.run is runs (sub _ given) good ids names)

/-- **The contract beside other threads asks for each interleaving on its own.** -/
theorem includesOf_beside_iff : ContractLayer.IncludesOf [e.beside dropped own others] runtime ghost ↔
    ∀ x, others x → ContractLayer.IncludesOf [e.beside dropped own (· = x)] runtime ghost := by
  refine ⟨fun includes x given => includesOf_beside_mono includes fun _ same => same ▸ given, fun all =>
    includesOf_singleton_beside_iff.mpr ?_⟩
  rintro _ @⟨_, is, x, runs, given, good, ids, names⟩
  exact includesOf_singleton_beside_iff.mp (all x given) _ (.run (others := (· = x)) is runs rfl good ids names)

/-! ## A runtime with other threads -/

/-- **What other threads can do to the memory**: any number of changes, each at its own blocks. -/
inductive Moved (ghost : MpzGhost) : Memory.State → Memory.State → Prop
  | refl {m : Memory.State} : Moved ghost m m
  | step {names : SourceAddress → Block} {c : Change} {m u out : Memory.State} (first : Moves ghost names c m u)
      (rest : Moved ghost u out) : Moved ghost m out

theorem Moved.of_run {ghost : MpzGhost} {names : SourceAddress → Block} {changes : List Change}
    {m out : Memory.State} (run : Change.Run (Moves ghost names) changes m out) : Moved ghost m out := by
  induction run with
  | nil => exact .refl
  | cons first _ rest => exact .step first rest

/-- **The runtime `runtime` beside other threads**: its calls, each with any changes before and after it that keep the
rules of `Moves`. It is the runtime of a program in which any number of other threads work with shared objects. -/
def _root_.CertiLean.CompCert.V318.Concrete.Runtime.Interface.beside (runtime : Runtime.Interface)
    (ghost : MpzGhost) : Runtime.Interface :=
  { runtime with
    externalCall := fun external args m trace v out => ∃ u w, Moved ghost m u ∧
      runtime.externalCall external args u trace v w ∧ Moved ghost w out }

/-- A runtime beside other threads allows all changes around the calls of the calling thread. -/
theorem interleaves_beside (runtime : Runtime.Interface) (ghost : MpzGhost) (symbol : String) (dropped : List Bool)
    (x : Interleaving) : Interleaves runtime (runtime.beside ghost) ghost symbol dropped x :=
  fun _ _ _ _ _ _ _ _ _ _ _ first call _ last => ⟨_, _, .of_run first, call, .of_run last⟩

/-- A runtime beside other threads has the calls of the runtime alone. -/
theorem includesOf_interface_beside {entries : List Entry} {runtime : Runtime.Interface} {ghost : MpzGhost}
    (includes : ContractLayer.IncludesOf entries runtime ghost) :
    ContractLayer.IncludesOf entries (runtime.beside ghost) ghost :=
  ⟨fun member _ is _ _ _ _ rule within =>
    have ⟨v, out, rule, within, call⟩ := includes.call member is rule within
    ⟨v, out, rule, within, _, _, .refl, call, .refl⟩⟩

/-! ## The largest choice of answers for a runtime -/

/-- **The largest relation of answers at which a runtime meets the contracts of the foreign calls**: the answers that it
can give.

That no relation of answers is larger is `includesOf_foreign_iff`, at a ghost with the frame law. It is not the set
of the values that the functions return. A value that a function returns only from some memories with these inputs is
not in it. An answer for which the model has no call is in it, also one that the function never returns. That has no
effect on a claim: the contract has no call with such an answer, and no source run that a claim covers makes one.
`not_ownAnswers_iff` says which answers are left out. -/
def ownAnswers (runtime : Runtime.Interface) (ghost : MpzGhost) : ForeignAnswers :=
  { ForeignAnswers.none with has := CanGive runtime ghost }

/-- **The answers that `ownAnswers` leaves out** are those with a call of the model from which the function
returns no such answer. So a proof that an answer is left out needs both: a memory with this call, and a
property of the function. -/
theorem not_ownAnswers_iff {runtime : Runtime.Interface} {ghost : MpzGhost} {c : ForeignCall}
    {inputs : List Answer} {x : Answer} :
    ¬ (ownAnswers runtime ghost).has c inputs x ↔ ∃ args m w, Called ghost c inputs x args m w ∧
      ∀ v out, runsOf runtime c args m v out → ¬ Returned ghost args x w v out := by
  constructor
  · intro missing
    exact Classical.byContradiction fun all => missing fun args m w called =>
      Classical.byContradiction fun stuck =>
        all ⟨args, m, w, called, fun v out run returned => stuck ⟨v, out, run, returned⟩⟩
  · rintro ⟨args, m, w, called, never⟩ can
    obtain ⟨v, out, run, returned⟩ := can args m w called
    exact never v out run returned

/-- **Every runtime meets the contracts of the foreign calls at `ownAnswers`.** So a claim that holds for all
`gives` asks nothing of the runtime about these calls. -/
theorem includesOf_ownAnswers (runtime : Runtime.Interface) (ghost : MpzGhost) (cs : List ForeignCall) :
    ContractLayer.IncludesOf (cs.map (foreignEntry (ownAnswers runtime ghost))) runtime ghost :=
  includesOf_foreign fun _ _ _ _ => id

end CertiLean.CompCert.V318.Concrete.Runtime.Contract

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.TableHeap
public import CertiLean.Tactic.Certify.Calls.Wait
public import CertiLean.Tactic.Certify.Route.Others
public import CertiLean.Contract.Exact.Waits

/-!
# Waiting for a completed task rooted in persistent storage

The no-input writer is the result of lean_task_pure, marked persistent
before publication. No other task gains a completed result by registration.
-/

@[expose] public section

namespace CertiLean.Source.Model.FixedTask

open CertiLean.Runtime

/-- Registered tasks are identified by heap address, including the value
that is permanently rooted at that address. -/
abbrev Slots := Address → Option Value

/-- The value stored in a persistent task has no counted ownership. -/
inductive FixedValue (s : State) : Value → Prop
  | tagged (n : Nat) : FixedValue s (.tagged n)
  | heap {a : Address} {o : HeapObject} (found : s.heap a = some o)
      (permanent : o.header.references = .uncounted) : FixedValue s (.heap a)

/-- The two immutable objects after marking a finished task persistent
(object.cpp:600–608). Arbitrary pending tasks do not have this form. -/
structure At (s : State) (a : Address) (v : Value) : Prop where
  task : ∃ o, s.heap a = some o ∧ o.header.references = .uncounted ∧
    o.header.tag = SpecialTag.task.encode ∧ o.payload = .task (.finished v)
  value : FixedValue s v

/-- A fixed payload is always a Lean object word. -/
theorem FixedValue.object {s v} (fixed : FixedValue s v) : v.IsObject := by
  cases fixed <;> trivial

/-- The ordinary counted get and the read of an immutable result both
use the same calling convention. -/
def own (slots : Slots) : CallStep := fun vs s t v =>
  WaitOp.Step .get vs s t v ∨
    ∃ ty a, vs = [ty, .heap a] ∧ slots a = some v ∧ At s a v ∧ t = s

/-- Every scheduler admitted at the real symbol still acts on either side
of the get. A pending task can only use the ordinary case after completion. -/
def scheduled (slots : Slots) (gives : ForeignAnswers) : CallStep :=
  Beside (gives.others WaitOp.get.symbol) (own slots)

variable {slots : Slots} {gives : ForeignAnswers} {vs : List Value}
  {s t : State} {v : Value}

/-- The extra case preserves all calls already admitted by the runtime table. -/
theorem ordinary (step : CallFamily.Step gives (.fixed .waits) WaitOp.get vs s t v) :
    scheduled slots gives vs s t v := by
  obtain ⟨x, allowed, ⟨pre, run, post⟩, same⟩ := CallFamily.Step.of_concurrent
    (kind := .fixed .waits) (op := WaitOp.get) (gives := gives) rfl step
  exact ⟨x, allowed, ⟨pre, .inl run, post⟩, same⟩

/-- The caller's locals and the table frame survive both kinds of get,
including the changes of every other thread. -/
theorem frame (step : scheduled slots gives vs s t v) :
    v.IsObject ∧ (∀ f, t.read f = s.read f) ∧ s.TableStep t := by
  obtain ⟨_, _, ⟨pre, step, post⟩, rfl, rfl, rfl, rfl⟩ := step
  rcases step with step | ⟨_, _, _, _, held, same⟩
  · exact ⟨WaitOp.Step.isObject (op := .get) step,
      fun f => (post.frame.1 f).trans ((WaitOp.Step.reads (op := .get) step f).trans (pre.frame.1 f)),
      .trans pre.frame.2 (.trans (RuntimeTable.tableStep (kind := .waits) (op := WaitOp.get) step)
        post.frame.2)⟩
  · rw [same] at post
    exact ⟨held.value.object, fun f => (post.frame.1 f).trans (pre.frame.1 f),
      .trans pre.frame.2 post.frame.2⟩

end CertiLean.Source.Model.FixedTask

namespace CertiLean.CompCert.V318.Concrete.Runtime.FixedTask

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (WaitOp ForeignAnswers)
open CertiLean.Source.Model.FixedTask
open Contract.WaitCall

variable {slots : Slots} {initial w : BlockAllocation} {s t : CertiLean.Runtime.State}
  {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
  {snapshot m : Memory.State} {v : SourceValue} {word : Value} {a : SourceAddress}

/-- At registration the finished value must be present in the actual
task block and its manager word must already be cleared. -/
def Physical (slots : Slots) (w : BlockAllocation) (s : CertiLean.Runtime.State)
    (m : Memory.State) : Prop :=
  ∀ a v, slots a = some v →
    At s a v ∧ TaskBlock w (.task (.finished v)) m (w.embedding a)

/-- Zero counts read back a persistent source object. -/
theorem count {o : CertiLean.Runtime.HeapObject} (counts : CountsReady 0 w s m)
    (found : s.heap a = some o) (fixed : o.header.references = .uncounted) :
    DecRef.CountAt m (w.embedding a) Offset.zero 0 := by
  obtain ⟨⟨rc, read, encodes⟩, -⟩ := counts _ _ found
  rw [fixed] at encodes
  change rc = 0 at encodes
  rwa [encodes] at read

/-- The two reference operations in lean.h:1637–1641 both leave this memory
unchanged, for a tagged result as well as a persistent heap result. -/
theorem leaves (counts : CountsReady 0 w s m) (held : At s a v)
    (related : w.ValueRelation v word) :
    Leaves (w.embedding a) word m m := by
  obtain ⟨_, found, fixed, -⟩ := held.task
  refine ⟨m, ?_, .inl (.inr ⟨_, rfl, .persistent (count counts found fixed)⟩)⟩
  cases held.value with
  | tagged n =>
    obtain rfl := related.representation.eq_long_of_tagged
    exact .inl ⟨_, rfl, taggedWord_mod_two n, rfl⟩
  | heap found permanent =>
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    exact .inr ⟨_, rfl, 0, count counts found permanent, .inr ⟨CertiLean.Runtime.RcModel.incRefN_zero _, rfl⟩⟩

/-- A physical persistent task satisfies the existing Get rule at the
very word of its source value. -/
theorem read (counts : CountsReady 0 w s m) (held : At s a v)
    (block : TaskBlock w (.task (.finished v)) m (w.embedding a)) :
    ∃ word, w.ValueRelation v word ∧ Get [.pointer (w.embedding a) Offset.zero] m word m := by
  obtain ⟨header, ⟨word, related, load⟩, -⟩ := block
  exact ⟨word, related, _, rfl, ⟨header, load, related.representation.ne_null held.value.object⟩,
    leaves counts held related⟩

end CertiLean.CompCert.V318.Concrete.Runtime.FixedTask

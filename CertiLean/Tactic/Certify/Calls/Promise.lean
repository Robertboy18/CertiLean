/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.PromiseCall
public import CertiLean.Tactic.Certify.Calls.Ref
public import CertiLean.Tactic.Certify.Fresh.Foreign

/-!
# Resolving a promise, and its task, on the counted route

`refines`: the calls of `lean_io_promise_resolve` and `lean_io_promise_result_opt` refine their source steps at the
tie of a counted body, for every program, every value and every count of the promise and its task.

The first `resolve` has three parts: the allocation of `some v` (`ForeignCalls.returns`, at the answer
with this object), the loop that shares it (`RouteTie.sharesObjects`), and the two stores into the
task, which are one write in place (`StepsTo.replaceInPlace`). A later `resolve` allocates the object
and releases it (`RouteTie.releasesObjects`). The blocks of the promise and of the task are those that
`TasksHeld` describes, so both operations need the switch `tasks`.

`refines` is about the step of the calling thread alone. The changes of other threads before and after it are
added for all tables at once (`TableCallsRefineAt.beside`).
-/

@[expose] public section

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Answer PromiseOp)
open CertiLean.Source.Model.PromiseOp (someObject)

namespace CertiLean.Tactic.Certify.PromiseCall

open Contract.PromiseCall

def entries := PromiseOp.all.map entry

def callee (op : PromiseOp) : Clight.Fundef :=
  (entry op).fundef

def Externals (program : CheckedProgram) : Prop :=
  ∀ op : PromiseOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- Other threads act at both operations (`RouteNeeds.survives`). By themselves both read the block of the promise
(`tasks`), and `resolve` shares its value or releases it (`drops`). -/
def has (need : RouteConfig) (_ : PromiseOp) : Bool :=
  need.survives

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {need : RouteConfig}
  {code : Name → Value} {strings : Prop} {ghost : MpzGhost} {base w : BlockAllocation}
  {s : CertiLean.Runtime.State} {m : Memory.State}

/-- The word of an object is a pointer or an odd number. -/
theorem isWord {v : SourceValue} {word : Value} (object : v.IsObject)
    (related : w.ValueRelation v word) : Contract.IsWord word := by
  cases v with
  | tagged => exact .inl ⟨_, related.representation.eq_long_of_tagged⟩
  | heap => exact .inr ⟨_, _, (EmbeddedValueRelation.heap_iff.mp related).2⟩
  | scalar => exact object.elim

/-- **`mk_option_some` on the word of an object**: the next block holds `some v`. -/
private theorem allocateSome (framed : ghost.Framed) {v : SourceValue} {word : Value}
    (relation : AllocationStateRelation ids reserved w s m)
    (tied : WithCounts 0 (RouteTie need code strings ghost.headed base) w s m)
    (live : ∀ b, reserved b → m.validBlock b) (object : v.IsObject) (related : w.ValueRelation v word) :
    ∃ later, StepsTo (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids reserved w m later
        (s.allocate (someObject v)).1 (Contract.answerRecord 1 [word] [] m) ∧
      later.ValueRelation (.heap s.next) (.pointer m.nextBlock Offset.zero) :=
  ForeignCalls.returns (ForeignCalls.laws framed) (args := [v]) (words := [word])
    (x := .node 1 [.argument 0] []) relation tied live
    (fun i inside => by
      obtain rfl : i = 0 := by simpa [Answer.kept, Answer.allKept] using inside
      exact ⟨object, related⟩)
    ⟨by decide, by decide, by decide, rfl, trivial, trivial⟩
    (.nodeLast framed.headed [] (.refl m) ⟨[], .nil, .cons .argument .nil⟩ fun _ member =>
      List.mem_singleton.mp member ▸ isWord object related)

/-- The tie accepts a task with a value at its block, at every count. -/
theorem finished {object : CertiLean.Runtime.HeapObject} {v : SourceValue} {word : Value} {b : Block}
    (tag : object.header.tag = CertiLean.Runtime.SpecialTag.task.encode)
    (header : SpecialHeader .task m b) (related : w.ValueRelation v word)
    (value : m.load .int64 b 8 = some word) (cleared : m.load .int64 b 16 = some (.long 0)) :
    RouteTie.Fresh need code strings ghost w { object with payload := .task (.finished v) } m b true where
  released := fun _ =>
    ReleasedObjects.Fresh.withContainers (containers := false) (.of_children_eq_none rfl)
  others := fun _ _ valid => by
    change HeaderTagRelation m b object.header.tag
    rw [tag]
    exact ⟨valid, by decide, header.tagRead⟩
  tasks := fun _ _ => ⟨header, ⟨word, related, value⟩, cleared⟩

/-- The stores of `resolve_core` are a write into one block in place. -/
theorem write {t : Block} {v : Value} {out : Memory.State} (stores : Stores t v m out) :
    InPlaceWrite t m out := by
  have count := stores.load .int32 (offset := 0) (by decide)
  obtain ⟨_, first, second⟩ := stores
  exact ⟨(Memory.State.nextBlock_store second).trans (Memory.State.nextBlock_store first),
    fun _ other => (Memory.State.store_agreesAt_of_ne other first).trans
      (Memory.State.store_agreesAt_of_ne other second), count,
    (Memory.State.validAccess_store second _ _ _ _).trans
      (Memory.State.validAccess_store first _ _ _ _)⟩

/-- **The calls of both functions refine their source steps** at the tie of a counted body that has the switches of
the operation. -/
theorem refines (framed : ghost.Framed) {op : PromiseOp} (on : has need op = true)
    {arguments : List SourceValue} {t : CertiLean.Runtime.State} {r : SourceValue}
    (step : op.Step arguments s t r) :
    RuleRefines (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids
      ((entry op).rule ghost.headed) (presentBy op.dropped arguments) s t r := by
  intro reserved w m words relation tied live related
  obtain ⟨drops, tasks, -⟩ := RouteNeeds.survives_iff.mp on
  cases op with
  | result =>
    obtain ⟨_, p, task, rfl, rfl, ⟨o, n, found, counted, payload⟩, taken⟩ := step
    rcases related with _ | ⟨pointer, _ | _⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
    have block := (tied.2.tasks tasks).taskBlock found ⟨n, counted⟩
    rw [payload] at block
    obtain ⟨header, _, target, load⟩ := block
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp target
    obtain ⟨out, steps, raised⟩ := StepsTo.exists_increment (RouteTie.tableKeeps framed).increment
      relation tied target taken
    exact ⟨_, _, out, ⟨_, _, rfl, rfl, ⟨header, load⟩, raised.runs⟩, steps, target⟩
  | resolve =>
    obtain ⟨_, _, v, p, task, rfl, object, rfl, ⟨o, n, found, counted, payload⟩, step⟩ := step
    rcases related with _ | ⟨value, _ | ⟨pointer, _ | _⟩⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
    have block := (tied.2.tasks tasks).taskBlock found ⟨n, counted⟩
    rw [payload] at block
    obtain ⟨header, _, target, load⟩ := block
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp target
    obtain ⟨world, made, new⟩ := allocateSome framed relation tied live object value
    have unit {world : BlockAllocation} : world.ValueRelation (.tagged 0) (.long (taggedWord 0)) :=
      ⟨.tagged _ (by decide), trivial⟩
    cases step with
    | @first _ after shares held eq =>
      obtain ⟨was, before⟩ := held.before shares
      have waits := (tied.2.tasks tasks).taskBlock before.found before.counted
      rw [before.payload] at waits
      obtain ⟨headed, empty, data, -, -⟩ := waits
      obtain ⟨shared, marked, steps⟩ := RouteTie.sharesObjects framed drops tasks made.relation
        made.tied (.cons new .nil) shares
      have now := (steps.tied.2.tasks tasks).taskBlock held.found held.counted
      rw [held.payload] at now
      obtain ⟨headed', -, -, writable, writable'⟩ := now
      have place : world.embedding task = w.embedding task :=
        made.extension.toBlock_eq (relation.heapAddressBelow before.found)
      obtain ⟨out, stores⟩ := Stores.exists_of_writable (.pointer m.nextBlock Offset.zero) writable
        writable'
      have valid := steps.relation.sourceWellFormed.validObjects _ _ held.found
      simp only [CertiLean.Runtime.HeapObject.Valid, held.payload] at valid
      have last := StepsTo.replaceInPlace
        (RouteTie.keepsReplacement framed.headed true).keepsWrite steps.relation steps.tied held.found
        (replacement := { after with payload := .task (.finished (.heap s.next)) }) rfl
        (fun _ _ _ => nofun) ⟨valid.1, valid.2.1, valid.2.2.1, trivial⟩ (write stores)
        (finished valid.2.1 (stores.header headed') new (stores.value (.inr ⟨_, _, rfl⟩)) stores.cleared)
      subst eq
      rw [place] at stores
      exact ⟨_, world, out, ⟨_, _, _, rfl, rfl, ⟨header, load⟩, headed,
        .inl ⟨empty, data, shared, marked, stores⟩⟩, (made.trans steps).trans last, unit⟩
    | later held drop =>
      have full := (tied.2.tasks tasks).taskBlock held.found held.counted
      rw [held.payload] at full
      obtain ⟨headed, ⟨word, old, has⟩, -⟩ := full
      have valid := relation.sourceWellFormed.validObjects _ _ held.found
      simp only [CertiLean.Runtime.HeapObject.Valid, held.payload] at valid
      obtain ⟨out, released, steps⟩ := (RouteTie.releasesObjects framed drops).exists_decrementWord
        made.relation made.tied new trivial drop
      exact ⟨_, world, out, ⟨_, _, _, rfl, rfl, ⟨header, load⟩, headed,
        .inr ⟨⟨word, has, RefCall.ne_null valid.2.2.2 old⟩, released⟩⟩, made.trans steps, unit⟩

end CertiLean.Tactic.Certify.PromiseCall

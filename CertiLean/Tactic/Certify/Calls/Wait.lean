/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.WaitCall
public import CertiLean.Tactic.Certify.Calls.Promise

/-!
# The value of a task that the caller waits for, on the counted route

`refines`: the calls of `lean_task_get_own`, `lean_io_wait`, `lean_io_wait_any` and `lean_option_get_or_block` refine
their source steps at the tie of a counted body, for every program, every value and every count of the tasks.

The blocks of the tasks are those that `TasksHeld` describes. A list and an option are constructors, whose fields every
related memory has.

`refines` is about the step of the calling thread alone. The changes of other threads before and after it are
added for all tables at once (`TableCallsRefineAt.beside`). A call that waits has its value from one of them.
-/

@[expose] public section

open Lean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (WaitOp)

namespace CertiLean.Tactic.Certify.WaitCall

open Contract.WaitCall

def entries := WaitOp.all.map entry

def callee (op : WaitOp) : Clight.Fundef :=
  (entry op).fundef

def Externals (program : CheckedProgram) : Prop :=
  ∀ op : WaitOp,
    functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) = none ∨
      functionAt program.input.definitions (LP64ClightContext.sourceIdentifier op.symbol) =
        some (callee op)

/-- Other threads act at the calls that wait for a task, and these read the blocks of tasks. Each call but `IO.waitAny`
releases what it takes over. So the tie has the parts that survive other threads (`RouteNeeds.survives`). -/
def has (need : RouteConfig) (_ : WaitOp) : Bool :=
  need.survives

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {need : RouteConfig}
  {code : Name → Value} {strings : Prop} {ghost : MpzGhost} {base w : BlockAllocation}
  {s t : CertiLean.Runtime.State} {m : Memory.State}

/-- The block of a task with a value has the word of the value, and null for the data of the task manager. -/
private theorem finished (blocks : TasksHeld w s m) {a : SourceAddress} {b : Block}
    {o : CertiLean.Runtime.HeapObject} {r : SourceValue} (object : r.IsObject)
    (held : CertiLean.Source.Model.PromiseOp.TaskAt s a o (.finished r))
    (related : w.ValueRelation (.heap a) (.pointer b Offset.zero)) :
    ∃ word, w.ValueRelation r word ∧ Finished m b word ∧ m.load .int64 b 16 = some (.long 0) := by
  obtain ⟨-, same⟩ := EmbeddedValueRelation.heap_iff.mp related
  obtain ⟨rfl, -⟩ := Value.pointer.inj same
  have block := blocks.taskBlock held.found held.counted
  rw [held.payload] at block
  obtain ⟨header, ⟨word, value, load⟩, cleared⟩ := block
  exact ⟨word, value, ⟨header, load, RefCall.ne_null object value⟩, cleared⟩

/-- The value gets one more reference, and then the object that it leaves loses one. A task is freed with its last
reference. -/
private theorem leaves (framed : ghost.Framed) (on : need.survives = true) {a : SourceAddress} {b : Block}
    {r : SourceValue} {word : Value} (relation : AllocationStateRelation ids reserved w s m)
    (tied : WithCounts 0 (RouteTie need code strings ghost.headed base) w s m)
    (object : w.ValueRelation (.heap a) (.pointer b Offset.zero)) (value : w.ValueRelation r word)
    (step : WaitOp.Leaves a r s t) :
    ∃ out, Leaves b word m out ∧
      StepsTo (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids reserved w m w t out := by
  obtain ⟨drops, tasks, -⟩ := RouteNeeds.survives_iff.mp on
  have releases := RouteTie.releasesObjects (need := need) (code := code) (strings := strings) (entry := base)
    framed drops
  obtain ⟨isObject, _, inc, drop⟩ := step
  obtain ⟨_, taken, raised⟩ := StepsTo.exists_increment (RouteTie.tableKeeps framed).increment relation tied
    value inc
  rcases drop with drop | ⟨o, _, held, final, drop, found, rfl⟩
  · obtain ⟨out, released, steps⟩ := releases.exists_decrementWord taken.relation taken.tied object trivial
      drop
    exact ⟨out, ⟨_, raised.runs, .inl released⟩, taken.trans steps⟩
  · obtain ⟨_, value', full, cleared⟩ := finished (taken.tied.2.tasks tasks) isObject held object
    obtain rfl := value'.representation.target_unique value.representation
    obtain ⟨-, same⟩ := EmbeddedValueRelation.heap_iff.mp object
    obtain ⟨rfl, -⟩ := Value.pointer.inj same
    obtain ⟨⟨rc, count, encodes⟩, -⟩ := taken.tied.1 a o held.found
    have last : rc.toInt = 1 ∨ rc.toInt = -1 := by
      generalize o.header.references = references at final encodes
      cases final with
      | singleThreaded => exact .inl encodes.2
      | multiThreaded => exact .inr encodes.2.2
    obtain ⟨_, released, steps⟩ := releases.exists_decrementWord taken.relation taken.tied value isObject drop
    have there := (steps.tied.2.tasks tasks).taskBlock found held.counted
    rw [held.payload] at there
    obtain ⟨out, -, freed, -⟩ := there.1.mallocFree
    exact ⟨out, ⟨_, raised.runs, .inr ⟨rc, _, count, last, full, cleared, released, freed⟩⟩,
      (taken.trans steps).trans (StepsTo.of_erase (RouteTie.step (projectionIds := ids) framed.headed).release
        steps.relation steps.tied found freed).1⟩

/-- The field `index` of a constructor object has the word of its value. -/
private theorem field (relation : AllocationStateRelation ids reserved w s m) {a : SourceAddress} {b : Block}
    {o : CertiLean.Runtime.HeapObject} {fields : List SourceValue} {words : List UInt64} {bytes : List UInt8}
    (cell : s.heap a = some o) (payload : o.payload = .constructor fields words bytes) {index : Nat}
    {value : SourceValue} (at_ : fields[index]? = some value)
    (related : w.ValueRelation (.heap a) (.pointer b Offset.zero)) :
    ∃ word, w.ValueRelation value word ∧ m.load .int64 b (Int.ofNat (8 + 8 * index)) = some word := by
  obtain ⟨-, same⟩ := EmbeddedValueRelation.heap_iff.mp related
  obtain ⟨rfl, -⟩ := Value.pointer.inj same
  obtain ⟨word, one, load⟩ := relation.objectFieldLoad cell payload at_
  exact ⟨word, ⟨one, (relation.constructors _ _ _ _ _ cell payload).objectFieldsAllocated index value at_⟩, load⟩

/-- The walk through the list of the tasks. -/
private theorem first (relation : AllocationStateRelation ids reserved w s m) (blocks : TasksHeld w s m)
    {r l : SourceValue} (object : r.IsObject) (found : WaitOp.First s r l) :
    ∀ {list : Value}, w.ValueRelation l list → ∃ word, w.ValueRelation r word ∧ First m word list := by
  induction found with
  | here cell cons held =>
    intro _ related
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    obtain ⟨_, pointer, head⟩ := field relation cell cons (index := 0) rfl related
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
    obtain ⟨word, value, found, -⟩ := finished blocks object held pointer
    exact ⟨word, value, .here head found⟩
  | @later _ _ _ _ state _ cell cons held waits _ ih =>
    intro _ related
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
    obtain ⟨_, pointer, head⟩ := field relation cell cons (index := 0) rfl related
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
    obtain ⟨_, more, next⟩ := field relation cell cons (index := 1) rfl related
    obtain ⟨word, value, rest⟩ := ih more
    have block := blocks.taskBlock held.found held.counted
    rw [held.payload] at block
    cases state with
    | finished value => exact absurd rfl (waits value)
    | _ => exact ⟨word, value, .later head block.1 block.2.1 next rest⟩

/-- **The calls of the four functions refine their source steps** at the tie of a counted body that has the
switches of the operation. -/
theorem refines (framed : ghost.Framed) {op : WaitOp} (on : has need op = true)
    {arguments : List SourceValue} {r : SourceValue} (step : op.Step arguments s t r) :
    RuleRefines (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids
      ((entry op).rule ghost.headed) (presentBy op.dropped arguments) s t r := by
  intro reserved w m words relation tied live related
  replace on : need.survives = true := on
  obtain ⟨-, tasks, -⟩ := RouteNeeds.survives_iff.mp on
  have get {a : SourceAddress} {o : CertiLean.Runtime.HeapObject}
      (held : CertiLean.Source.Model.PromiseOp.TaskAt s a o (.finished r)) (step : WaitOp.Leaves a r s t)
      (related : w.ArgumentsRelation [.heap a] words) :
      ∃ word later out, Get words m word out ∧
        StepsTo (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids reserved w m later t out ∧
          later.ValueRelation r word := by
    rcases related with _ | ⟨pointer, _ | _⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
    obtain ⟨word, value, found, -⟩ := finished (tied.2.tasks tasks) step.1 held pointer
    obtain ⟨out, left, steps⟩ := leaves framed on relation tied pointer value step
    exact ⟨word, w, out, ⟨_, rfl, found, left⟩, steps, value⟩
  cases op with
  | get =>
    obtain ⟨_, _, _, rfl, held, step⟩ := step
    exact get held step related
  | wait =>
    obtain ⟨_, _, _, _, rfl, held, step⟩ := step
    exact get held step related
  | any =>
    obtain ⟨_, _, _, _, rfl, object, found, inc⟩ := step
    rcases related with _ | ⟨list, _ | _⟩
    obtain ⟨word, value, walk⟩ := first relation (tied.2.tasks tasks) object found list
    obtain ⟨out, steps, raised⟩ := StepsTo.exists_increment (RouteTie.tableKeeps framed).increment relation
      tied value inc
    exact ⟨word, w, out, ⟨_, rfl, walk, raised.runs⟩, steps, value⟩
  | option =>
    obtain ⟨_, _, _, _, rfl, found, payload, step⟩ := step
    rcases related with _ | ⟨pointer, _ | _⟩
    obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp pointer
    obtain ⟨word, value, load⟩ := field relation found payload (index := 0) rfl pointer
    obtain ⟨out, left, steps⟩ := leaves framed on relation tied pointer value step
    exact ⟨word, w, out, ⟨_, rfl, load, left⟩, steps, value⟩

end CertiLean.Tactic.Certify.WaitCall

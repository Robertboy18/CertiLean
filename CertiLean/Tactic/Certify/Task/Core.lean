/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Task.Priority
public import CertiLean.Tactic.Certify.Task.Tie
public import CertiLean.Tactic.Certify.Fresh.Foreign

/-!
# The scheduler calls inside the pure task wrappers

Lean 4.37.0 `lean.h` lines 1624–1634 call three external operations with
`keep_alive = false`. The scheduler takes over the objects, marks the
reachable counts for sharing and allocates one pending task. These are the
last two effects of `Contract.foreignEntry`. The wrapper has already consumed
the priority. The choice of a fresh block remains with the runtime.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.EmitC CertiLean.Runtime.Header.Inline

namespace Task.Start

open ScalarClight (uint32Type boolType)
open ObjectBody (object)
open CertiLean.Source.Model (Answer ForeignParam)

variable {k : Start} {w base : BlockAllocation} {m : Memory.State} {s : CertiLean.Runtime.State}
  {ghost book : MpzGhost} {codes : Lean.Name → Value}

/-- Each operation has exactly these switches in the source foreign table. -/
theorem registered_needs (k : Start) : ForeignCalls.needs k.op.1 = needs.toRouteNeeds := by
  rcases k with _ | (_ | _) <;> rfl

/-- Stack frames keep the representation of the caller and the reference counts. -/
theorem jumps (framed : book.Framed) : KeepsJumpUp (Held codes book base) :=
  KeepsJumpUp.and (KeepsJump.up (CountsReady.keepsJump 0)) (RouteTie.tableKeeps framed).jump

/-- The symbols of the external scheduler operations. -/
def coreName : Start → String
  | .spawn => "lean_task_spawn_core"
  | .link .bind => "lean_task_bind_core"
  | .link .map => "lean_task_map_core"

/-- The synchronization and keep-alive flags have C type `bool`. -/
def coreTypes : Start → List Clight.CType
  | .spawn => [object, uint32Type, boolType]
  | .link _ => [object, object, uint32Type, boolType, boolType]

namespace Work

/-- The C value of a flag, both as a byte and as a boolean. -/
def bit (sync : Bool) : Value := .int (if sync then 1 else 0)

/-- No pure task asks the task manager to keep it alive. -/
def coreArgs (priority : UInt32) : {k : Start} → Work Value k → List Value
  | _, .spawn c => [c, .int priority, bit false]
  | _, .link x y sync => [x, y, .int priority, bit sync, bit false]

/-- For synchronous continuations the predecessor must have no value yet.
The registry uses the input marker 1 for this observation. -/
def accepts (ghost : MpzGhost) (m : Memory.State) : {k : Start} → Work Value k → Prop
  | _, .spawn _ => True
  | .link kind, .link x y sync =>
    sync = false ∨ Contract.ReadsParam ghost m .given (previous kind x y) (.tagged 1)

/-- The transferred words are determined by the scheduler's arguments. -/
theorem objects_eq {left right : Work Value k} {p q : UInt32}
    (eq : left.coreArgs p = right.coreArgs q) : left.objects = right.objects := by
  cases left with
  | spawn => cases right; exact congrArg (List.take 1) eq
  | link => cases right; exact congrArg (List.take 2) eq

/-- The arguments on both sides have the same order and synchronization flag. -/
inductive Related (w : BlockAllocation) : {k : Start} → Work SourceValue k → Work Value k → Prop
  | spawn {c v} (closure : w.ValueRelation c v) : Related w (.spawn c) (.spawn v)
  | link {kind : Link} {x y a b sync} (first : w.ValueRelation x a) (second : w.ValueRelation y b) :
      Related w (.link (kind := kind) x y sync) (.link a b sync)

variable {work : Work SourceValue k} {target : Work Value k}

/-- The nested call that consumes the priority may extend the allocation. -/
theorem Related.transport {later : BlockAllocation} (ext : w.Extends later)
    (rel : Related w work target) : Related later work target := by
  cases rel with
  | spawn c => exact .spawn (.transport ext c)
  | link x y => exact .link (.transport ext x) (.transport ext y)

/-- The marking loop traverses just the related objects. -/
theorem Related.objects (rel : Related w work target) :
    w.ArgumentsRelation work.objects target.objects := by
  cases rel with
  | spawn c => exact .cons c .nil
  | link x y => exact .cons x (.cons y .nil)

/-- An unfinished counted task has a null result slot and live task data. -/
private theorem waiting {v : SourceValue} {x : Value} (held : TasksHeld w s m)
    (waits : ForeignParam.Waits s v) (related : w.ValueRelation v x) :
    Contract.ReadsParam ghost m .given x (.tagged 1) := by
  obtain ⟨_, _, state, rfl, found, counted, payload, pending⟩ := waits
  obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp related
  have block := held.taskBlock found counted
  rw [payload] at block
  cases state with
  | finished value => exact (pending value rfl).elim
  | _ =>
    obtain ⟨header, empty, ⟨data, load, there⟩, -⟩ := block
    exact .inr ⟨rfl, _, data, rfl, header, empty, load, there⟩

/-- The predecessor checked at the source is the one at the core interface. -/
theorem Related.accepts (rel : Related w work target) (held : TasksHeld w s m)
    (ready : work.ready s) : target.accepts ghost m := by
  cases rel with
  | spawn => trivial
  | @link kind _ _ _ _ _ x y =>
    cases kind with
    | bind => exact Or.imp_right (fun h => waiting held h x) ready
    | map => exact Or.imp_right (fun h => waiting held h y) ready

end Work

/-- The scheduler receives a priority below `UINT_MAX` in either branch. -/
theorem word_lt (n : Nat) : (Priority.word n).toNat < Priority.limit := by
  rw [Priority.word_value]
  exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)

/-- The pending-task case of the runtime contract, with no release of
the priority or execution of the submitted closure at the core call. -/
def core (k : Start) : Contract.Entry where
  spec := ⟨k.coreName, k.coreTypes, object⟩
  rule ghost args m v out := ∃ (work : Work Value k) (priority : UInt32),
    args = work.coreArgs priority ∧ priority.toNat < Priority.limit ∧
    work.accepts ghost m ∧ ∃ shared, Contract.MarkRun work.objects m shared ∧
      Contract.Returned ghost args (.task false) shared v out

/-- Making a task reads no MPZs, so the caller's representation of MPZs
and the ghost of the runtime contracts can be chosen independently. -/
private theorem returned {args : List Value} {v : Value} {out : Memory.State}
    (made : Contract.Returned ghost args (.task false) m v out) :
    Contract.Returned book args (.task false) m v out := by
  obtain ⟨preserved, _, fresh, built⟩ := made
  cases built with
  | task created => exact ⟨preserved, _, fresh, .task created⟩

/-- The core call transfers ownership and creates a fresh task. Every
allocation allowed by the contract extends the source-to-target relation. -/
theorem call {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {runtime : Runtime.Interface} {entries : List Contract.Entry} {n : Nat}
    {work : Work SourceValue k} {target : Work Value k}
    {shared t : CertiLean.Runtime.State} {r : SourceValue}
    [book.headed.Route base] (framed : book.Framed)
    (contracts : ContractLayer.IncludesOf entries runtime ghost) (member : k.core ∈ entries)
    (rel : AllocationStateRelation ids reserved w s m) (held : Held codes book base w s m)
    (valid : ∀ b, reserved b → m.validBlock b) (related : Work.Related w work target)
    (ready : work.ready s) (share : CertiLean.Runtime.ShareRun s work.objects shared)
    (eq : (Answer.task false).run [] shared = (t, r)) :
    ∃ b out later, StepsTo (Held codes book base) ids reserved w m later t out ∧
      later.ValueRelation r (.pointer b Offset.zero) ∧
      runtime.externalCall k.core.external (target.coreArgs (Priority.word n)) m
        runtime.emptyTrace (.pointer b Offset.zero) out := by
  obtain ⟨marked, mark, handed⟩ := RouteTie.sharesObjects (need := needs) framed rfl rfl
    rel held related.objects share
  let args := target.coreArgs (Priority.word n)
  obtain ⟨⟨v, out, built⟩, each⟩ := ForeignCalls.eachSteps (x := .task false)
    (args := []) (words := args) (ForeignCalls.laws framed) handed.relation handed.tied
    (fun b h => handed.frame.validBlock (valid b h)) rfl trivial
  have can : k.core.rule ghost args m v out :=
    ⟨target, Priority.word n, rfl, word_lt n, related.accepts (held.2.tasks rfl) ready,
      marked, mark, returned built⟩
  obtain ⟨word, final, rule, -, ran⟩ :=
    contracts.call (part := Contract.Outcomes.all) member rfl can trivial
  obtain ⟨work', priority, same, -, -, _, mark', made⟩ := rule
  rw [← Work.objects_eq (left := target) (p := Priority.word n) same] at mark'
  cases mark.functional mark'
  obtain ⟨later, steps, pointer⟩ := each word final (returned made)
  rw [eq] at steps pointer
  obtain ⟨-, _, -, built⟩ := made
  cases built
  exact ⟨_, final, later, handed.trans steps, pointer, ran⟩

end Task.Start
end CertiLean.Tactic.Header.Inline

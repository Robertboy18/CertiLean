/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ForeignOp
public import CertiLean.Simulation.Concrete.Data.ReleaseKnown
public import CertiLean.Contract.Rows.Inline.Claim

/-!
# The three operations that start a pure task

Use the actual foreign-call table of the source semantics. The body covers
the branch where the task manager takes the work. With `sync` set this
requires a predecessor that has no value yet. The source step describes the
calling thread and leaves the eventual execution of the closure open.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Task

open CertiLean.Source.Model (Answer ForeignAnswers ForeignCall ForeignOp ForeignParam foreignCalls)
open CertiLean.Runtime (State Value ShareRun SynchronousRelease)
open CertiLean.CompCert.V318.Concrete.Runtime (presentBy)

/-- The successor operations differ in the order of the task and function. -/
inductive Link where
  | bind
  | map

/-- The two signatures of the pure task constructors in `lean.h`. -/
inductive Start where
  | spawn
  | link (kind : Link)

namespace Start

/-- The complete family of wrappers. -/
def all : List Start := [.spawn, .link .bind, .link .map]

/-- The Lean declaration to look up in the registry. -/
def declaration : Start → Lean.Name
  | .spawn => ``_root_.Task.spawn
  | .link .bind => ``_root_.Task.bind
  | .link .map => ``_root_.Task.map

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesBEq

/-- The registered row, selected by declaration name. Membership is part of
the type, and the table has no duplicate names (`ForeignOp.row_eq`). -/
def op (k : Start) : ForeignOp :=
  let found := foreignCalls.find? (·.name == k.declaration)
  have ok : found.isSome := by rcases k with _ | (_ | _) <;> rfl
  ⟨found.get ok, List.mem_of_find?_eq_some (Option.some_get ok).symm⟩

/-- The name used by the row checker is read from the registered operation. -/
def source (k : Start) : Lean.Name := k.op.1.name

/-- The parameter containing the preceding task. -/
def previous {α : Type} (kind : Link) (x y : α) : α :=
  match kind with
  | .bind => x
  | .map => y

/-- A synchronous successor on a completed task executes the closure on
the calling thread. The pending-task operation excludes this case. -/
def syncAllowed : Start → List Value → State → Prop
  | .spawn, _, _ => True
  | .link kind, [_, _, x, y, _, sync], s =>
    sync = .scalar (.uint8 0) ∨ ForeignParam.Waits s (previous kind x y)
  | .link _, _, _ => False

/-- All calling-thread steps where the manager takes the work, over every
relation of foreign answers. The registered result shape forces the answer
to be a fresh pending task. Other threads may complete it before return. -/
def step (k : Start) : Step := fun args s t r =>
  k.syncAllowed args s ∧ ∃ gives : ForeignAnswers, k.op.1.Step gives args s t r

/-- A step at any choice of answers belongs to the claim whenever the
scheduler takes the work. -/
theorem of_registered {k : Start} {args : List Value} {s t : State} {r : Value}
    {gives : ForeignAnswers} (ready : k.syncAllowed args s) (taken : k.op.1.Step gives args s t r) :
    k.step args s t r :=
  ⟨ready, gives, taken⟩

/-- The two layouts of the arguments that are handed to the scheduler. -/
inductive Work (α : Type) : Start → Type where
  | spawn (c : α) : Work α .spawn
  | link {kind : Link} (x y : α) (sync : Bool) : Work α (.link kind)

namespace Work

variable {k : Start} {α : Type}

/-- The references that the scheduler takes from the caller. -/
def objects : {k : Start} → Work α k → List α
  | _, .spawn c => [c]
  | _, .link x y _ => [x, y]

/-- The arguments presented at the wrapper's C interface. -/
def arguments (flag : Bool → α) (p : α) : {k : Start} → Work α k → List α
  | _, .spawn c => [c, p]
  | _, .link x y sync => [x, y, p, flag sync]

/-- The active predecessor required by a synchronous successor. -/
def ready : {k : Start} → Work Value k → State → Prop
  | _, .spawn _, _ => True
  | .link kind, .link x y sync, s => sync = false ∨ ForeignParam.Waits s (previous kind x y)

/-- The compiler uses a byte for the synchronization flag. -/
def flag (sync : Bool) : Value := .scalar (.uint8 (if sync then 1 else 0))

end Work

/-- Once the flag has been decoded, the only check specific to the
synchronization branch is on the preceding task. -/
theorem syncAllowed_iff {kind : Link} {α β x y p : Value} {sync : Bool} {s : State} :
    (link kind).syncAllowed [α, β, x, y, p, Work.flag sync] s ↔
      (Work.link (kind := kind) x y sync).ready s := by
  cases sync
  · exact ⟨fun _ => .inl rfl, fun _ => .inl rfl⟩
  · exact ⟨fun h => .inr (Or.resolve_left h nofun), fun h => .inr (Or.resolve_left h nofun)⟩

/-- Both signatures return the task allocated by the runtime. -/
theorem result (k : Start) : k.op.1.result = .task false := by
  rcases k with _ | (_ | _) <;> rfl

/-- The two flags of the source step are exactly the two byte encodings. -/
private theorem flag_cases {v : Value} {x : Answer}
    (read : ForeignParam.Reads s (.scalar .uint8 2) v x) :
    ∃ sync, v = Work.flag sync := by
  obtain ⟨n, bound, rfl, -⟩ := read
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- The transfer described by a source step. Releasing the priority precedes
marking the transferred objects, including any references they share. -/
theorem effect {k : Start} {values : List Value} {s t : State} {r : Value}
    (taken : k.step values s t r) :
    ∃ (work : Work Value k), ∃ p n u shared,
      presentBy k.op.1.dropped values = work.arguments Work.flag p ∧
      work.ready s ∧ (Answer.natural n).At s p ∧
      SynchronousRelease [p] s [] u ∧ ShareRun u work.objects shared ∧
      (Answer.task false).run [] shared = (t, r) := by
  obtain ⟨ready, gives, args, inputs, x, a, b, shared, reads, typed, -, -, inc, drop, mark, eq⟩ := taken
  rw [result] at typed
  obtain rfl : x = .task false := typed
  cases inc
  cases k with
  | spawn =>
    change ForeignCall.Reads s [.erased, .given, .owned .natural] values args inputs at reads
    obtain ⟨α, _, rfl, c, _, rfl, _, _, _, rfl, rfl, _, p, _, rfl, _, _, _, rfl, rfl,
      ⟨⟨n, rfl⟩, nat⟩, rfl, rfl, rfl⟩ := reads
    change ForeignCall.Releases [p] s b at drop
    obtain ⟨u, release, rfl⟩ := drop
    exact ⟨.spawn c, p, n, _, shared, rfl, trivial, nat, release, mark, eq⟩
  | link kind =>
    have ps : (link kind).op.1.params =
        [.erased, .erased, .given, .given, .owned .natural, .scalar .uint8 2] := by
      cases kind <;> rfl
    rw [ps] at reads
    obtain ⟨α, _, rfl, β, _, rfl, a, _, rfl, _, _, _, rfl, rfl, _, b', _, rfl,
      _, _, _, rfl, rfl, _, p, _, rfl, _, _, _, rfl, rfl, ⟨⟨n, rfl⟩, nat⟩,
      flag, _, rfl, _, _, _, rfl, rfl, scalar, rfl, rfl, rfl⟩ := reads
    obtain ⟨sync, rfl⟩ := flag_cases scalar
    have valid : (Work.link (kind := kind) a b' sync).ready s := syncAllowed_iff.mp ready
    unfold ForeignCall.released ForeignCall.visible at drop
    unfold ForeignCall.given ForeignCall.visible at mark
    rw [ps] at drop mark
    change ForeignCall.Releases [p] s b at drop
    obtain ⟨u, release, rfl⟩ := drop
    refine ⟨.link a b' sync, p, n, _, shared, ?_, valid, nat, release, mark, eq⟩
    unfold ForeignCall.dropped
    rw [ps]
    rfl

/-- A tagged priority owns no heap cells. -/
theorem release_tagged {n : Nat} {s t : State} (run : SynchronousRelease [.tagged n] s [] t) :
    t = s := by
  cases run with
  | tail first rest => cases first; exact SynchronousRelease.eq_of_nil rest

/-- A heap priority is an MPZ with no children and cannot be the predecessor.
Releasing it leaves the task's status and count alone. -/
private theorem waits_release {s t : State} {n : Nat} {p v : Value}
    (nat : (Answer.natural n).At s p) (run : SynchronousRelease [p] s [] t)
    (waits : ForeignParam.Waits s v) : ForeignParam.Waits t v := by
  rw [Answer.At] at nat
  split at nat
  · subst p
    rwa [release_tagged run]
  obtain ⟨a, obj, rfl, found, mpz⟩ := nat
  obtain ⟨b, task, state, rfl, present, count, payload, pending⟩ := waits
  have different : b ≠ a := by
    rintro rfl
    obtain rfl := Option.some.inj (found.symm.trans present)
    rw [payload] at mpz
    cases mpz
  refine ⟨b, task, state, rfl, ?_, count, payload, pending⟩
  cases run with
  | tail first rest =>
    cases first with
    | uncounted =>
      rwa [SynchronousRelease.eq_of_nil rest]
    | nonfinal =>
      rw [SynchronousRelease.eq_of_nil rest]
      exact (CertiLean.Runtime.Heap.insert_other _ _ _ _ different).trans present
    | final atA _ children =>
      obtain rfl := Option.some.inj (found.symm.trans atA)
      rw [mpz] at children
      cases children
      rw [SynchronousRelease.eq_of_nil rest]
      exact (CertiLean.Runtime.Heap.erase_other _ _ _ different).trans present

/-- The predecessor is still waiting at the point of the core call if the
synchronization flag required it. -/
theorem Work.ready_release {k : Start} {work : Work Value k} {s t : State} {n : Nat} {p : Value}
    (ready : work.ready s) (nat : (Answer.natural n).At s p) (run : SynchronousRelease [p] s [] t) :
    work.ready t := by
  cases work with
  | spawn => trivial
  | link => exact Or.imp_right (waits_release nat run) ready

end Start
end CertiLean.Tactic.Header.Inline.Task

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Exact.Others
public import CertiLean.Tactic.Certify.Calls.Promise

/-!
# The tie of a counted body beside other threads

A claim of a counted body relates the heap of the source and the memory of C by a tie. Other threads
change both. Two properties of a tie `good` are needed:

* `Contract.Survives good`: for every list of changes that other threads can make on the heap (`Change.Run Change.Step`)
  there is the same list of changes on the memory (`Moves`), and `good` holds after them. So the contract of a call
  beside other threads has a call for each interleaving (`Contract.exists_follows`).
* `Tracks good`: every outcome of these changes on the memory, at the blocks of the objects, represents the heap after
  them. So the runtime can choose where new objects lie.

The results:

* `RouteTie.mallocFree_isSome`: `free` takes the block of every object that is not persistent, when the tie has the
  parts `drops` and `tasks`.
* `RouteTie.survives`: the tie of a counted body has both properties, when it has the parts `drops`, `tasks` and `cells`
  (`RouteNeeds.survives`). The proof is one case for each kind of change. It is about every
  program, every ghost of the route, and every number of threads and changes.
* `EntryRefines.beside`: at such a tie a contract that refines the step of the calling thread refines the same step
  beside other threads, for every call that the runtime chooses. So a proof about one thread gives the call for every
  interleaving.
* `TableCallsRefineAt.beside`: the same for the calls of a table in a program.
-/

@[expose] public section

open Lean
open Lean.Compiler.LCNF (Decl)
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (Beside CallFamily CallStep CellKind Change Common ForeignAnswers Interleaving RefOp)
open CertiLean.Tactic.Certify (RefCall.WordOf RefCall.supports RefCall.present RefCall.refines
  RefCall.exists_write RefCall.writable PromiseCall.isWord PromiseCall.finished PromiseCall.write)

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Contract

variable {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop} {w : BlockAllocation}
  {s t : CertiLean.Runtime.State} {m : Memory.State} {names : SourceAddress → Block}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {ghost : MpzGhost}

/-! ## The blocks of a world -/

/-- The blocks of a world are those of an earlier one, at the addresses that this has. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.Contract.Names.earlier {later : BlockAllocation}
    (agree : Names names later) (extension : w.Extends later) : Names names w :=
  fun a below => (agree a (Nat.lt_of_lt_of_le below extension.sourceBound)).trans
    (extension.toBlock_eq below)

/-- The word of an allocated value at a world is its word at the blocks of the world. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.Contract.Names.value_iff (agree : Names names w)
    {v : SourceValue} {word : Value} :
    w.ValueRelation v word ↔ Runtime.ValueRelation names v word ∧ ValueAllocatedBelow w.sourceNext v := by
  have move {f g : SourceAddress → Block} (same : ∀ a, v = .heap a → f a = g a)
      (related : Runtime.ValueRelation f v word) : Runtime.ValueRelation g v word := by
    cases related with
    | heap a => rw [same a rfl]; exact .heap a
    | tagged n fits => exact .tagged n fits
    | _ => constructor
  exact ⟨fun ⟨related, below⟩ => ⟨move (fun a eq => by subst eq; exact (agree a below).symm) related, below⟩,
    fun ⟨related, below⟩ => ⟨move (fun a eq => by subst eq; exact agree a below) related, below⟩⟩

theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.Contract.Names.value (agree : Names names w) {v : SourceValue}
    {word : Value} (related : w.ValueRelation v word) : Runtime.ValueRelation names v word :=
  (agree.value_iff.mp related).1

theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.Contract.Names.values (agree : Names names w)
    {vs : List SourceValue} {words : List Value} (related : w.ArgumentsRelation vs words) :
    List.Forall₂ (Runtime.ValueRelation names) vs words := by
  induction related with
  | nil => exact .nil
  | cons head _ rest => exact .cons (agree.value head) rest

theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.Contract.Names.arguments (agree : Names names w)
    {vs : List SourceValue} {words : List Value} (related : List.Forall₂ (Runtime.ValueRelation names) vs words)
    (allocated : ∀ v ∈ vs, ValueAllocatedBelow w.sourceNext v) : w.ArgumentsRelation vs words := by
  induction related with
  | nil => exact .nil
  | cons head _ rest =>
    exact .cons (agree.value_iff.mpr ⟨head, allocated _ (.head _)⟩) (rest fun v inside => allocated v (.tail _ inside))

/-- A value that another thread can have has a word at every related world. -/
theorem AllocationStateRelation.common (relation : AllocationStateRelation ids reserved w s m)
    {v : SourceValue} (common : Common s v) : ∃ word, w.ValueRelation v word := by
  cases v with
  | tagged n => exact ⟨_, .tagged n common, trivial⟩
  | heap a =>
    obtain ⟨_, found, -⟩ := common
    exact ⟨_, EmbeddedValueRelation.heap_iff.mpr ⟨relation.heapAddressBelow found, rfl⟩⟩
  | scalar => exact common.elim

/-! ## A tie and the changes of other threads -/

/-- A tie that survives each single change survives all lists of changes. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.Contract.Survives.of_step
    (one : ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄ ⦃w : BlockAllocation⦄
      ⦃s t : CertiLean.Runtime.State⦄ ⦃m : Memory.State⦄ ⦃c : Change⦄,
      AllocationStateRelation ids reserved w s m → good w s m →
      (∀ b, reserved b → m.validBlock b) → c.Step s t →
      ∃ later out, StepsTo good ids reserved w m later t out ∧
        ∀ names, Names names later → Moves ghost names c m out) : Survives ghost good := by
  intro ids reserved w s t m cs relation tied live run
  induction run generalizing w m with
  | nil => exact ⟨w, m, .refl relation tied, fun _ _ => .nil⟩
  | cons first _ rest =>
    obtain ⟨_, _, steps, moves⟩ := one relation tied live first
    obtain ⟨later, out, more, others⟩ := rest steps.relation steps.tied
      fun b h => steps.frame.validBlock (live b h)
    exact ⟨later, out, steps.trans more, fun names agree =>
      .cons (moves names (agree.earlier more.extension)) (others names agree)⟩

/-- **The tie `good` tracks the changes of other threads.** At every related world, heap and memory with the tie, every
outcome of a list of changes on the memory, at the blocks `names` of the objects, represents the heap after the
changes, and the tie holds after it. -/
def Tracks (ghost : MpzGhost)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄ ⦃w : BlockAllocation⦄
    ⦃s t : CertiLean.Runtime.State⦄ ⦃m out : Memory.State⦄ ⦃cs : List Change⦄ ⦃names : SourceAddress → Block⦄,
    AllocationStateRelation ids reserved w s m → good w s m →
    (∀ b, reserved b → m.validBlock b) → Change.Run Change.Step cs s t → Names names w →
    Change.Run (Moves ghost names) cs m out →
    ∃ later, StepsTo good ids reserved w m later t out ∧ Names names later

/-- A tie that tracks each single change tracks all lists of changes. -/
theorem Tracks.of_step
    (one : ∀ ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄ ⦃w : BlockAllocation⦄
      ⦃s t : CertiLean.Runtime.State⦄ ⦃m out : Memory.State⦄ ⦃c : Change⦄ ⦃names : SourceAddress → Block⦄,
      AllocationStateRelation ids reserved w s m → good w s m →
      (∀ b, reserved b → m.validBlock b) → c.Step s t → Names names w → Moves ghost names c m out →
      ∃ later, StepsTo good ids reserved w m later t out ∧ Names names later) : Tracks ghost good := by
  intro ids reserved w s t m out cs names relation tied live run agree moves
  induction run generalizing w m with
  | nil => cases moves; exact ⟨w, .refl relation tied, agree⟩
  | cons first _ rest =>
    cases moves with
    | cons move moves =>
      obtain ⟨_, steps, agree⟩ := one relation tied live first agree move
      obtain ⟨later, more, agree⟩ := rest steps.relation steps.tied (fun b h => steps.frame.validBlock (live b h))
        agree moves
      exact ⟨later, steps.trans more, agree⟩

/-- **Every call that follows an interleaving represents its last heap** (`Contract.Follows`), from the world of the
memory before the call on, at a tie that tracks the changes of other threads. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.Contract.Follows.steps {own : CallStep} {x : Interleaving}
    {dropped : List Bool} (runs : x.Runs own) (tracks : Tracks ghost good) {calls : Outcomes}
    (refines : EachRefines good ids (calls ghost) (presentBy dropped x.arguments) x.entered x.left x.result)
    {words : List Value} {v : Value} {out : Memory.State}
    (relation : AllocationStateRelation ids reserved w x.first m) (tied : good w x.first m)
    (live : ∀ b, reserved b → m.validBlock b) (related : w.ArgumentsRelation (presentBy dropped x.arguments) words)
    (follows : Follows x good ids w.embedding.toBlock dropped calls ghost words m v out) :
    ∃ later, StepsTo good ids reserved w m later x.last out ∧ later.ValueRelation x.result v := by
  obtain ⟨-, blocks, mid, last, old, moved, ran, ⟨w', relation', tied', value', agree'⟩, fresh, changed⟩ := follows
  have agree : Names blocks w := fun a below => old a (relation.sourceNext_eq.symm ▸ below)
  obtain ⟨w₁, steps, agree₁⟩ := tracks relation tied live runs.enters agree moved
  have live₁ {b : Block} (h : reserved b) := steps.frame.validBlock (live b h)
  obtain ⟨w₂, more, -⟩ := (refines steps.relation steps.tied (fun _ => live₁) (related.transport steps.extension)).2
    _ _ ran
  have next : w'.sourceNext = w₂.sourceNext := relation'.sourceNext_eq.symm.trans more.relation.sourceNext_eq
  have target : w'.targetNext = w₂.targetNext := relation'.targetNext_eq.symm.trans more.relation.targetNext_eq
  have bound : w₁.sourceNext ≤ w'.sourceNext := next ▸ more.extension.sourceBound
  have new {a : SourceAddress} (above : w₁.sourceNext ≤ a) (below : a < w'.sourceNext) :
      ¬ mid.validBlock (w'.embedding a) :=
    agree' a below ▸ fresh a (steps.relation.sourceNext_eq ▸ above) (relation'.sourceNext_eq ▸ below)
  -- The world of the memory after the own call extends the one before it.
  have extension : w₁.Extends w' := {
    sourceBound := bound
    targetBound := target ▸ more.extension.targetBound
    toBlock_eq := fun below => (agree' _ (Nat.lt_of_lt_of_le below bound)).symm.trans (agree₁ _ below)
    fresh := fun above below => by
      have new := new above below
      unfold Memory.State.validBlock at new
      rw [steps.relation.targetNext_eq] at new
      exact Nat.le_of_not_lt new }
  have avoids : w'.embedding.Avoids reserved := fun a below taken => by
    by_cases early : a < w₁.sourceNext
    · exact steps.relation.avoidsReserved a early (extension.toBlock_eq early ▸ taken)
    · exact new (Nat.le_of_not_lt early) below (live₁ taken)
  have call : StepsTo good ids reserved w₁ mid w' x.left last := ⟨extension, more.frame, ⟨relation'.sourceNext_eq,
    relation'.targetNext_eq, relation'.sourceWellFormed, avoids, relation'.constructors⟩, tied'⟩
  obtain ⟨w₃, rest, -⟩ := tracks call.relation call.tied (fun _ h => more.frame.validBlock (live₁ h)) runs.leaves
    agree' changed
  cases value' with
  | cons value _ => exact ⟨w₃, (steps.trans call).trans rest, value.transport rest.extension⟩

/-! ## From one thread to all interleavings -/

/-- **From one thread to all interleavings.** At a tie that survives and tracks the changes of other threads, a contract
that refines each step of the calling thread refines the call beside other threads, in each interleaving of `others`
and for every call that the runtime chooses. -/
theorem EntryRefines.beside {e : Entry} {dropped : List Bool} {own : CallStep} {others : Interleaving → Prop}
    {arguments : List SourceValue} {r : SourceValue} (survives : Survives ghost good) (tracks : Tracks ghost good)
    (refines : ∀ {u v}, own arguments u v r →
      ∃ part, e.parts part ∧ EachRefines good ids (e.within part ghost) (presentBy dropped arguments) u v r)
    (step : Beside others own arguments s t r) :
    EntryRefines good ids (e.beside dropped own others) ghost (presentBy dropped arguments) s t r := by
  obtain ⟨x, given, runs, rfl, rfl, rfl, rfl⟩ := step
  intro reserved w m words relation tied live related
  obtain ⟨part, is, all⟩ := refines runs.step
  obtain ⟨v, out, follows⟩ := exists_follows runs survives all (.of_relation relation tied related)
  have is := BesideParts.run (dropped := dropped) is runs given good ids w.embedding.toBlock
  exact ⟨_, is, ⟨v, out, ⟨_, is, ⟨survives, all⟩, follows⟩, ⟨survives, all⟩, follows⟩, fun v out ran =>
    ran.2.2.steps runs tracks all relation tied live related⟩

/-- **The contract of an operation beside the other threads of `gives`**, where `entry` has the contracts for the
calling thread alone. It has the form of the source step (`CallFamily.Step`): where no other thread acts it is the
contract of `entry`. -/
def _root_.CertiLean.Source.Model.CallFamily.besideEntry (kind : CallFamily) (gives : ForeignAnswers)
    (entry : kind.Op → Entry) (op : kind.Op) : Entry :=
  match kind.concurrent op with
  | true => (entry op).beside (kind.dropped op) (kind.OwnStep gives op) (gives.others (kind.symbol op))
  | false => entry op

section Operations

variable {kind : CallFamily} {gives : ForeignAnswers} {entry : kind.Op → Entry} {op : kind.Op}

theorem _root_.CertiLean.Source.Model.CallFamily.besideEntry_of_concurrent (acts : kind.concurrent op = true) :
    kind.besideEntry gives entry op =
      (entry op).beside (kind.dropped op) (kind.OwnStep gives op) (gives.others (kind.symbol op)) := by
  rw [CallFamily.besideEntry, acts]

theorem _root_.CertiLean.Source.Model.CallFamily.besideEntry_of_own (alone : kind.concurrent op = false) :
    kind.besideEntry gives entry op = entry op := by
  rw [CallFamily.besideEntry, alone]

/-- The C function of an operation does not depend on the other threads. -/
theorem _root_.CertiLean.Source.Model.CallFamily.besideEntry_external :
    (kind.besideEntry gives entry op).external = (entry op).external := by
  unfold CallFamily.besideEntry
  split <;> rfl

/-- Where the calling thread is alone, each call of an operation is one of `entry`. -/
theorem _root_.CertiLean.Source.Model.CallFamily.rule_of_besideEntry
    (alone : ∀ x, gives.others (kind.symbol op) x → x.Alone) {args : List Value} {v : Value} {out : Memory.State}
    (call : (kind.besideEntry gives entry op).rule ghost args m v out) : (entry op).rule ghost args m v out := by
  unfold CallFamily.besideEntry at call
  split at call
  · exact Entry.rule_of_beside alone call
  · exact call

end Operations

/-- **The calls of a table refine beside other threads**, when each step of the calling thread alone refines
(`own`), and the tie survives and tracks the changes of other threads where these act (`survives`). The contracts are
those of `entry` in the interleavings `gives.others`, and the source steps are the same interleavings. -/
theorem TableCallsRefineAt.beside {kind : CallFamily} {gives : ForeignAnswers} (entry : kind.Op → Entry)
    (reads : ∀ {op vs u v r}, kind.OwnStep gives op vs u v r → ∀ x, v.read x = u.read x)
    {program : CheckedProgram} {runtime : Runtime.Interface} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (defines : ∀ (op : kind.Op) (identifier : Clight.Ident) (fundef : Clight.Fundef),
      LP64ClightContext.context.identifier (kind.symbol op) = some identifier →
        (identifier, .function fundef) ∈ definitions → fundef = (entry op).fundef)
    (available : ContractLayer.IncludesOf (kind.all.map (kind.besideEntry gives entry)) runtime ghost)
    (own : ∀ (op : kind.Op) (identifier : Clight.Ident) (fundef : Clight.Fundef),
      LP64ClightContext.context.identifier (kind.symbol op) = some identifier →
        (identifier, .function fundef) ∈ definitions → ∀ {vs u v r}, kind.OwnStep gives op vs u v r →
          ∃ part, (entry op).parts part ∧
            EachRefines good ids ((entry op).within part ghost) (presentBy (kind.dropped op) vs) u v r)
    (survives : ∀ (op : kind.Op) (identifier : Clight.Ident) (fundef : Clight.Fundef),
      LP64ClightContext.context.identifier (kind.symbol op) = some identifier →
        (identifier, .function fundef) ∈ definitions → kind.concurrent op = true →
          Survives ghost good ∧ Tracks ghost good)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable (kind.table gives)).call Source.Model.enter Source.Model.leave name
          arguments state finalState result) :
    TableCallsRefineAt (kind.table gives) good program runtime ids P primitives directContext caller R
      (definitions := definitions) := by
  refine TableCallsRefineAt.of_runs (q := primitives) (fun op => (entry op).fundef)
    (fun op => (entry op).spec.arguments) (fun _ => ⟨_, _, rfl⟩)
    (fun _ _ _ _ _ step => CallFamily.frame reads step) (fun _ _ _ _ _ => id) defines closed ?_
  intro op identifier fundef symbol member _ vs s t r step typed
  have included := List.mem_map_of_mem (f := kind.besideEntry gives entry) (kind.mem_all op)
  cases acts : kind.concurrent op with
  | false =>
    rw [CallFamily.besideEntry_of_own acts] at included
    obtain ⟨_, is, all⟩ := own op identifier fundef symbol member (CallFamily.Step.own acts step)
    exact ((EntryRefines.of_part is all).externalCallRunAt available included typed).fundefCallRunAt _ _
  | true =>
    rw [CallFamily.besideEntry_of_concurrent acts] at included
    obtain ⟨survives, tracks⟩ := survives op identifier fundef symbol member acts
    have call : EntryRefines good ids _ ghost (presentBy (kind.dropped op) vs) s t r :=
      .beside survives tracks (own op identifier fundef symbol member) (CallFamily.Step.of_concurrent acts step)
    exact (call.externalCallRunAt available included typed).fundefCallRunAt _ _

namespace RouteTie

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {base : BlockAllocation}

/-- The word of a value that may be missing, with the facts that a store of it needs. -/
private theorem optionalWord (relation : AllocationStateRelation ids reserved w s m)
    {v : Option SourceValue} (common : ∀ x, v = some x → Common s x) :
    ∃ word, RefCall.WordOf w v word ∧ IsWord word := by
  cases v with
  | none => exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩
  | some x =>
    obtain ⟨word, related⟩ := relation.common (common x rfl)
    exact ⟨word, related, PromiseCall.isWord (common x rfl).isObject related⟩

private theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.Contract.Names.optional (agree : Names names w)
    {v : Option SourceValue} {word : Value} (related : RefCall.WordOf w v word) :
    WordOf names v word := by
  cases v with
  | none => exact related
  | some => exact agree.value related

/-- **`free` takes the block of every object that is not persistent**, when the tie has the parts of the releases and of
the tasks: `malloc` gave the block, whatever the kind and the count of the object are. -/
theorem mallocFree_isSome (drops : need.drops = true) (tasks : need.tasks = true)
    (relation : AllocationStateRelation ids reserved w s m) (tied : RouteTie need code strings ghost.headed base w s m)
    {a : SourceAddress} {o : CertiLean.Runtime.HeapObject} (found : s.heap a = some o)
    (counted : o.header.references ≠ .uncounted) : (m.mallocFree (w.embedding a)).isSome = true := by
  have below := relation.heapAddressBelow found
  have block := tied.tasks tasks a o found counted
  have scalar {kind : CertiLean.Runtime.SpecialTag} (selected : o.payload.ScalarOf kind) :=
    mallocFree_isSome_iff.mpr
      (tied.scalarHeaders drops a o kind found selected (fun _ => counted) below).sizeWord
  have valid := (relation.sourceWellFormed.validObjects a o found).2
  cases payload : o.payload with
  | constructor =>
    exact (relation.constructors a o _ _ _ found payload).headerRead.storage.mallocFree_isSome counted
  | closure =>
    exact (tied.closureHeap (by simp [drops]) a o _ _ _ found payload).storage.mallocFree_isSome counted
  | string => exact scalar (.inl ⟨rfl, _, _, _, _, payload⟩)
  | scalarArray => exact scalar (.inr (.inl ⟨rfl, _, _, _, _, payload⟩))
  | mpz => exact mallocFree_isSome_iff.mpr (tied.mpzHeaders a o _ found payload below).sizeWord
  | task state =>
    rw [payload] at block
    cases state <;> exact mallocFree_isSome_iff.mpr block.1.sizeWord
  | promise => rw [payload] at block; exact mallocFree_isSome_iff.mpr block.1.sizeWord
  | thunk => rw [payload] at block; exact block.2.2
  | array | ref | external => rw [payload] at block; exact block
  | structArray | reserved => rw [payload] at valid; exact valid.elim

/-- A count of several threads is negative and not frozen. -/
private theorem sharedCount {o : CertiLean.Runtime.HeapObject} {n : Nat} {rc : Int32}
    (shared : o.header.references = .multiThreaded n) (encodes : o.header.references.Encodes rc) :
    rc.toInt < 0 ∧ CertiLean.Runtime.RcModel.isDropStopped rc = false := by
  rw [shared] at encodes
  have := encodes.1
  have := encodes.2.1
  have := encodes.2.2
  refine ⟨by omega, Bool.eq_false_iff.mpr fun stopped => ?_⟩
  have := (CertiLean.Runtime.RcModel.isDropStopped_iff rc).mp stopped
  omega

/-- The block of an object that threads share has a shared count. -/
private theorem sharedAt (counts : CountsReady 0 w s m) {a : SourceAddress} {o : CertiLean.Runtime.HeapObject} {n : Nat}
    (found : s.heap a = some o) (shared : o.header.references = .multiThreaded n) : SharedAt m (w.embedding a) :=
  have ⟨⟨rc, read, encodes⟩, _, _⟩ := counts a o found
  ⟨rc, read, sharedCount shared encodes⟩

/-- The word of a value that another thread can have is a common word. -/
private theorem commonWord (counts : CountsReady 0 w s m)
    (frees : ∀ a o, s.heap a = some o → o.header.references ≠ .uncounted →
      (m.mallocFree (w.embedding a)).isSome = true)
    {v : SourceValue} {word : Value} (common : Common s v) (related : w.ValueRelation v word) :
    CommonWord m word := by
  obtain ⟨representation, -⟩ := related
  cases representation with
  | tagged n => exact .inl ⟨n, rfl⟩
  | heap a =>
    obtain ⟨o, found, apart⟩ := common
    obtain ⟨⟨rc, read, encodes⟩, -, -⟩ := counts a o found
    refine .inr ⟨_, rc, rfl, read, ?_⟩
    cases same : o.header.references with
    | uncounted => rw [same] at encodes; cases encodes; exact .inl rfl
    | singleThreaded k => exact absurd same (apart k)
    | multiThreaded =>
      exact .inr ⟨(sharedCount same encodes).1, frees a o found (by rw [same]; exact nofun)⟩
    | stuck =>
      rw [same] at encodes
      have := (CertiLean.Runtime.RcModel.isDropStopped_iff rc).mp encodes
      exact .inr ⟨by omega, frees a o found (by rw [same]; exact nofun)⟩
  | _ => exact common.elim

/-- The words of such values are common words. -/
private theorem commonWords (counts : CountsReady 0 w s m)
    (frees : ∀ a o, s.heap a = some o → o.header.references ≠ .uncounted →
      (m.mallocFree (w.embedding a)).isSome = true)
    {vs : List SourceValue} {words : List Value} (common : ∀ v ∈ vs, Common s v)
    (related : w.ArgumentsRelation vs words) : ∀ word ∈ words, CommonWord m word := by
  induction related with
  | nil => exact fun _ inside => nomatch inside
  | cons head _ ih =>
    intro word inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact commonWord counts frees (common _ (.head _)) head
    · exact ih (fun v member => common v (.tail _ member)) word inside

/-- A value of another thread is an object, and so is the default where a list has none. -/
private theorem commonObject {parts : List SourceValue} (common : ∀ v ∈ parts, Common s v) (i : Nat) :
    (parts.getD i (.tagged 0)).IsObject := by
  rw [List.getD_eq_getElem?_getD]
  cases at_ : parts[i]? with
  | none => trivial
  | some v => exact (common v (List.mem_of_getElem? at_)).isObject

/-- **A tree of objects at any new blocks represents the source objects**, and `lean_mark_mt` shares them. The world
after it has the next addresses at these blocks. -/
private theorem makes (framed : ghost.Framed) [ghost.headed.Route base] (drops : need.drops = true)
    (tasks : need.tasks = true) (relation : AllocationStateRelation ids reserved w s m)
    (tied : WithCounts 0 (RouteTie need code strings ghost.headed base) w s m)
    (live : ∀ b, reserved b → m.validBlock b) {x : Source.Model.Answer} {parts : List SourceValue}
    {words : List Value} {mid : Memory.State} {v : Value} {bs : List Block} (fits : x.Fits)
    (common : ∀ v ∈ parts, Common s v) (related : w.ArgumentsRelation parts words)
    (shares : CertiLean.Runtime.Shares (x.run parts s).2 (x.run parts s).1 t)
    (kept : m.PreservesExistingBlocks mid) (new : NewBlocks m mid bs) (made : Made ghost.headed words mid x bs v) :
    ∃ world out, MarkRun [v] mid out ∧
      StepsTo (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids reserved w m world t out ∧
        world.sourceNext = s.next + bs.length ∧ ∀ i b, bs[i]? = some b → world.embedding (s.next + i) = b := by
  obtain ⟨world, steps, value, next, placed⟩ := ForeignCalls.returnsAt (ForeignCalls.laws framed) relation tied live
    (fun i _ => ⟨commonObject common i, ForeignCalls.argumentAt related i⟩) fits kept new made
  obtain ⟨out, marked, more⟩ := sharesObjects framed drops tasks steps.relation steps.tied (.cons value .nil) shares
  exact ⟨world, out, marked, steps.trans more, next, placed⟩

/-- **A single change of another thread is one on the memory, and the tie of a counted body holds after it.** -/
theorem survivesStep (framed : ghost.Framed) [ghost.headed.Route base] (drops : need.drops = true)
    (tasks : need.tasks = true) (cells : need.cells = true) {c : Change}
    (relation : AllocationStateRelation ids reserved w s m)
    (tied : WithCounts 0 (RouteTie need code strings ghost.headed base) w s m)
    (live : ∀ b, reserved b → m.validBlock b) (step : c.Step s t) :
    ∃ later out,
      StepsTo (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids reserved w m later t out ∧
        ∀ names, Names names later → Moves ghost.headed names c m out := by
  have number {o : CertiLean.Runtime.HeapObject} {n : Nat} (shared : o.header.references = .multiThreaded n) :
      ∃ n, o.header.references.count? = some n := ⟨n, by rw [shared]; rfl⟩
  have negative {o : CertiLean.Runtime.HeapObject} {rc : Int32} (shared : o.header.references.Atomic)
      (encodes : o.header.references.Encodes rc) : rc.toInt < 0 := by
    cases same : o.header.references with
    | multiThreaded => rw [same] at encodes; have := encodes.1; have := encodes.2.2; omega
    | stuck =>
      rw [same] at encodes
      have := (CertiLean.Runtime.RcModel.isDropStopped_iff rc).mp encodes
      omega
    | _ => rw [same] at shared; exact shared.elim
  have frees (a : SourceAddress) (o : CertiLean.Runtime.HeapObject) (found : s.heap a = some o)
      (counted : o.header.references ≠ .uncounted) : (m.mallocFree (w.embedding a)).isSome = true :=
    mallocFree_isSome drops tasks relation tied.2 found counted
  cases step with
  | @count _ a o rc found shared below frozen =>
    obtain ⟨⟨old, read, encodes⟩, -, writable⟩ := tied.1 a o found
    obtain ⟨out, store⟩ := m.store_exists_of_validAccess .int32 (w.embedding a) 0 (.int rc.toUInt32)
      (writable shared.ne_uncounted)
    have held := recount framed.headed ⟨relation, tied.1, tied.2⟩ found (references := .ofShared rc)
      (by
        cases same : o.header.references with
        | multiThreaded n => exact .inr (.inl ⟨n, rfl⟩)
        | stuck => exact .inr (.inr (CertiLean.Runtime.RefCount.ofShared_stuck (frozen same)))
        | _ => rw [same] at shared; exact shared.elim)
      (CertiLean.Runtime.RefCount.ofShared_encodes below) CertiLean.Runtime.RefCount.ofShared_fits store
    refine ⟨w, out, ⟨.refl _, .store (fun isReserved => relation.heapBlock_not_reserved found isReserved)
      store, held.relation, held.counts, held.tied⟩, fun names agree => ?_⟩
    have place := agree a (relation.heapAddressBelow found)
    refine .count (by rw [place]; exact read) (negative shared encodes)
      (by rw [place]; exact frees a o found shared.ne_uncounted) below (fun stopped => ?_)
      (by rw [place]; exact store)
    cases same : o.header.references with
    | multiThreaded => rw [(sharedCount same encodes).2] at stopped; cases stopped
    | stuck => exact frozen same
    | _ => rw [same] at shared; exact shared.elim
  | @free _ a o n found shared =>
    obtain ⟨out, freed⟩ := Option.isSome_iff_exists.mp
      (frees a o found (by rw [shared]; exact nofun))
    refine ⟨w, out, (StepsTo.of_erase (step (projectionIds := ids) framed.headed).release relation tied
      found freed).1, fun _ agree => ?_⟩
    have place := agree a (relation.heapAddressBelow found)
    exact .free (by rw [place]; exact sharedAt tied.1 found shared) (by rw [place]; exact freed)
  | @make _ _ x args fits common shares =>
    obtain ⟨words, related⟩ : ∃ words, w.ArgumentsRelation args words := by
      clear shares
      induction args with
      | nil => exact ⟨[], .nil⟩
      | cons v vs rest =>
        obtain ⟨word, head⟩ := relation.common (common v List.mem_cons_self)
        obtain ⟨words, tail⟩ := rest fun x member => common x (List.mem_cons_of_mem _ member)
        exact ⟨word :: words, .cons head tail⟩
    obtain ⟨v, mid, -, ⟨kept, bs, new, made⟩, -⟩ := exists_builds (args := words) (fun _ => 0)
      framed.headed x (ForeignCalls.roomy (ForeignCalls.laws framed) relation tied.2) fits
      fun i _ => PromiseCall.isWord (commonObject common i) (ForeignCalls.argumentAt related i)
    obtain ⟨world, out, marked, steps, next, placed⟩ := makes framed drops tasks relation tied live fits common related
      shares kept new made
    exact ⟨world, out, steps, fun names agree =>
      .make ((agree.earlier steps.extension).values related) (commonWords tied.1 frees common related) kept new
        (fun i b found => (agree _ (by
          rw [next]; exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp found).1 _)).trans (placed i b found))
        made marked⟩
  | @cell _ _ k v common shares =>
    obtain ⟨word, related⟩ := relation.common common
    obtain ⟨vs, args⟩ : ∃ vs, RefOp.Args k vs v := by
      cases k <;> first | exact ⟨_, .tagged 0, .tagged 0, .tagged 0, rfl⟩ | exact ⟨_, .tagged 0, rfl⟩
    obtain ⟨_, world, mid, made, steps, value⟩ := RefCall.refines (ghost := ghost.headed) (op := .make k)
      (keepsAllocationWith framed.headed true) (tableKeeps framed).increment
      (keepsReplacement framed.headed true) (RefCall.supports (op := .make k) framed rfl)
      (RefOp.make_step k args common.isObject s) relation tied live (words := [word])
      (by rw [RefCall.present args]; exact .cons related .nil)
    obtain rfl := RefCell.Make.result made
    obtain ⟨out, marked, more⟩ := sharesObjects framed drops tasks steps.relation steps.tied
      (.cons value .nil) shares
    obtain ⟨below, same⟩ := EmbeddedValueRelation.heap_iff.mp value
    exact ⟨world, out, steps.trans more, fun names agree =>
      .cell ((agree.earlier steps.extension).value related) (commonWord tied.1 frees common related)
        ((agree _ below).trans (Value.pointer.inj same).1.symm) made marked⟩
  | @finish _ a o n state v found shared payload waits common =>
    have block := (tied.2.tasks tasks).taskBlock found (number shared)
    rw [payload] at block
    obtain ⟨headed, empty, data, first, second⟩ : SpecialHeader .task m (w.embedding a) ∧
        m.load .int64 (w.embedding a) 8 = some (.long 0) ∧
        (∃ data, m.load .int64 (w.embedding a) 16 = some data ∧ data ≠ .long 0) ∧
        m.validAccess .int64 (w.embedding a) 8 .writable = true ∧
        m.validAccess .int64 (w.embedding a) 16 .writable = true := by
      cases state with
      | finished value => exact absurd rfl (waits value)
      | _ => exact block
    obtain ⟨word, related⟩ := relation.common common
    obtain ⟨out, stores⟩ := PromiseCall.Stores.exists_of_writable word first second
    have valid := relation.sourceWellFormed.validObjects _ _ found
    simp only [CertiLean.Runtime.HeapObject.Valid, payload] at valid
    refine ⟨w, out, StepsTo.replaceInPlace (keepsReplacement framed.headed true).keepsWrite relation tied
      found (replacement := { o with payload := .task (.finished v) }) rfl (fun _ _ _ => nofun)
      ⟨valid.1, valid.2.1, valid.2.2.1, common.isObject⟩ (PromiseCall.write stores)
      (PromiseCall.finished valid.2.1 (stores.header headed) related
        (stores.value (PromiseCall.isWord common.isObject related)) stores.cleared), fun names agree => ?_⟩
    have place := agree a (relation.heapAddressBelow found)
    rw [← place] at headed empty data stores
    exact .finish headed (by rw [place]; exact sharedAt tied.1 found shared) (agree.value related)
      (commonWord tied.1 frees common related) empty data stores
  | @write _ a o n old new found shared payload common =>
    have held := (tied.2.released drops).2 a o found (number shared)
    rw [payload] at held
    obtain ⟨word, related, -⟩ := optionalWord relation common
    obtain ⟨_, out, -, ⟨-, store⟩, steps⟩ := RefCall.exists_write
      (keepsReplacement framed.headed true) (RefCall.writable drops cells) found (number shared) payload
      (fun x same => (common x same).isObject) relation tied related
    refine ⟨w, out, steps, fun names agree => ?_⟩
    have place := agree a (relation.heapAddressBelow found)
    exact .write (by rw [place]; exact held.1) (by rw [place]; exact sharedAt tied.1 found shared)
      (agree.optional related) (fun x same => commonWord tied.1 frees (common x same) (by subst same; exact related))
      (by rw [place]; exact store)
  | @force _ a o n closure new found shared payload common =>
    have held := (tied.2.released drops).2 a o found (number shared)
    have access := (tied.2.tasks tasks).taskBlock found (number shared)
    rw [payload] at held access
    obtain ⟨headed, empty, -⟩ := held
    obtain ⟨word, related, isWord⟩ := optionalWord relation common
    obtain ⟨out, stores⟩ := PromiseCall.Stores.exists_of_writable word access.1 access.2.1
    have valid := relation.sourceWellFormed.validObjects _ _ found
    simp only [CertiLean.Runtime.HeapObject.Valid, payload] at valid
    have now : CertiLean.Runtime.HeapObject.Valid CertiLean.RuntimeLimits.lean64
        { o with payload := .thunk new none } := by
      refine ⟨valid.1, valid.2.1, valid.2.2.1, ?_, trivial⟩
      cases new with
      | none => trivial
      | some x => exact (common x rfl).isObject
    refine ⟨w, out, StepsTo.replaceInPlace (keepsReplacement framed.headed true).keepsWrite relation tied
      found (replacement := { o with payload := .thunk new none }) rfl (fun _ _ _ => nofun) now
      (PromiseCall.write stores)
      (.cell now rfl ⟨stores.header headed, by
          cases new with
          | none => cases related; exact stores.value isWord
          | some => exact ⟨word, related, stores.value isWord⟩, stores.cleared⟩ nofun
        fun _ _ _ => ⟨(stores.access _ _).trans access.1, (stores.access _ _).trans access.2.1⟩),
      fun names agree => ?_⟩
    have place := agree a (relation.heapAddressBelow found)
    exact .force (by rw [place]; exact headed) (by rw [place]; exact sharedAt tied.1 found shared)
      (agree.optional related) (fun x same => commonWord tied.1 frees (common x same) (by subst same; exact related))
      (by rw [place]; exact empty) (by rw [place]; exact stores)

/-- A value that another thread can have is allocated. -/
private theorem allocated (relation : AllocationStateRelation ids reserved w s m) {v : SourceValue}
    (common : Common s v) : ValueAllocatedBelow w.sourceNext v := by
  cases v with
  | heap a => obtain ⟨_, found, -⟩ := common; exact relation.heapAddressBelow found
  | _ => trivial

/-- A change makes a tree of objects, or a new cell, or it makes no object. -/
private theorem next_of_step {c : Change} (step : c.Step s t) :
    (∃ start x parts, c = .make start x parts) ∨
      (∃ k v, c = .cell s.next k v ∧ t.next = s.next + 1) ∨ t.next = s.next := by
  cases step with
  | make => exact .inl ⟨_, _, _, rfl⟩
  | cell _ shares => exact .inr (.inl ⟨_, _, rfl, (CertiLean.Runtime.ShareRun.keeps shares).1⟩)
  | _ => exact .inr (.inr rfl)

/-- **Every outcome of a single change on the memory represents the heap after it**, with the objects at the same
blocks. A change that makes no tree has one outcome (`Contract.Moves.functional`), and the blocks of a tree can be
any new ones (`makes`). -/
theorem tracksStep (framed : ghost.Framed) [ghost.headed.Route base] (drops : need.drops = true)
    (tasks : need.tasks = true) (cells : need.cells = true) {c : Change}
    (relation : AllocationStateRelation ids reserved w s m)
    (tied : WithCounts 0 (RouteTie need code strings ghost.headed base) w s m)
    (live : ∀ b, reserved b → m.validBlock b) (step : c.Step s t) (agree : Names names w) {out : Memory.State}
    (moves : Moves ghost.headed names c m out) :
    ∃ later, StepsTo (WithCounts 0 (RouteTie need code strings ghost.headed base)) ids reserved w m later t out ∧
      Names names later := by
  have first := relation.sourceNext_eq
  by_cases tree : ∃ start x parts, c = .make start x parts
  · obtain ⟨start, x, parts, rfl⟩ := tree
    cases step with
    | make fits common shares =>
      cases moves with
      | make related _ kept new placed made marks =>
        obtain ⟨world, _, marked, steps, next, at_⟩ := makes framed drops tasks relation tied live fits common
          (agree.arguments related fun v inside => allocated relation (common v inside)) shares kept new made
        obtain rfl := marks.functional marked
        refine ⟨world, steps, fun a below => ?_⟩
        by_cases old : a < w.sourceNext
        · exact (agree a old).trans (steps.extension.toBlock_eq old).symm
        · have above : s.next ≤ a := first ▸ Nat.le_of_not_lt old
          have found := List.getElem?_eq_getElem (Nat.sub_lt_left_of_lt_add above (next ▸ below))
          have here := (placed _ _ found).trans (at_ _ _ found).symm
          rwa [Nat.add_sub_cancel' above] at here
  · have rest := (next_of_step step).resolve_left tree
    obtain ⟨later, _, steps, others⟩ := survivesStep framed drops tasks cells relation tied live step
    have next := steps.relation.sourceNext_eq
    have agrees : Names names later := by
      intro a below
      by_cases old : a < w.sourceNext
      · exact (agree a old).trans (steps.extension.toBlock_eq old).symm
      · rcases rest with ⟨k, v, rfl, more⟩ | same
        · obtain rfl : a = s.next := Nat.le_antisymm
            (Nat.le_of_lt_succ (show a < s.next + 1 by rw [← more, next]; exact below))
            (first ▸ Nat.le_of_not_lt old)
          cases moves with
          | cell _ _ placed =>
            cases others later.embedding.toBlock fun _ _ => rfl with
            | cell _ _ placed' => exact placed.trans placed'.symm
        · exact absurd (show a < w.sourceNext by rw [← first, ← same, next]; exact below) old
    obtain rfl := moves.functional (fun _ _ _ same => tree ⟨_, _, _, same⟩) (others names agrees)
    exact ⟨later, steps, agrees⟩

/-- **The tie of a counted body survives and tracks the changes of other threads**, when it has the parts of the
releases, of the tasks and of the references. -/
theorem survives (framed : ghost.Framed) [ghost.headed.Route base] (on : need.survives = true) :
    Survives ghost.headed (WithCounts 0 (RouteTie need code strings ghost.headed base)) ∧
      Tracks ghost.headed (WithCounts 0 (RouteTie need code strings ghost.headed base)) :=
  have ⟨drops, tasks, cells⟩ := RouteNeeds.survives_iff.mp on
  ⟨.of_step fun _ _ _ _ _ _ _ => survivesStep framed drops tasks cells,
    .of_step fun _ _ _ _ _ _ _ _ _ relation tied live step agree moves =>
      tracksStep framed drops tasks cells relation tied live step agree moves⟩

end RouteTie

end CertiLean.CompCert.V318.Concrete.Runtime

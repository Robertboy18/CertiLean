/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Contract.Exact.Promises
import CertiLean.Contract.Exact.Waits
import CertiLean.Contract.Others
import CertiLean.EndToEnd.Closing.Closure.OneResult
import CertiLean.Tactic.Axioms
import CertiLean.Tactic.Certify.Route.Numbers.First

/-!
# What the premise about the contracts asks of a runtime

`ContractLayer.IncludesOf` asks a runtime for a call with some outcome of the rule, for each call that a rule admits. A
rule with one outcome for each call asks for this one. A contract with several parts asks for some outcome of each part
(`Entry.parts`).

* **References, thunks, tasks and promises, for the calling thread alone:** each call has at most one result and one
  memory (`refs_one`, `promises_one`, `waits_one`), and `lean_mark_mt` leaves one memory (`mark_one`).
* **The same calls beside other threads:** for each interleaving that the claim is about, and from each memory that
  represents its first heap, the runtime has some call that follows it (`exists_call`). There a change is about an
  object of the source, at the block where the memory has it (`about_object`). None is about an object that only the
  calling thread has or about a persistent one (`not_moves_own`), and none is about a static (`not_moves_static`).
* **A claim about pairs of changes**, where the calling thread can be alone too, is the one about these interleavings
  (`beside_pairs_iff`, `includesOf_pairs`). `LoopCalls` has a function where it cannot be alone.
* **The contracts of all tables, for the functions that make a big number:** a runtime with one result per call that
  gives every number a block of the same size meets them (`numbers_one_size`).
* **The contracts of a module together with those of its initializers:** a runtime with one result per call meets them
  for every module and every order of initializers (`initializers_asked`).

docs/TRUST.md (Other threads) says what this means for a claim.
-/

namespace CertiLeanTest.Certify.ContractOutcomes

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime.Contract CertiLean.EmitC
open CertiLean.EndToEnd (RouteRuntime chosenBase oneResult_chosenBase)
open CertiLean.Runtime (SpecialTag)
open CertiLean.Source.Model (Beside CallStep Change Interleaving PromiseOp RefOp WaitOp)

variable {runtime : Concrete.Runtime.Interface} {ghost : MpzGhost} {own : CallStep} {others : Interleaving → Prop}
  {x : Interleaving} {e : Entry} {dropped : List Bool} {names : SourceAddress → Block}
  {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop} {ids : ProjectionHeaderClight.Identifiers}

/-! ## The changes of other threads -/

/-- The change `c` is about the object at the address `a`: another thread changes its count, frees it or gives it a
value. -/
def About (c : Change) (a : SourceAddress) : Prop :=
  (∃ new, c = .count a new) ∨ c = .free a ∨ (∃ v, c = .finish a v) ∨ (∃ v, c = .write a v) ∨ ∃ v, c = .force a v

/-- **No change is about a static or a local variable of C**: none is about a block that `free` does not take. -/
theorem not_moves_static {names : SourceAddress → Block} {a : SourceAddress} {m out : Memory.State}
    (static : m.mallocFree (names a) = none) {c : Change} (about : About c a) : ¬ Moves ghost names c m out := by
  have apart : ¬ (m.mallocFree (names a)).isSome = true := by rw [static]; exact nofun
  have headed {kind : SpecialTag} (object : SpecialHeader kind m (names a)) : False :=
    apart (mallocFree_isSome_iff.mpr object.sizeWord)
  intro moves
  rcases about with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · cases moves with | count _ _ frees => exact apart frees
  · cases moves with | free _ freed => exact nomatch static.symm.trans freed
  · cases moves with | finish object => exact headed object
  · cases moves with | write object => exact headed object
  · cases moves with | force object => exact headed object

/-- **No change is about an object that only the calling thread has, or about a persistent one.** When the count at the
block of the address `a` is not negative, no other thread changes this count, frees the object or gives it a value. -/
theorem not_moves_own {names : SourceAddress → Block} {a : SourceAddress} {m out : Memory.State} {rc : Int32}
    (count : DecRef.CountAt m (names a) Offset.zero rc) (own : 0 ≤ rc.toInt) {c : Change} (about : About c a) :
    ¬ Moves ghost names c m out := by
  have apart {old : Int32} (read : DecRef.CountAt m (names a) Offset.zero old) : ¬ old.toInt < 0 := by
    cases DecRef.CountAt.unique count read
    omega
  intro moves
  rcases about with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · cases moves with | count read shared => exact apart read shared
  · cases moves with | free shared => exact apart shared.choose_spec.1 shared.choose_spec.2.1
  · cases moves with | finish _ shared => exact apart shared.choose_spec.1 shared.choose_spec.2.1
  · cases moves with | write _ shared => exact apart shared.choose_spec.1 shared.choose_spec.2.1
  · cases moves with | force _ shared => exact apart shared.choose_spec.1 shared.choose_spec.2.1

/-- **What the premise asks for beside other threads.** Let `x` be an interleaving that the claim allows, and let the
tie `good` survive the changes of other threads. When each call of the calling thread refines its step in `x`, the
runtime has some call that follows `x`, from each memory that represents the first heap of `x`. -/
theorem exists_call (includes : ContractLayer.IncludesOf [e.beside dropped own others] runtime ghost)
    {part : Outcomes} (is : e.parts part) (runs : x.Runs own) (allowed : others x) (survives : Survives ghost good)
    (refines : EachRefines good ids (e.within part ghost) (presentBy dropped x.arguments) x.entered x.left x.result)
    {m : Memory.State} {words : List Value}
    (start : Represents good ids names x.first (presentBy dropped x.arguments) m words) :
    ∃ v out, Follows x good ids names dropped (e.within part) ghost words m v out ∧
      runtime.externalCall e.external words m runtime.emptyTrace v out := by
  obtain ⟨_, _, follows⟩ := exists_follows runs survives refines start
  obtain ⟨v, out, found, call⟩ := includesOf_singleton_beside_iff.mp includes _ (.run is runs allowed good ids names)
    ⟨⟨survives, refines⟩, follows⟩
  exact ⟨v, out, found.2, call⟩

/-- **A change of another thread is about an object of the source, at its block.** In a call that follows an
interleaving the memory represents its first heap, and the first change is about the block of an object of this heap. So
the premise asks for no change at a block that holds other data and only looks like an object. -/
theorem about_object {calls : Outcomes} {args : List Value} {m out : Memory.State} {v : Value} (runs : x.Runs own)
    (follows : Follows x good ids names dropped calls ghost args m v out) {c : Change} {rest : List Change}
    (first : x.before = c :: rest) {a : SourceAddress} (about : About c a) :
    ∃ w blocks o mid, AllocationStateRelation ids (fun _ => False) w x.first m ∧ good w x.first m ∧
      x.first.heap a = some o ∧ blocks a = w.embedding a ∧ Moves ghost blocks c m mid := by
  obtain ⟨⟨w, relation, tied, -, agree⟩, blocks, _, _, old, moved, -⟩ := follows
  have enters := runs.enters
  rw [first] at enters moved
  cases enters with | cons step =>
  cases moved with | cons move =>
  obtain ⟨o, found⟩ : ∃ o, x.first.heap a = some o := by
    rcases about with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases step <;> exact ⟨_, ‹_›⟩
  have below := relation.heapAddressBelow found
  exact ⟨w, blocks, o, _, relation, tied, found,
    (old a (relation.sourceNext_eq.symm ▸ below)).trans (agree a below), move⟩

/-! ## Pairs of changes -/

/-- The interleavings with a pair of changes of `pairs`, and those of the calling thread alone. -/
def Pairs (pairs : List Change → List Change → Prop) (x : Interleaving) : Prop :=
  x.Alone ∨ pairs x.before x.after

/-- **A call beside the changes of `pairs`** is the step of the calling thread, or this step with one of the pairs
around it. -/
theorem beside_pairs_iff {pairs : List Change → List Change → Prop} {arguments : List SourceValue}
    {s t : CertiLean.Runtime.State} {r : SourceValue} :
    Beside (Pairs pairs) own arguments s t r ↔ own arguments s t r ∨ ∃ before after u v, pairs before after ∧
      Change.Run Change.Step before s u ∧ own arguments u v r ∧ Change.Run Change.Step after v t := by
  constructor
  · rintro ⟨x, still | given, runs, rfl, rfl, rfl, rfl⟩
    · exact .inl (runs.of_alone still)
    · exact .inr ⟨_, _, _, _, given, runs.enters, runs.step, runs.leaves⟩
  · rintro (step | ⟨before, after, u, v, given, enters, step, leaves⟩)
    · exact .of_own (fun _ => .inl) step
    · exact ⟨⟨arguments, before, after, s, u, v, t, r⟩, .inr given, ⟨enters, step, leaves⟩, rfl, rfl, rfl, rfl⟩

/-- **The premise at these interleavings**: the calls of the calling thread alone, and those with one of the pairs. -/
theorem includesOf_pairs {pairs : List Change → List Change → Prop}
    (alone : ContractLayer.IncludesOf [e] runtime ghost)
    (includes : ContractLayer.IncludesOf [e.beside dropped own fun x => pairs x.before x.after] runtime ghost) :
    ContractLayer.IncludesOf [e.beside dropped own (Pairs pairs)] runtime ghost :=
  includesOf_beside_iff.mpr fun x given => given.elim
    (fun still => includesOf_beside_iff.mp (includesOf_beside_alone alone) x still)
    (includesOf_beside_iff.mp includes x)

/-! ## The contracts of references and promises have one outcome -/

/-- **One outcome**: from a memory and arguments the rule has at most one result and one memory. For such a rule the
premise asks for one call. -/
def OneOutcome (e : Entry) : Prop :=
  ∀ ghost, Det (e.rule ghost)

/-- `lean_mark_mt` leaves one memory. -/
theorem mark_one {vs : List Value} {m out out' : Memory.State} (left : MarkRun vs m out) (right : MarkRun vs m out') :
    out = out' :=
  left.functional right

/-- The contracts of the functions on thunks, references and finished tasks have one outcome. -/
theorem refs_one (op : RefOp) : OneOutcome (RefCell.entry op) :=
  RefCell.det op

/-- The contracts of `IO.Promise.resolve` and `IO.Promise.result?` have one outcome. -/
theorem promises_one (op : PromiseOp) : OneOutcome (PromiseCall.entry op) :=
  PromiseCall.det op

/-- The contracts of the functions that return the value of a task have one outcome. -/
theorem waits_one (op : WaitOp) : OneOutcome (WaitCall.entry op) :=
  WaitCall.det op

/-! ## All big numbers have blocks of one size -/

/-- **One runtime for each table of digits**, as `alloc_mpz` makes its numbers (object.cpp:1383, with
`sizeof(mpz_object)` = 24). In every program some base runtime meets the premise of the claims, with all contracts
that a claim can ask for. What it is at the ghost of a table depends on no memory, no world and no heap, it has one result per
call there, and every number, those of the caller and those that a call of any contract makes, is in a block with the
permissions of `malloc 24`, in every memory and whatever the number is. -/
theorem numbers_one_size (program : CheckedProgram) {externs : CertiLean.Source.Model.Externs}
    (unanswered : externs.gives = .none) :
    ∃ base : MpzGhost → Concrete.Runtime.Interface,
      RouteRuntime program base externs CertiLean.EndToEnd.Closing.askedContracts ∧
      ∀ digits : DigitTable,
        OneResult (base digits.ghost) (GeneratedRuntime.functions ++ runtimeContracts.map Entry.external) ∧
        ∀ (memory : Memory.State) (block : Block) (i : Int), digits.ghost.mpzOf memory block = some i →
          memory.maximumPermission block = MpzGhost.objectPermissions :=
  ⟨chosenBase program, .chosen program unanswered, fun _ =>
    ⟨oneResult_chosenBase program _, fun _ _ _ => DigitTable.ghost_permissions⟩⟩

open CertiLean.EndToEnd CertiLean.EndToEnd.Closing in
/-- **The premise of a claim about a module after its initializers can be met** by a runtime with one result per call:
with the contracts of any function map and those of any order of initializers, and with that of `lean_cstr_to_nat`
alone. -/
theorem initializers_asked (program : CheckedProgram) {externs : CertiLean.Source.Model.Externs}
    (unanswered : externs.gives = .none) (selection : ContractSelection) (ints : Bool)
    (nats : List NatArithClight.Kind) (ariths : List IntArithClight.Kind) (order : InitializerOrder) :
    RouteRuntime program (chosenBase program) externs
        (selectedContracts selection ints nats ariths ++ NumberInit.used order) ∧
      RouteRuntime program (chosenBase program) externs
        (selectedContracts selection ints nats ariths ++ [cstrToNatEntry]) :=
  by
    have maps : selectedContracts selection ints nats ariths ⊆ askedContracts :=
      askedContracts_of_map selectedContracts_subset
    have literal : [cstrToNatEntry] ⊆ askedContracts := by
      intro e member
      obtain rfl := List.mem_singleton.mp member
      exact initializerContracts_subset (.head _)
    exact ⟨.chosen program unanswered (List.append_subset.mpr ⟨maps, NumberInit.used_subset⟩),
      .chosen program unanswered (List.append_subset.mpr ⟨maps, literal⟩)⟩

#assert_axioms not_moves_static not_moves_own exists_call about_object beside_pairs_iff includesOf_pairs mark_one
  refs_one promises_one waits_one numbers_one_size initializers_asked

end CertiLeanTest.Certify.ContractOutcomes

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayCounted
public import CertiLean.EndToEnd.Certify.ArrayPersistent.Publication
public import CertiLean.Tactic.Certify.ArrayPersistent.Wrapped

/-! # Chaining the publication of a replicated array, a record and its forwarded value -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Replicated

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall
open TaggedPublication (globals source Keeps Writable)

open Publication

variable {input : Input} {initial memory : Memory.State} {allocation : BlockAllocation}

/-- The module's initial array, string, thunk and count facts follow from the empty heap. -/
theorem initialTie (program : CheckedProgram) (allocation : BlockAllocation)
    (memory : Memory.State) :
    GatedCountedTie True (StringsDefined program) (ThunksDefined program) allocation source memory := by
  have empty : ∀ a, source.heap a = none := by
    intro a
    simp [source, GroundStatics.initialSource, GroundStatics.initialSourceOf]
  refine ⟨⟨?_, fun _ => ⟨?_, fun _ => ?_⟩⟩, fun _ => ?_⟩
  · intro a _ _ _ _ lookup; rw [empty] at lookup; cases lookup
  · intro a _ _ _ _ _ lookup; rw [empty] at lookup; cases lookup
  · intro a _ _ _ lookup; rw [empty] at lookup; cases lookup
  · intro a _ lookup; rw [empty] at lookup; cases lookup

/-- Run the singleton array certificate from the actual initial memory. -/
theorem runArray (input : Input) (read : input.ObjectColdRead)
    (init : Input) (n tag : Nat)
    (same : init.program = input.program) (function : init.function = read.initFunction)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (exec : Literal init n tag)
    (claim : CountedArrayModuleCallRefines init.program [init.declaration]
      init.function init.declaration init.code)
    (initialized : Global.initialMemory input.program.input = some initial)
    {post : Memory.State → Prop}
    (after : ∀ next released, Ready input.program read initial next (marked n tag) 0 released →
      post released) (ghost : MpzGhost) :
    Run input.program (arrayRuntime input.program ghost) read initial post := by
  have kept : Keeps input.program initial initial := by
    intro b h
    obtain ⟨_, symbol⟩ := h
    exact ⟨Global.initialMemory_findSymbol_validBlock
      input.programCertificate.definitionNamesNodup initialized symbol, fun _ _ => rfl⟩
  refine runOfCall (TaggedPublication.writable read initialized cells) (markArray n tag) ?_ after
  intro model caller locals temps k dst
  obtain ⟨final, run, restored⟩ := exec
  rw [same] at claim
  have sim := claim ghost [] source (Source.Model.enter source) (.heap 0) final
    (by rw [empty]; exact .nil) (by rw [empty]; rfl) run
  rw [restored, empty] at sim
  obtain ⟨target, later, next, traces, steps, _, frame, relation, ties, related, _⟩ :=
    sim (globals input.program) (BlockAllocation.entry initial.nextBlock) initial []
      caller locals temps k dst ((input.onceInitialWorld initialized).1 _)
      (initialTie input.program _ _) (fun b h => (kept b h).1) .nil
      (by rw [noArgs]; exact .nil)
  rw [function] at steps
  exact ⟨target, later, next, traces, steps, kept.call frame,
    MarkState.of_arrays relation (ties.2 trivial) ties.1.1
      (fun _ _ lookup _ => .inr (arrayKinds n tag lookup)), related⟩

/-- Every object of the heap of `sealedRecord n tag info k` whose count is not `uncounted` is a constructor object. -/
theorem sealedKinds (n tag : Nat) (info : CtorInfo) (k : Nat) {a o}
    (lookup : (sealedRecord n tag info k).heap a = some o)
    (live : o.header.references ≠ .uncounted) :
    ∃ fields us bytes, o.payload = .constructor fields us bytes := by
  change (if a = 1 then _ else (wrapped n tag info k).heap a) = some o at lookup
  split at lookup
  · cases lookup; exact (live rfl).elim
  · exact recordKinds n tag info k lookup live

/-- The forwarding module reads the already marked record and returns the same address.
The subsequent mark walk observes a zero count. -/
theorem forward (read : input.ObjectColdRead) (init helper : Input)
    (prior : helper.ObjectColdRead)
    (same : init.program = input.program) (function : init.function = read.initFunction)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (typed : Direct.ofImpureType prior.declaration.type = .ok .leanObjectPointer)
    (forwarder : forwardErased? init.code = some helper.declaration.name)
    (body : helper.declaration.value = .code helper.code)
    (arity : helper.declaration.params.toList.length = 1)
    (load : readReturn? helper.code = some prior.name)
    (claim : ModuleClaim init [init, helper] [prior.entry])
    (object : Direct.ofImpureType read.declaration.type = .ok .leanObjectPointer)
    (reader : ReaderClaim input read)
    {n tag k : Nat} {info : CtorInfo}
    (start : Ready input.program prior initial allocation (sealedRecord n tag info k) 1 memory)
    (initialized : Global.initialMemory input.program.input = some initial) :
    Run input.program (dispatcher input.program) read memory
      (Reader input read (sealedRecord n tag info k) 1) := by
  obtain ⟨parameter, params⟩ := List.length_eq_one_iff.mp arity
  have live := recordPersistent n tag info k
  obtain ⟨o, found, zero⟩ := live 1 rfl
  refine runNext read init [init, helper] [prior.entry] same function empty noArgs cells
    (fun _ => .heap 1) (by
      intro e h; obtain rfl := List.mem_singleton.mp h; exact .heap _ _ typed)
    claim start.kept start.relation start.counts start.warm ?_ (fun _ _ => sealedKinds n tag info k)
    (.tail (.persistent found zero) (.refl _ _)) initialized
    (fun _ _ ready => readerOfReady object reader ready)
  exact forwardErased?_run (helper := helper.declaration) forwarder (by simp) body params load
    (tablesStored_of_cell (entry := prior.entry) (List.mem_singleton_self _)) live

end CertiLean.EndToEnd.Closing.Replicated

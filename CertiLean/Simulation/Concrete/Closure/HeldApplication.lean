/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.ClosureApplication.Over
public import CertiLean.Simulation.Concrete.Closure.UnderApplication
public import CertiLean.Simulation.Concrete.Layers.ClosureOver
import all CertiLean.Simulation.Concrete.Closure.Application

/-! # Simulating the first call of an oversaturated application

The old closure is present during the callee's execution. World extension
preserves its block number. The release is justified in the callee's
returned world, with the count found on return.
-/

@[expose] public section
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.EmitC
open ClosureApplicationRuntimeLayer

variable {program : CheckedProgram} {base : Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers} {code : Name → Value}
    {call : Name → List SourceValue → CertiLean.Runtime.State →
      CertiLean.Runtime.State → SourceValue → Prop}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {reserved : Block → Prop} {a : BlockAllocation} {m : Memory.State}
    {s returned : CertiLean.Runtime.State} {f : Name} {next : SourceValue}

/-- A stopped callee run includes the lookup, function type and complete
silent path required by the direct closure calling convention. -/
theorem CalleesRunWith.direct {xs : List SourceValue} {vs : List Value}
    (callees : CalleesRunWith program base ids code call extra)
    (invoked : call f xs s returned next)
    (rel : AllocationStateRelation ids reserved a s m)
    (counts : CountsReady 0 a s m)
    (closures : EmbeddedClosureHeapRelation a.embedding code s.heap m)
    (held : ∀ premise ∈ extra, premise a s m)
    (valid : ∀ b, reserved b → m.validBlock b)
    (args : a.ArgumentsRelation xs vs) :
    ∃ w done later,
      DirectRun program base (code f) vs m w done ∧
      a.Extends later ∧ m.PreservesReservedBlocks reserved done ∧
      AllocationStateRelation ids reserved later returned done ∧
      CountsReady 0 later returned done ∧
      EmbeddedClosureHeapRelation later.embedding code returned.heap done ∧
      (∀ premise ∈ extra, premise later returned done) ∧ later.ValueRelation next w := by
  obtain ⟨function, found, type, run⟩ := callees _ _ _ _ _ invoked
  obtain ⟨w, done, later, traces, steps, silent, post⟩ :=
    run _ _ _ _ rel counts closures held valid args
  exact ⟨w, done, later,
    ⟨function, traces, found, by rwa [argumentsRelation_length args], steps, silent⟩, post⟩

/-- The first stage returns a value for the remaining application and
releases the old closure. All additional premises are preserved through
the increments and through the final free or nonfinal release. -/
theorem heldApplication {address : SourceAddress} {old : CertiLean.Runtime.HeapObject}
    {saved first : List SourceValue} {vs : List Value}
    {entered released : CertiLean.Runtime.State}
    (callees : CalleesRunWith program base ids code call extra)
    (lookup : s.heap address = some old)
    (payload : old.payload = .closure f (saved.length + first.length) saved)
    (positive : 0 < first.length) (direct : saved.length + first.length ≤ 16)
    (hold : CertiLean.Runtime.HeldForCall address old saved s entered returned released)
    (invoked : call f (saved ++ first) entered returned next)
    (rel : AllocationStateRelation ids reserved a s m)
    (counts : CountsReady 0 a s m)
    (closures : EmbeddedClosureHeapRelation a.embedding code s.heap m)
    (held : ∀ premise ∈ extra, premise a s m)
    (valid : ∀ b, reserved b → m.validBlock b)
    (args : a.ArgumentsRelation first vs)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise) :
    ∃ w done later,
      HeldRun program base (.pointer (a.embedding address) Offset.zero) vs m w done ∧
      a.Extends later ∧ m.PreservesReservedBlocks reserved done ∧
      AllocationStateRelation ids reserved later released done ∧
      CountsReady 0 later released done ∧
      EmbeddedClosureHeapRelation later.embedding code released.heap done ∧
      (∀ premise ∈ extra, premise later released done) ∧ later.ValueRelation next w := by
  have len := argumentsRelation_length args
  have below := rel.heapAddressBelow lookup
  cases hold with
  | exclusive one present =>
    obtain ⟨targets, loaded, related⟩ := readExclusivePrefix (allocation := a)
      rel.sourceWellFormed closures lookup one payload (by omega) direct
    obtain ⟨w, after, later, callRun, ext, frame, post, ready, cells, kept, value⟩ :=
      callees.direct invoked rel counts closures held valid (argumentsRelation_append related args)
    obtain ⟨done, release, keep, final, finalCounts, finalCells⟩ :=
      releaseExclusiveClosure post ready cells present one payload (by omega)
    obtain ⟨_, _, effect⟩ := Memory.State.mallocFree_eq_some release
    have endHeld : ∀ premise ∈ extra, premise later (returned.eraseObject address) done :=
      fun premise member =>
        releases premise member post present effect (kept premise member)
    rw [ext.toBlock_eq below] at release
    refine ⟨w, done, later, .exclusive ?_ callRun release, ext, frame.trans keep,
      final, finalCounts, finalCells, endHeld, value⟩
    rw [argumentsRelation_length related, len]
    exact loaded
  | @shared entered returned released current many retain present _ nonfinal drop =>
    have block := closures address old _ _ _ lookup payload
    obtain ⟨targets, loads, count, represented⟩ :=
      block.exists_closureArgumentLoads saved.length 0 (by omega)
    have related : a.ArgumentsRelation saved targets :=
      argumentsRelation_of_getElem? count fun i x y left =>
        represented i x y (by simpa using left)
    obtain ⟨rc, read, encodes⟩ := block.rcRead
    obtain ⟨before, retainRun, beforeRel, beforeCounts, retained, beforeKeep⟩ :=
      exists_fixedIncrements rel counts retain related
    have beforeCells := beforeKeep _ (EmbeddedClosureHeapRelation.keepsIncrementZero code) closures
    have beforeHeld : ∀ premise ∈ extra, premise a entered before :=
      fun p hp => beforeKeep p (increments p hp) (held p hp)
    obtain ⟨o, atOld, same⟩ := retain.keepsPayload lookup
    have pointer := (beforeCells address o _ _ _ atOld (same.trans payload)).functionRead
    obtain ⟨w, after, later, callRun, ext, frame, post, ready, cells, kept, value⟩ :=
      callees.direct invoked beforeRel beforeCounts beforeCells beforeHeld
        (fun b h => retained.validBlock (valid b h)) (argumentsRelation_append related args)
    obtain ⟨done, release, final, finalCounts, keep, rest⟩ :=
      exists_nonfinalRelease post ready present nonfinal drop
    rw [ext.toBlock_eq below] at release
    refine ⟨w, done, later,
      .shared (by omega) ?_ read (countWord_ne_one encodes many)
        (block.closureTagRead (closureTag_of_wellFormed rel.sourceWellFormed lookup payload))
        ?_ ?_ ?_ retainRun pointer callRun release, ext, (retained.trans frame).trans keep,
      final, finalCounts, rest _ (EmbeddedClosureHeapRelation.keepsDecrement code) cells,
      fun p hp => rest p (decrements p hp) (kept p hp), value⟩
    · rw [count, len]
      exact direct
    · rw [count, len]
      exact block.arityRead
    · rw [count]
      exact block.fixedCountRead
    · rwa [count]

end CertiLean.CompCert.V318.Concrete.Runtime

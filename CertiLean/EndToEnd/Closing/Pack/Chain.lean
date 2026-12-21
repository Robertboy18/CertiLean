/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.Pack.PushPrefix

/-! Close a publication path with a read of its final stored value. -/

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall.PersistentPush
open CertiLean.CompCert.V318.Concrete.Laws

variable {input : Input} {read : input.ObjectColdRead} {program : CheckedProgram}
  {ps : Pointers} {cs : Cells} {empty : Option Name}
  {done : List (Name × Clight.Ident × Clight.Ident)} {arrays : List (Name × Nat)} {path : Path}

/-- The initial memory, executed stages, publication stores and warm getter.
The initializer calls use the stated runtime for each stage. This is a setup
sequence and makes no contention or lock-acquisition claim. -/
def ChainReturns (input : Input) (read : input.ObjectColdRead) (path : Path) : Prop :=
  ∃ initial, Global.initialMemory input.program.input = some initial ∧
    path.run initial fun m => ∃ reserved w s a,
      AllocationStateRelation dispatcherIds reserved w s m ∧
      CountsReady 0 w s m ∧ Published input.program read reserved w s m a ∧
      ∀ caller locals temps k dst,
        ClightCallReturns input.program (dispatcher input.program) dispatcherIds
          reserved reserved input.function [] caller locals temps k dst m w
          (GeneratedValueType · input.declaration.type) s (.heap a)

/-- A getter consumes the pointer of a published cell in the final world without
any caller-supplied heap, source execution or warm-cell premise. -/
theorem Prefix.finish (priorRun : Prefix program ps cs empty done arrays path)
    (same : input.program = program) (mem : (read.name, read.slot, read.cell) ∈ done)
    (object : Direct.ofImpureType read.declaration.type = .ok .leanObjectPointer)
    (args : input.declaration.params.toList = []) (params : input.function.parameters = [])
    (getter : readsStored read.name input.code = true)
    (reader : Publication.ReaderClaim input read) : ChainReturns input read path := by
  subst same
  obtain ⟨_, _, initial, initialized, run⟩ := priorRun
  refine ⟨initial, initialized, path.mono run ?_⟩
  rintro m ⟨w, s, addr, world, prior, -⟩
  have prev : Published input.program read _ w s m (addr read.name) :=
    ⟨prior.live _ mem, fun e h => by
      obtain rfl := List.mem_singleton.mp h
      exact prior.hot _ mem⟩
  have certified := reader (fun _ => .heap (addr read.name)) (by
    intro e mem; obtain rfl := List.mem_singleton.mp mem; exact .heap _ _ object)
  have runs := certified.atWarm world.relation world.valid prev.hot
  exact ⟨_, w, s, addr read.name, world.relation, world.counts, prev,
    runs.getter (name := read.name) (slot := read.slot) (cell := read.cell)
      List.mem_cons_self prev.live args params getter⟩

/-- A proof by reduction that every local pointer belongs to the pool. -/
theorem subset (a b : Pointers) (ok : (a.all fun p => b.contains p) = true) :
    ∀ p ∈ a, p ∈ b := fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp ok _ h)

/-- Read all requested static roots by the kernel's checked ground-value decoder. -/
theorem ground (input : Input) (names : List (Name × String)) (fuel : Nat)
    (ok : (names.all fun e => (ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items
      fuel e.2).isSome) = true) :
    ∀ e ∈ names, (ToClight.pointerGroundValue? input.programCertificate.surfaceUnit.items
      fuel e.2).isSome = true :=
  List.all_eq_true.mp ok

end CertiLean.EndToEnd.Closing.Pack

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Closing.Pack.PushPrefix

/-! Close a publication path with a read of its final stored value. -/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall.PersistentPush
open CertiLean.CompCert.V318.Concrete.Laws

variable {input : Input} {read : input.ObjectColdRead} {program : CheckedProgram}
  {ps globals : Pointers} {cs : Cells} {empty : Option Name}
  {done : List (Name × Clight.Ident × Clight.Ident)} {arrays : List (Name × Nat × Nat)}
  {path : Path}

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
theorem Prefix.finish (priorRun : Prefix program ps cs empty done globals arrays path)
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

/-- The initial memory, the executed stages with their stores, and a call of `input`, a constant
with no parameter, that reads what they published: its source run returns an object from the
state after the stages, and its Clight function returns the related pointer to every caller
frame. The initializer calls use the stated runtime for each stage. -/
def ReadReturns (input : Input) (members : List Input) (pointers : Pointers) (table : Cells)
    (path : Path) : Prop :=
  ∃ initial, Global.initialMemory input.program.input = some initial ∧
    path.run initial fun m => ∃ reserved w s value last a,
      TableInputs input.program members pointers table value reserved w s m ∧
      Runs input members pointers table value s last a ∧
      ∀ caller locals temps k dst,
        ClightCallReturns input.program (dispatcher input.program) dispatcherIds
          reserved reserved input.function [] caller locals temps k dst m w
          (GeneratedValueType · input.declaration.type) (Source.Model.leave s last) (.heap a)

/-- What the kernel checks of a constant `input` with no parameter that reads published cells,
assigned globals and static pointers, at its members and tables. -/
structure Reads (input : Input) (members : List Input) (pointers : Pointers) (table : Cells) :
    Prop where
  noParams : input.declaration.params.toList = []
  noArgs : input.function.parameters = []
  exec : ∀ (addr : Name → SourceAddress) (s : CertiLean.Runtime.State),
    (compute input members pointers table (fun n => .heap (addr n)) s).isSome = true
  certified : Publication.ModuleClaim input members table pointers

/-- A constant with no parameter runs after the stages that publish the cells and assign the
globals it reads, with no premise on the caller world. It may read any number of them and of
static pointers, and return one of them or a new object. -/
theorem Prefix.reads {members : List Input} {ptrs : Pointers} {consumed : Cells}
    (priorRun : Prefix program ps cs empty done globals arrays path)
    (same : input.program = program) (sub : ∀ p ∈ ptrs, p ∈ ps ++ globals)
    (earlier : consumedCheck consumed done = true)
    (checked : Input.tableObjectsCheck members ptrs = true)
    (stage : Reads input members ptrs consumed) :
    ReadReturns input members ptrs consumed path := by
  subst same
  obtain ⟨_, _, initial, initialized, run⟩ := priorRun
  refine ⟨initial, initialized, path.mono run ?_⟩
  rintro m ⟨w, s, addr, world, prior, -⟩
  have inputs := prior.inputs world.toWorld (members := members) sub checked earlier
  obtain ⟨last, a, _, _, runs, _, _, _, call⟩ :=
    inputs.call stage.noParams stage.noArgs (stage.exec _ _) stage.certified world.access.valid
  refine ⟨_, w, s, _, last, a, inputs, runs, fun caller locals temps k dst => ?_⟩
  obtain ⟨target, later, next, traces, steps, ext, frame, start, related, typed, _⟩ :=
    call caller locals temps k dst
  exact ⟨target, later, next, traces, steps, ext, frame, start.relation, related, typed⟩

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

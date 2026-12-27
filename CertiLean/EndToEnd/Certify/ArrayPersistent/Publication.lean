/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Certify.ArrayPersistent.Cold
public import CertiLean.EndToEnd.Closing.Tagged.Publication

/-!
# Publishing a counted initializer result

Each checked call runs at its own specified runtime. The mark walk visits counted objects,
then the stores release the cell. The resulting memory, count relation and warm cell supply
the actual caller of the following initializer or reader.
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Publication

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

variable {input : Input} {program : CheckedProgram}
    {initial memory : Memory.State} {allocation : BlockAllocation}

/-- A Clight call, followed by the three publication stores and the mark walk. -/
def Run (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (read : input.ObjectColdRead) (memory : Memory.State) (post : Memory.State → Prop) : Prop :=
  let model := clightModel program runtime
  ∀ (caller : Clight.Function) (locals : ClightSemantics.LocalEnvironment model)
      (temps : ClightSemantics.TempEnvironment model)
      (k : ClightSemantics.Continuation model) (dst : Clight.Ident),
    ∃ target later traces released,
      ClightSemantics.Steps model (Clight1FunctionEntry program runtime)
        (.calling (.internal read.initFunction) [] (.call (some dst) caller locals temps k) memory)
        traces (.executing caller .skip k locals (temps.set dst target) later) ∧
      (∃ slot cell stored walked published,
        (Global.ofProgram program.input).findSymbol read.slot = some slot ∧
        (Global.ofProgram program.input).findSymbol read.cell = some cell ∧
        later.store .int64 slot 0 target = some stored ∧
        MarkPersistentMemoryRun program.input [target] stored [] walked ∧
        walked.store .int32 cell 0 (.int 1) = some published ∧
        published.store .int32 cell 4 (.int 0) = some released ∧
        released.load .int64 slot 0 = some target) ∧ post released

/-- What is available after publication, including permissions for later writes. -/
structure Ready (program : CheckedProgram) (read : input.ObjectColdRead)
    (initial : Memory.State) (allocation : BlockAllocation) (state : CertiLean.Runtime.State)
    (address : SourceAddress) (memory : Memory.State) : Prop where
  kept : Keeps program initial memory
  relation : AllocationStateRelation dispatcherIds (globals program) allocation state memory
  counts : CountsReady 0 allocation state memory
  warm : (OnceStatics.mk [(read.name, read.slot, read.cell)] fun _ => .heap address).Warm
    program.input (globals program) allocation memory

/-- Lift one concrete initializer run through the runtime publication protocol. -/
theorem runOfCall {runtime : Concrete.Runtime.Interface} {read : input.ObjectColdRead}
    {state final : CertiLean.Runtime.State} {address : SourceAddress}
    (permissions : Writable program read.slot read.cell initial)
    (mark : CertiLean.Runtime.MarkPersistent (.heap address) state final)
    (call : let model := clightModel program runtime
      ∀ (caller : Clight.Function) (locals : ClightSemantics.LocalEnvironment model)
          (temps : ClightSemantics.TempEnvironment model)
          (k : ClightSemantics.Continuation model) (dst : Clight.Ident),
        ∃ target later next traces,
          ClightSemantics.Steps model (Clight1FunctionEntry program runtime)
            (.calling (.internal read.initFunction) [] (.call (some dst) caller locals temps k) memory)
            traces (.executing caller .skip k locals (temps.set dst target) later) ∧
          Keeps program initial later ∧
          MarkState dispatcherIds (globals program) next 0 state later ∧
          next.ValueRelation (.heap address) target)
    {post : Memory.State → Prop}
    (after : ∀ next released, Ready program read initial next final address released →
      post released) :
    Run program runtime read memory post := by
  intro caller locals temps k dst
  obtain ⟨target, later, next, traces, steps, kept, h, related⟩ := call caller locals temps k dst
  obtain ⟨slot, cell, hs, hc, distinct, ws, wc, wl⟩ := permissions
  have rs : globals program slot := ⟨_, hs⟩
  have rc : globals program cell := ⟨_, hc⟩
  obtain ⟨stored, walked, published, released, store, walk, publish, release, loaded, ready, warm⟩ :=
    h.publish read.name related trivial (fun id _ found => ⟨id, found⟩) hs hc distinct
      (by rw [(kept _ rs).2]; exact ws) (by rw [(kept _ rc).2]; exact wc)
      (by rw [(kept _ rc).2]; exact wl) mark
  refine ⟨target, later, traces, released, steps, ⟨slot, cell, stored, walked, published,
    hs, hc, store, walk, publish, release, loaded⟩, after next released
      ⟨?_, ready.relation, ready.counts, warm⟩⟩
  intro b rb
  obtain ⟨valid, access⟩ := kept b rb
  constructor
  · unfold Memory.State.validBlock
    rw [ready.relation.targetNext_eq, ← h.relation.targetNext_eq]
    exact valid
  · obtain ⟨id, symbol⟩ := rb
    intro c i
    rw [Memory.State.validAccess_store release, Memory.State.validAccess_store publish,
      ← (walk.markPersistentMemory.agreesAt symbol).validAccess, Memory.State.validAccess_store store, access]

/-- A counted initializer certificate with a table of already published cells. -/
def ModuleClaim (init : Input) (members : List Input) (table : List (Name × Expr × Clight.Ident × Clight.Ident))
    (pointers : List (Name × Clight.Ident) := []) : Prop :=
  ∀ value : Name → SourceValue,
    (∀ entry ∈ table, GeneratedValueType (value entry.1) entry.2.1) →
    WarmModuleCountedRefinesAt
      (TablesWarm members init.program.input pointers table value)
      init.program (dispatcher init.program) dispatcherIds
      (GlobalInfo.ofDecls (members.map Input.declaration))
      (tablesStored pointers table value) (members.map Input.declaration)
      init.function init.declaration init.code

/-- Use the preceding publication to run a counted initializer. Only the counted objects
need to be constructors. The persistent array can be shared by arbitrarily many fields. -/
theorem runNext (read : input.ObjectColdRead) (init : Input) (members : List Input)
    (table : List (Name × Expr × Clight.Ident × Clight.Ident))
    (same : init.program = input.program) (function : init.function = read.initFunction)
    (empty : init.declaration.params.toList = []) (noArgs : init.function.parameters = [])
    (cells : OnceStatics.cellsDefinedCheck input.evaluation.lowered.definitions
      [(read.name, read.slot, read.cell)] (fun _ => .int64) = true)
    (value : Name → SourceValue)
    (typed : ∀ entry ∈ table, GeneratedValueType (value entry.1) entry.2.1)
    (claim : ModuleClaim init members table)
    {before state final : CertiLean.Runtime.State} {address : SourceAddress}
    (kept : Keeps input.program initial memory)
    (relation : AllocationStateRelation dispatcherIds (globals input.program)
      allocation before memory)
    (counts : CountsReady 0 allocation before memory)
    (warm : (OnceStatics.mk (table.map fun e => (e.1, e.2.2)) value).Warm
      input.program.input (globals input.program) allocation memory)
    (exec : let P := members.map Input.declaration
      let stored := tablesStored [] table value
      ∃ last, Exec (CertiLean.Runtime.model
        ((Source.Model.prims.withWarmCells stored).closeCallsAt (GlobalInfo.ofDecls P) P))
        .empty (Source.Model.enter before) init.code (.returned (.heap address) last) ∧
        Source.Model.leave before last = state)
    (kinds : ∀ a o, state.heap a = some o → o.header.references ≠ .uncounted →
      ∃ fields us bytes, o.payload = .constructor fields us bytes)
    (mark : CertiLean.Runtime.MarkPersistent (.heap address) state final)
    (initialized : Global.initialMemory input.program.input = some initial)
    {post : Memory.State → Prop}
    (after : ∀ next released, Ready input.program read initial next final address released →
      post released) : Run input.program (dispatcher input.program) read memory post := by
  refine runOfCall (TaggedPublication.writable read initialized cells) mark ?_ after
  intro model caller locals temps k dst
  obtain ⟨last, run, restored⟩ := exec
  unfold ModuleClaim at claim
  rw [same] at claim
  obtain ⟨target, later, next, traces, steps, _, frame, relation, counts, _, related, _⟩ :=
    claim value typed
      [] before (Source.Model.enter before) (.heap address) last
      (by rw [empty]; exact .nil) (by rw [empty]; rfl) run
      (globals input.program) allocation memory [] caller locals temps k dst
      ⟨fun _ _ _ h => False.elim (List.not_mem_nil h), warm⟩
      relation counts trivial (fun b h => (kept b h).1)
      .nil (by rw [noArgs]; exact .nil)
  rw [restored] at relation counts
  rw [function] at steps
  exact ⟨target, later, next, traces, steps, kept.call frame,
    MarkState.of_constructors relation counts kinds, related⟩

/-- A checked reader can now use the published memory with no remaining table obligations. -/
def ReaderClaim (input : Input) (read : input.ObjectColdRead) : Prop :=
  ∀ value : Name → SourceValue,
    (∀ entry ∈ [read.entry], GeneratedValueType (value entry.1) entry.2.1) →
      OnceCallRefines input.program ⟨[(read.name, read.slot, read.cell)], value⟩
        input.function input.declaration input.code

/-- The reader `input` runs after a publication: for some block allocation, `OnceRunsAt` holds for its function,
declaration and code, with the single cell of `read` holding the address `address`, at the source state `state` and
the memory `memory`. -/
def Reader (input : Input) (read : input.ObjectColdRead)
    (state : CertiLean.Runtime.State) (address : SourceAddress) (memory : Memory.State) : Prop :=
  ∃ next, OnceRunsAt input.program
    ⟨[(read.name, read.slot, read.cell)], fun _ => .heap address⟩
    input.function input.declaration input.code (globals input.program) next state memory

/-- If the type of the declaration of `read` lowers to `lean_object*` and `ReaderClaim input read` holds, then the
facts `Ready` left by a publication at `address` give `Reader input read state address memory`. -/
theorem readerOfReady {read : input.ObjectColdRead}
    {state : CertiLean.Runtime.State} {address : SourceAddress}
    (typed : Direct.ofImpureType read.declaration.type = .ok .leanObjectPointer)
    (claim : ReaderClaim input read)
    (ready : Ready input.program read initial allocation state address memory) :
    Reader input read state address memory := by
  have claim' := claim (fun _ => .heap address) (by
    intro e h; obtain rfl := List.mem_singleton.mp h; exact .heap _ _ typed)
  exact ⟨allocation, claim'.atWarm ready.relation (fun b h => (ready.kept b h).1) ready.warm⟩

end CertiLean.EndToEnd.Closing.Publication

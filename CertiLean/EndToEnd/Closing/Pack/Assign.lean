/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Pack.Publication
public import CertiLean.Program.InitMem.Preserved

/-! # Globals that the module initializer assigns

The module initializer sets the global of a constant with no parameter by
`X = _init_X(); lean_mark_persistent(X);`. `TableInputs.assign` runs these steps for every such
global of every program: the call of a certified initializer in its caller world, the store of
its result into the global and the mark walk from it. Afterwards the global is placed
(`StaticValues.Placed`) at a persistent object, and every other reserved global is unchanged. The
initializer builds one fresh object (`Single`) or returns an earlier one (`Same`).
-/

@[expose] public section

namespace CertiLean.EndToEnd.Closing.Pack

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall CertiLean.Source.Ownership.Invariant

/-- The kernel's check that `definitions` declare `id` as an 8-byte variable that is neither
read-only nor volatile, as the emitter declares the global of an object. -/
def globalDefinedCheck (definitions : List (Clight.Ident × Clight.GlobDef)) (id : Clight.Ident) :
    Bool :=
  match definitions.lookup id with
  | some (.variable v) =>
    decide (Global.initDataListSize v.initializers = 8) && !v.readonly && !v.volatile
  | _ => false

/-- A global that passes `globalDefinedCheck` is writable in the initial memory. -/
theorem writable_of_globalDefinedCheck {input : Input} {id : Clight.Ident} {initial : Memory.State}
    (initialized : Global.initialMemory input.program.input = some initial)
    (checked : globalDefinedCheck input.evaluation.lowered.definitions id = true) :
    ∃ b, (Global.ofProgram input.program.input).findSymbol id = some b ∧
      initial.validAccess .int64 b 0 .writable = true := by
  unfold globalDefinedCheck at checked
  split at checked
  · rename_i v found
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    obtain ⟨⟨size, readonly⟩, volatile⟩ := checked
    obtain ⟨b, symbol, -, access⟩ := Global.initialMemory_validAccess_writable _ initial id v .int64
      size rfl readonly volatile input.programCertificate.definitionNamesNodup
      (input.lowered_mem found (.inl (Global.isFinal_of_initDataListSize (by omega)))) initialized
    exact ⟨b, symbol, access⟩
  · contradiction

/-- A Clight call of `function`, followed by the store of its result into the global `id`, the
mark walk from it, and a load of the global. -/
def AssignRun (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (id : Clight.Ident) (memory : Memory.State)
    (post : Memory.State → Prop) : Prop :=
  let model := clightModel program runtime
  ∀ (caller : Clight.Function) (locals : ClightSemantics.LocalEnvironment model)
      (temps : ClightSemantics.TempEnvironment model)
      (k : ClightSemantics.Continuation model) (dst : Clight.Ident),
    ∃ target later traces marked,
      ClightSemantics.Steps model (Clight1FunctionEntry program runtime)
        (.calling (.internal function) [] (.call (some dst) caller locals temps k) memory)
        traces (.executing caller .skip k locals (temps.set dst target) later) ∧
      (∃ b stored, (Global.ofProgram program.input).findSymbol id = some b ∧
        later.store .int64 b 0 target = some stored ∧
        MarkPersistentMemoryRun program.input [target] stored [] marked ∧
        marked.load .int64 b 0 = some target) ∧ post marked

/-- The initializer allocates nothing: at tables of heap addresses it returns an earlier
object. -/
def Same (init : Input) (members : List Input) (pointers : Pointers) (table : Cells) : Prop :=
  ∀ (addr : Name → SourceAddress) (s : CertiLean.Runtime.State),
    (compute init members pointers table (fun n => .heap (addr n)) s).map (fun out => out.1.next) = some s.next

/-- A graph without a fresh object is persistent. -/
theorem Graph.allOfSame {base : Nat} {s : CertiLean.Runtime.State} (g : Graph base s)
    (size : s.next = base) : ∀ a o, s.heap a = some o → o.header.references = .uncounted := by
  intro a o found
  apply Classical.byContradiction
  intro nz
  obtain ⟨_, _, _, _, lower, _⟩ := g.fields a o found nz
  exact absurd (Nat.lt_of_lt_of_le (g.below a o found) (size ▸ lower)) (Nat.lt_irrefl _)

/-- What the assignment of the global `(name, id)` leaves to the next initializer. -/
def Assigned (program : CheckedProgram) (name : Name) (id : Clight.Ident)
    (reserved : Block → Prop) (initial memory : Memory.State) (allocation : BlockAllocation)
    (state : CertiLean.Runtime.State) (marked : Memory.State) : Prop :=
  ∃ next final address,
    AllocationStateRelation dispatcherIds reserved next final marked ∧
    CountsReady 0 next final marked ∧
    final.Persistent (.heap address) ∧
    Transition program reserved id id initial memory marked allocation next state final ∧
    (StaticValues.mk [(name, id)] fun _ => .heap address).Placed program.input reserved next
      marked ∧
    (∀ a o, final.heap a = some o → o.header.references = .uncounted) ∧
    ∀ b, reserved b → marked.validBlock b

/-- What the kernel checks of the initializer `init` of the global `id`, at its members and its
tables of static pointers and cells. -/
structure Assigns (init : Input) (members : List Input) (pointers : Pointers) (table : Cells)
    (id : Clight.Ident) : Prop where
  noParams : init.declaration.params.toList = []
  noArgs : init.function.parameters = []
  defined : globalDefinedCheck init.evaluation.lowered.definitions id = true
  shape : Single init members pointers table ∨ Same init members pointers table
  certified : Publication.ModuleClaim init members table pointers

/-- **The assignment of a global, for every program and every initializer that passes `Assigns`.**
From a caller world where the statics of the initializer are placed and its cells are warm, the
call, the store and the mark walk that the module initializer performs run and leave the global
placed at a persistent object. This is not a run of the emitted `initialize_` function: nothing here
says that it assigns this global from this initializer, or when. -/
theorem TableInputs.assign {init : Input} {members : List Input} {pointers : Pointers}
    {table : Cells} {addr : Name → SourceAddress} {reserved : Block → Prop}
    {allocation : BlockAllocation} {before : CertiLean.Runtime.State}
    {initial memory : Memory.State} {id : Clight.Ident} (name : Name)
    (stage : Assigns init members pointers table id)
    (inputs : TableInputs init.program members pointers table (fun n => .heap (addr n)) reserved
      allocation before memory)
    (initialized : Global.initialMemory init.program.input = some initial)
    (kept : Access init.program reserved initial memory)
    (slot : ∀ b, (Global.ofProgram init.program.input).findSymbol id = some b → reserved b) :
    AssignRun init.program (dispatcher init.program) init.function id memory
      (Assigned init.program name id reserved initial memory allocation before) := by
  obtain ⟨empty, noArgs, defined, shape, moduleProof⟩ := stage
  have exec : (compute init members pointers table (fun n => .heap (addr n)) before).isSome =
      true := by
    cases found : compute init members pointers table (fun n => .heap (addr n)) before with
    | some => rfl
    | none =>
      rcases shape with shape | shape
      · have eq := shape (fun n => .heap (addr n)) before
        rw [found] at eq
        contradiction
      · have eq := shape addr before
        rw [found] at eq
        contradiction
  obtain ⟨last, address, final, computed, run, graph, mark, saved, call⟩ :=
    inputs.call empty noArgs exec moduleProof kept.valid
  obtain ⟨b, symbol, access⟩ := writable_of_globalDefinedCheck initialized defined
  have rb := slot b symbol
  intro caller locals temps k dst
  obtain ⟨target, later, next, traces, steps, ext, frame, start, related, _, fresh⟩ :=
    call caller locals temps k dst
  obtain ⟨stored, store⟩ := later.store_exists_of_validAccess .int64 b 0 target
    (by rw [← (frame.agrees _ rb).validAccess, kept.permissions b rb ⟨_, symbol⟩]; exact access)
  obtain ⟨marked, walk, ready, frontier, _⟩ := start.coldWalkOffGlobals related fresh rb store mark
  have load : marked.load .int64 b 0 = some target := by
    rw [← (walk.markPersistentMemory.agreesAt symbol).load .int64 0,
      Memory.State.load_store_same store,
      OnceStatics.decode_encode_int64_of_object related.representation trivial]
    rfl
  have persistent := CertiLean.Runtime.MarkPersistent.persistent mark
  refine ⟨target, later, traces, marked, steps, ⟨b, stored, symbol, store, walk, load⟩,
    next, final, address, ready.relation, ready.counts, persistent,
    ((Effect.store (.inl rfl) store).trans (Effect.mark walk)).transition symbol symbol kept ext
      frame (fun a o h => markKeeps mark (saved a o h) (inputs.2.2.2.1 a o h))
      (steps.preservesReadOnlyBlocks (dispatcher_preservesReadOnlyBlocks init.program)),
    ?_, ?_, ?_⟩
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨b, target, symbol, rb, trivial, load, related⟩
  · rcases shape with shape | shape
    · have eq := shape (fun n => .heap (addr n)) before
      rw [computed] at eq
      obtain ⟨size, same⟩ := Prod.mk.inj (Option.some.inj eq)
      change address = before.next at same
      subst address
      exact (graph.mark mark).allOfSingle ((markNext mark).trans size) persistent
    · have eq := shape addr before
      rw [computed] at eq
      exact (graph.mark mark).allOfSame ((markNext mark).trans (Option.some.inj eq))
  · intro c rc
    unfold Memory.State.validBlock
    rw [frontier]
    exact frame.validBlock (inputs.1 c rc)

end CertiLean.EndToEnd.Closing.Pack

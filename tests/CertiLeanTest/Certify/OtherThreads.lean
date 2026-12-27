/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Axioms

/-!
# Runs beside another thread

A claim about a function that reads a reference or waits for a task holds for every interleaving of its steps with
those of other threads (`Source.Model.Beside`). This module has runs in which another thread acts, and applies the
claims to them. No premise is left.

* `latest` reads a reference. The caller has one with the value 5, and another thread has it too. The C function
  returns 5, and from the same memory it also returns 7, which the other thread writes during the call
  (`latest_runs`). The calling thread alone reads 5 (`latest_alone`).
* `awaited` waits for a task that still runs. The calling thread alone has no step (`awaited_alone`). The other thread
  gives the task the value 7, and the C function returns it (`awaited_runs`).
-/

namespace CertiLeanTest.Certify.OtherThreads

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EndToEnd CertiLean.EmitC
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.Runtime (State HeapObject SpecialTag TaskState allObjectValues)
open CertiLean.Source.Model (CallFamily CellKind Change ForeignAnswers RefOp WaitOp)

/-- Reads the reference. -/
def latest (r : IO.Ref Nat) : BaseIO Nat := r.get

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean latest

/-- Waits for the value of the task. -/
def awaited (t : Task Nat) : BaseIO Nat := IO.wait t

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean awaited

/-- The source primitives of a claim, beside the other threads of `gives`. -/
noncomputable abbrev model (gives : ForeignAnswers) (input : Closing.Input) : CertiLean.Runtime.Primitives :=
  (Source.Model.prims.withTablesIf (.tables gives)).closeCalls (List.map Closing.Input.declaration [input])

/-- The C runtime of a claim at the world `entry` and the heap `entryHeap` of the caller, beside the same threads. -/
noncomputable abbrev runtime (program : CheckedProgram) (gives : ForeignAnswers) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) : Concrete.Runtime.Interface :=
  contractArrayRuntimeOver
    (externBase (.tables gives) (routeBase program) (MpzGhost.withMalloc entry entryHeap).headed)
    (MpzGhost.withMalloc entry entryHeap).headed

/-- The initial memory of a program is held. The heap of the source has no object. -/
theorem started (input : Closing.Input) (codes : Name → Value) :
    ∃ allocation state memory, HeapHeld .all codes True (fun _ => False) allocation state memory := by
  obtain ⟨initial, begun, address, first, objects, world⟩ := input.emptyInitialWorld
  have start : StaticStart input.program (fun _ => False) first
      (GroundStatics.initialSourceOf first.sourceNext objects) initial :=
    ⟨[], [], [], address, objects, begun, world, fun _ => False.elim, rfl⟩
  exact ⟨_, _, _, start.heapHeld (need := .all) (code := codes) (strings := True)⟩

/-- **A run of the body of a certified function with one object gives a call of its C function**, from every held
memory with this object, and the call returns the number of the run. -/
theorem returns {need : RouteNeeds} {codes : Name → Value} {program : CheckedProgram}
    {interface : BlockAllocation → CertiLean.Runtime.Heap → Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} (runs : BuiltRuns need codes (fun _ _ _ => True) program interface primitives function
      declaration code)
    (signature : treeParameters declaration.params.toList (function.parameters.map Prod.snd) = true)
    (arity : 2 = declaration.params.toList.length) {allocation : BlockAllocation} {state : State}
    {memory : Memory.State} {a : CertiLean.Runtime.Address} {o : HeapObject} {n : Nat}
    (present : nonvoidEntries declaration.params.toList [CertiLean.Runtime.Value.heap a, .tagged 0] = [.heap a])
    (held : HeapHeld .all codes True (fun _ => False) allocation state memory) (found : state.heap a = some o)
    (run : ∃ entryState bodyState,
      bindParams (CertiLean.Runtime.model primitives) declaration.params.toList [.heap a, .tagged 0]
          (Source.Model.enter state) = some entryState ∧
      Exec (CertiLean.Runtime.model primitives) .empty entryState code (.returned (.tagged n) bodyState))
    (caller : Clight.Function) (locals) (temps) (continuation) (temporary) : ∃ finalMemory traces,
      ClightSemantics.Steps (clightModel program (interface allocation state.heap))
        (Clight1FunctionEntry program (interface allocation state.heap))
        (.calling (.internal function) [.pointer (allocation.embedding a) Offset.zero]
          (.call (some temporary) caller locals temps continuation) memory)
        traces
        (.executing caller .skip continuation locals (temps.set temporary (.long (taggedWord n)))
          finalMemory) := by
  obtain ⟨entryState, bodyState, entered, execution⟩ := run
  obtain ⟨typed, targets, related, casts⟩ := treeArguments (program := program) (memory := memory)
    (runtime := interface allocation state.heap) (args := [.heap a, .tagged 0]) signature arity (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact ⟨trivial, _, held.pointer found⟩
      · exact ⟨trivial, _, .tagged 0 (by decide), trivial⟩)
  obtain ⟨word, finalMemory, _, traces, steps, -, -, -, -, value, -⟩ :=
    runs _ _ _ _ _ typed entered execution _ _ _ _ ⟨held.of_all, trivial⟩ related casts caller locals temps
      continuation temporary
  obtain ⟨rfl⟩ : word = .long (taggedWord n) := by
    obtain ⟨representation, -⟩ := value
    cases representation
    rfl
  rw [present] at related
  obtain ⟨rfl⟩ : targets = [.pointer (allocation.embedding a) Offset.zero] := by
    cases related with
    | cons head tail =>
      cases tail
      rw [(EmbeddedValueRelation.heap_iff.mp head).2]
  exact ⟨finalMemory, traces, steps⟩

/-! ## A reference that another thread writes -/

/-- The reference of the run, with a count that threads share. -/
abbrev shared (n : Nat) : HeapObject := ⟨⟨.multiThreaded 2, SpecialTag.ref.encode, 0⟩, .ref (some (.tagged n))⟩

/-- **What can happen at the call**: the caller is alone, or the other thread writes 7 to the reference at `a` before the
caller reads it. -/
def writer (a : CertiLean.Runtime.Address) : ForeignAnswers :=
  { ForeignAnswers.none with
    others := fun function x => function = "lean_st_ref_get" ∧
      (x.Alone ∨ x.before = [.write a (some (.tagged 7))] ∧ x.after = []) }

/-- The calling thread alone reads the value that the reference has. -/
theorem latest_alone {state later : State} {a : CertiLean.Runtime.Address} {σ α w v : SourceValue} {n : Nat}
    (found : state.heap a = some (shared n)) (step : RefOp.Step .get [σ, α, .heap a, w] state later v) :
    v = .tagged n := by
  obtain ⟨_, _, _, _, o, _, args, there, -, payload, -⟩ := step
  cases args
  cases Option.some.inj (found.symm.trans there)
  cases payload
  rfl

/-- `ST.Ref.get` reads 5, or 7 after the other thread wrote it. -/
theorem reads {state : State} {a : CertiLean.Runtime.Address} (found : state.heap a = some (shared 5)) {n : Nat}
    (either : n = 5 ∨ n = 7) :
    ∃ later, (CertiLean.Runtime.model (model (writer a) latest.certified.input)).call ``ST.Prim.Ref.get
      [.tagged 0, .tagged 0, .heap a, .tagged 0] state later (.tagged n) := by
  have own {s : State} {n : Nat} (found : s.heap a = some (shared n)) :
      ∃ later, RefOp.Step .get [.tagged 0, .tagged 0, .heap a, .tagged 0] s later (.tagged n) :=
    ⟨_, _, _, _, _, _, 2, rfl, found, rfl, rfl, .taggedChecked _ _ _⟩
  rcases either with rfl | rfl
  · obtain ⟨later, own⟩ := own found
    exact ⟨later, Source.closedCall_prim (.inr ⟨.fixed .refs, .get, rfl,
      CallFamily.Step.of_own (kind := .fixed .refs) (op := RefOp.get) (fun _ alone => ⟨rfl, .inl alone⟩) own⟩)⟩
  · obtain ⟨later, own⟩ := own (s := state.replaceObject a (shared 7)) (CertiLean.Runtime.Heap.insert_self ..)
    exact ⟨later, Source.closedCall_prim (.inr ⟨.fixed .refs, .get, rfl,
      ⟨_, [.write a (some (.tagged 7))], [], _, _, _, _, _⟩, ⟨rfl, .inr ⟨rfl, rfl⟩⟩,
      ⟨.cons (.write found rfl rfl fun _ same => by
        cases same
        exact (by decide : 7 < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)) .nil, own, .nil⟩,
      rfl, rfl, rfl, rfl⟩)⟩

/-- **Another thread writes the reference while the C function runs, and the function returns what it wrote.**
From the initial memory of the program a caller makes a reference with the value 5 and shares it. From this
memory the C function of `latest` returns to every caller with 5, and also with 7. -/
theorem latest_runs (codes : Name → Value) :
    ∃ (state : State) (a : CertiLean.Runtime.Address) (allocation : BlockAllocation) (memory : Memory.State),
      state.heap a = some (shared 5) ∧ HeapHeld .all codes True (fun _ => False) allocation state memory ∧
      ∀ n, n = 5 ∨ n = 7 → ∀ caller locals temps continuation temporary, ∃ finalMemory traces,
        ClightSemantics.Steps
          (clightModel latest.certified.program
            (runtime latest.certified.program (writer a) allocation state.heap))
          (Clight1FunctionEntry latest.certified.program
            (runtime latest.certified.program (writer a) allocation state.heap))
          (.calling (.internal latest.certified.function) [.pointer (allocation.embedding a) Offset.zero]
            (.call (some temporary) caller locals temps continuation) memory)
          traces
          (.executing caller .skip continuation locals (temps.set temporary (.long (taggedWord n)))
            finalMemory) := by
  obtain ⟨first, begun, initial, held⟩ := started latest.certified.input codes
  -- The reference with the value 5, then a count of two threads.
  obtain ⟨memory, -, held⟩ := held.exists_cell (object := CellKind.object .ref (.tagged 5))
    (CellKind.valid .ref trivial) rfl (children := [.tagged 5]) rfl
    (by simp [allObjectValues, CertiLean.Runtime.Value.IsObject])
    (List.forall_mem_singleton.mpr ⟨_, .tagged 5 (by decide), trivial⟩)
  have new := CertiLean.Runtime.Heap.insert_self begun.heap begun.next (CellKind.object .ref (.tagged 5))
  obtain ⟨memory, store⟩ := memory.store_exists_of_validAccess .int32 (first.extend.embedding begun.next) 0
    (.int (-2 : Int32).toUInt32) ((held.objects _ _ new).counts.2.2 nofun)
  have held := held.recount new (.inr ⟨1, rfl⟩) (references := .multiThreaded 2) (rc := -2)
    ⟨by decide, by decide, by decide⟩ (show 2 + 0 < 0x60000000 by decide) store
  generalize placed : CertiLean.Runtime.State.replaceObject _ _ _ = state at held
  have found : state.heap begun.next = some (shared 5) := placed ▸ CertiLean.Runtime.Heap.insert_self ..
  refine ⟨state, begun.next, first.extend, memory, found, held, fun n either => ?_⟩
  exact returns (latest.certified.refines_built (writer _) _ (.base (fun _ => rfl) _) codes) rfl rfl rfl held found
    ((reads (state := _) (by exact found) either).elim fun _ call =>
      ⟨_, _, rfl, .letStep (.fullApply (.cons .erased (.cons .erased (.cons (.fvar rfl) (.cons .erased .nil)))) call)
        (.return rfl)⟩)

/-! ## A task that another thread finishes -/

/-- The task of the run, with a count that threads share. -/
abbrev task (state : TaskState) : HeapObject := opaqueObject (.multiThreaded 2) .task (.task state)

/-- **What happens at the call**: the other thread gives the task at `a` the value 7 while the caller waits. -/
def worker (a : CertiLean.Runtime.Address) : ForeignAnswers :=
  { ForeignAnswers.none with
    others := fun function x =>
      function = "lean_io_wait" ∧ x.before = [.finish a (.tagged 7)] ∧ x.after = [] }

/-- The calling thread alone has no step as long as the task runs. -/
theorem awaited_alone {state later : State} {a : CertiLean.Runtime.Address} {α w v : SourceValue}
    (found : state.heap a = some (task .running)) : ¬ WaitOp.Step .wait [α, .heap a, w] state later v := by
  rintro ⟨_, _, _, _, args, held, -⟩
  cases args
  cases Option.some.inj (found.symm.trans held.found)
  cases held.payload

/-- `Task.get` has the same blocking condition even though it takes no state token. -/
example {state later : State} {a : CertiLean.Runtime.Address} {α v : SourceValue}
    (found : state.heap a = some (task .running)) : ¬ WaitOp.Step .get [α, .heap a] state later v := by
  rintro ⟨_, _, _, args, held, leaves⟩
  cases args
  exact awaited_alone (α := α) (w := .tagged 0) (v := v) (later := later) found
    ⟨_, _, _, _, rfl, held, leaves⟩

/-- `IO.wait` returns 7 after the other thread gave it to the task. -/
theorem waits {state : State} {a : CertiLean.Runtime.Address} (found : state.heap a = some (task .running)) :
    ∃ later, (CertiLean.Runtime.model (model (worker a) awaited.certified.input)).call ``IO.wait
      [.tagged 0, .heap a, .tagged 0] state later (.tagged 7) := by
  have there := CertiLean.Runtime.Heap.insert_self state.heap a (task (.finished (.tagged 7)))
  obtain ⟨later, own⟩ : ∃ later, WaitOp.Step .wait [.tagged 0, .heap a, .tagged 0]
      (state.replaceObject a (task (.finished (.tagged 7)))) later (.tagged 7) :=
    ⟨_, _, _, _, _, rfl, ⟨there, ⟨2, rfl⟩, rfl⟩, trivial, _, .taggedChecked _ _ _,
      .inl (.tail (.nonfinal there rfl) (.refl _ _))⟩
  exact ⟨later, Source.closedCall_prim (.inr ⟨.fixed .waits, .wait, rfl,
    ⟨_, [.finish a (.tagged 7)], [], _, _, _, _, _⟩, ⟨rfl, rfl, rfl⟩,
    ⟨.cons (.finish found rfl rfl nofun
      (by decide : 7 < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64)) .nil, own, .nil⟩,
    rfl, rfl, rfl, rfl⟩)⟩

/-- **The C function waits for a task, another thread finishes it, and the function returns the value.** From the
initial memory of the program a caller has a task that runs, and shares it with the thread that runs it. From this
memory the C function of `awaited` returns to every caller with the value 7 of the other thread. -/
theorem awaited_runs (codes : Name → Value) :
    ∃ (state : State) (a : CertiLean.Runtime.Address) (allocation : BlockAllocation) (memory : Memory.State),
      state.heap a = some (task .running) ∧
      HeapHeld .all codes True (fun _ => False) allocation state memory ∧
      ∀ caller locals temps continuation temporary, ∃ finalMemory traces,
        ClightSemantics.Steps
          (clightModel awaited.certified.program
            (runtime awaited.certified.program (worker a) allocation state.heap))
          (Clight1FunctionEntry awaited.certified.program
            (runtime awaited.certified.program (worker a) allocation state.heap))
          (.calling (.internal awaited.certified.function) [.pointer (allocation.embedding a) Offset.zero]
            (.call (some temporary) caller locals temps continuation) memory)
          traces
          (.executing caller .skip continuation locals (temps.set temporary (.long (taggedWord 7)))
            finalMemory) := by
  obtain ⟨first, begun, initial, held⟩ := started awaited.certified.input codes
  -- The data of the task manager is a block that exists. The claims read only that the pointer is not null.
  obtain ⟨memory, -, held, -⟩ := held.exists_opaque (rc := .multiThreaded 2)
    (.pending (t := .running) trivial nofun initial.nextBlock)
    ⟨Nat.two_pos, (show 2 + 0 < 0x60000000 by decide)⟩
  have found := CertiLean.Runtime.Heap.insert_self begun.heap begun.next (task .running)
  refine ⟨_, begun.next, first.extend, memory, found, held, ?_⟩
  exact returns (awaited.certified.refines_built (worker _) _ (.base (fun _ => rfl) _) codes) rfl rfl rfl held found
    ((waits (state := _) (by exact found)).elim fun _ call =>
      ⟨_, _, rfl, .letStep (.fullApply (.cons .erased (.cons (.fvar rfl) (.cons .erased .nil))) call)
        (.return rfl)⟩)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms latest_alone latest_runs awaited_alone awaited_runs

end CertiLeanTest.Certify.OtherThreads

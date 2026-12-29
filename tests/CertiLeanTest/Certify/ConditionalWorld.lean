/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Built.CallbackGraphs
import CertiLeanTest.Certify.ClosureWorld
import CertiLeanTest.Certify.ModuleParts

/-!
# A closed world for a function whose first claim has a premise on callbacks

`List.findSome?` applies its first argument and takes the result apart. The claim that `certilean`
adds first assumes that the closures refine and that every application returns a constructor
(`ApplicationsReturnConstructors`). The claim over all worlds has neither premise. This module shows
one situation that it is about:

* `headOf` is a callback of this module, and `List.findSome?` has the C file of another Lean module;
* `exists_program`: a program contains both C files, has an initial memory and has one code map;
* `no_applied`: neither module partially applies a function, so the claim needs no other function;
* `world`, `world_closed`: in every such program the two functions are a closed world;
* `findSome_refines`: from every caller whose arguments reach only closures of these two functions
  (`names_iff`, `roots_iff`), the C function of `List.findSome?` refines.
* `findSome_graphs` constructs the C heap and proves the caller condition from the closure
  allocations in any argument graph. `search_graph` supplies the callback `headOf` and `[[]]`.
* `findSome_runs` proves the complete C execution of `List.findSome? headOf [[]]`. The callback
  returns `none` and the search ends at the empty list.
-/

namespace CertiLeanTest.Certify.ConditionalWorld

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Runtime
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws (Clight1FunctionEntry)
open CertiLean.CompCert.V318.Concrete.Runtime
open ModuleParts (need covers)

/-- The first element of a list. An exported function owns its parameters, so its closures call this
C function and no boxed version. -/
@[export certilean_test_conditional_head] def headOf (xs : List Nat) : Option Nat :=
  match xs with
  | [] => none
  | x :: _ => some x

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere headOf

#guard_msgs (substring := true, whitespace := lax, drop warning, all) in
certilean List.findSome?

/-- info: #assert_axioms: checked 8, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere List.findSome?

/-- `headOf` with the data of its claim. -/
noncomputable abbrev headIn : RouteFunction := headOf.certified.route_function

/-- `List.findSome?` with the data of its claim. -/
noncomputable abbrev findSomeIn : RouteFunction := List.findSome?.certified.worlds.route_function

/-- The C file of `headOf`. -/
noncomputable abbrev ownFile : Clight.ProgramInput := headOf.certified.input.file

/-- The C file of `List.findSome?`. -/
noncomputable abbrev listFile : Clight.ProgramInput := List.findSome?.certified.worlds.input.file

/-- **The claim of `List.findSome?` over all worlds.** -/
example :
    findSomeIn.RefinesOverWorlds listFile
      ({ drops := true, closures := true, tags := true, scalars := false, arrays := false } :
        RouteNeeds) :=
  List.findSome?.certified.worlds.refines_over_worlds

/-- **A program contains both C files**, has an initial memory and has one code map. -/
theorem exists_program :
    ∃ program : CheckedProgram,
      (program.input.Contains listFile ∧ program.input.Contains ownFile) ∧
        (∃ memory, Global.initialMemory program.input = some memory) ∧
          ∃ codes, CodePointers program findSomeIn.context codes ∧
            CodePointers program headIn.context codes := by
  obtain ⟨program, contains, starts, codes, named⟩ :=
    Closing.Input.exists_program [List.findSome?.certified.worlds.input, headOf.certified.input]
      (List.cons_ne_nil _ _)
      (List.forall_mem_cons.mpr ⟨by kernel_rfl, List.forall_mem_singleton.mpr (by kernel_rfl)⟩)
      (List.pairwise_pair.mpr (by decide +kernel))
  exact ⟨program,
    ⟨contains _ List.mem_cons_self, contains _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
    starts, codes, named _ List.mem_cons_self,
    named _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The functions of the world. -/
inductive Member : RouteFunction → Prop
  | findSome : Member findSomeIn
  | headOf : Member headIn

/-- **Neither module partially applies a function.** -/
theorem no_applied {f : RouteFunction} (member : Member f) : modulePaps f.P = [] := by
  cases member <;> decide +kernel

/-- Neither function has closed terms, and no other thread stores a value while one runs. -/
theorem not_found {f : RouteFunction} (member : Member f) {value : SourceValue} :
    ¬ f.Finds value := by
  rintro (⟨_, stored⟩ | others)
  · cases member <;> cases stored
  · cases member <;> exact Source.Model.ForeignAnswers.not_stores id others

section World

variable {program : CheckedProgram} (list : program.input.Contains listFile)
  (own : program.input.Contains ownFile)
  (starts : ∃ memory, Global.initialMemory program.input = some memory)
  (gives : Source.Model.ForeignAnswers)

/-- Neither function calls a table of standard externs. -/
theorem no_tables {f : RouteFunction} (member : Member f) : f.externs.on ≠ true := by
  cases member <;> exact Bool.false_ne_true

/-- The world of the two functions in a program that contains both C files, for any answers of
foreign calls. -/
noncomputable def world : HeaderWorld need program (headerRouteBase (.tables gives) program) :=
  World.ofFiles starts (.base (fun _ => rfl) program) rfl Member
    (fun _ member on => absurd on (no_tables member)) fun
    | _, .findSome => ⟨_, _, List.findSome?.certified.worlds.certified_in, list.upToLocals, covers⟩
    | _, .headOf => ⟨_, _, headOf.certified.certified_in, own.upToLocals, covers⟩

/-- **The world is closed**, because its modules partially apply no function. -/
theorem world_closed : (world list own starts gives).Closed := by
  intro _ member name applied
  rw [no_applied member] at applied
  cases applied

/-- The names of the functions of the world. -/
theorem names_iff {name : Name} :
    (world list own starts gives).Names name ↔ name = ``List.findSome? ∨ name = ``headOf := by
  constructor
  · rintro ⟨_, member, rfl⟩
    cases member with
    | findSome => exact .inl rfl
    | headOf => exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, .findSome, rfl⟩
    · exact ⟨_, .headOf, rfl⟩

/-- A call of `List.findSome?` starts from its arguments alone. -/
theorem roots_iff {arguments : List SourceValue} {value : SourceValue} :
    (world list own starts gives).Roots findSomeIn arguments value ↔ value ∈ arguments := by
  constructor
  · rintro (given | found | ⟨_, member, found⟩)
    · exact given
    · exact (not_found .findSome found).elim
    · exact (not_found member found).elim
  · exact .inl

/-- **`List.findSome?` refines from every caller whose arguments reach only closures of `headOf` and
of `List.findSome?`** (`names_iff`, `roots_iff`), with any arguments captured before: its claim over
all worlds at this world, at every nesting depth, for any behavior `foreign` of all other functions
and any answers `gives` of foreign calls. The only premises are the containment of the two C files, the
initial memory of the program and its code pointers. There is none on what a callback returns. -/
theorem findSome_refines {codes : Name → Concrete.Value}
    (listCodes : CodePointers program findSomeIn.context codes)
    (ownCodes : CodePointers program headIn.context codes) {foreign : Nat → SourceCalls}
    (apart :
      ∀ depth ⦃name arguments state later result⦄,
        foreign depth name arguments state later result → ¬ (world list own starts gives).Names name)
    (depth : Nat) :
    RouteWarmModuleCallRefinesFrom
      (fun arguments state =>
        state.ClosuresOf ((world list own starts gives).Roots findSomeIn arguments)
          (world list own starts gives).Names)
      codes findSomeIn.globals need
      (nestedRouteBase program (headerRouteBase (.tables gives) program) (depth + 1))
      (findSomeIn.primitives.withApplyClosure
        (MatchedApplyClosure
          (gradedCalls findSomeIn.primitives findSomeIn.globals findSomeIn.P findSomeIn.built
            ((world list own starts gives).callsWith foreign) depth)))
      (fun _ _ _ => True) program ClosureWorld.projectionIds findSomeIn.P findSomeIn.function
      findSomeIn.declaration findSomeIn.code := by
  have tables : ∀ {f : RouteFunction}, Member f → ∀ {reserved allocation memory},
      f.Tables program reserved allocation memory := by
    intro _ member _ _ _
    cases member <;> exact ⟨fun _ _ => nofun, nofun⟩
  refine List.findSome?.certified.worlds.refines_over_worlds.refines list.upToLocals starts
    (.base (fun on => absurd on (no_tables .findSome)) program) covers (world list own starts gives)
    (world_closed list own starts gives) (world_closed list own starts gives .findSome) codes ?_ listCodes _
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => tables .findSome) (fun _ _ _ _ _ member => tables member) foreign apart depth
  intro _ member
  cases member with
  | findSome => exact listCodes
  | headOf => exact ownCodes

end World

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms exists_program world_closed findSome_refines

/-! ## Caller graphs -/

/-- The two existing certificates supply a closed world and a common code map.
For every argument graph there is a single placement for all typed terminating calls of
`List.findSome?` and `headOf` at every callback depth. -/
theorem findSome_graphs (gives : Source.Model.ForeignAnswers) :
    ∃ (program : CheckedProgram) (initial : Concrete.Memory.State) (codes : Name → Concrete.Value)
        (w : HeaderWorld need program (headerRouteBase (.tables gives) program)),
      program.input.Contains listFile ∧ program.input.Contains ownFile ∧
      Concrete.Global.initialMemory program.input = some initial ∧
      w.functions = Member ∧ w.Closed ∧ w.Named codes ∧
      ∀ state, CallerGraph w.Names codes state → ∀ digits : DigitTable,
        ∃ allocation memory, allocation.digits = digits ∧
          Concrete.Memory.State.PreservesReservedBlocks initial.validBlock initial memory ∧
          HeapHeld .all codes True initial.validBlock allocation state memory ∧
          w.ReturnsAt initial.validBlock allocation state memory ∧
          w.GraphRuns initial.validBlock allocation state memory := by
  obtain ⟨program, ⟨list, own⟩, starts, codes, listCodes, ownCodes⟩ := exists_program
  obtain ⟨initial, begun⟩ := id starts
  let w := world list own starts gives
  have closed : w.Closed := world_closed list own starts gives
  have named : w.Named codes := by
    intro _ member
    cases member with
    | findSome => exact listCodes
    | headOf => exact ownCodes
  have empty : ∀ ⦃f⦄, w.functions f → f.NoTables := by
    intro _ member
    cases member <;> exact ⟨rfl, rfl⟩
  refine ⟨program, initial, codes, w, list, own, begun, rfl, closed, named, ?_⟩
  intro state graph digits
  obtain ⟨a, m, same, kept, held, returns⟩ := World.onGraphs closed named empty graph initial digits
  exact ⟨a, m, same, kept, held, returns, returns.runs named held⟩

/-- The callback `headOf` at address 0, followed by the singleton list `[[]]` at 1. -/
abbrev searchHeap : CertiLean.Runtime.State :=
  ((CertiLean.Runtime.State.empty.allocateClosure ``headOf 1 []).1.allocate
    (ClosureWorld.cell (.tagged 0) (.tagged 0))).1

/-- A nonempty input with an actual closure. The caller need not provide a code pointer. -/
theorem search_graph {program : CheckedProgram} {base : MpzGhost → Interface}
    {w : HeaderWorld need program base} {codes : Name → Concrete.Value}
    (members : w.functions = Member) (named : w.Named codes) :
    CallerGraph w.Names codes searchHeap := by
  have member : w.functions headIn := members ▸ Member.headOf
  have closure := World.closure member named (start := .empty) (args := []) .empty
    (by decide +kernel) (by decide +kernel) nofun
  let info : CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
  refine .inr (HeapGraph.extended (.ctor (info := info) (fields := [.tagged 0, .tagged 0])
    (words := []) (bytes := []) closure (by
      unfold CertiLean.CtorReady
      decide) rfl ?_ rfl rfl))
  intro value inside
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at inside
  subst value
  exact .small (by decide)

/-- The filter checks names even when the program's code map gives an outside function
a perfectly good C pointer. -/
theorem reject_unknown {program : CheckedProgram} {base : MpzGhost → Interface}
    {w : HeaderWorld need program base} (members : w.functions = Member)
    (codes : Name → Concrete.Value) (block : Concrete.Block) (offset : Concrete.Offset) :
    callerCodes w.Names codes ``List.length ≠ .pointer block offset := by
  intro found
  obtain ⟨⟨_, member, name⟩, _⟩ := callerCodes_pointer.mp found
  rw [members] at member
  cases member <;> exact (by decide +kernel : ¬ _) name

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms findSome_graphs search_graph reject_unknown

/-! ## A call across both files -/

/-- The empty list selects the first branch of the actual callback. It returns `none` and leaves
the caller's heap unchanged. -/
theorem head_nil (state : State) (applied : SourceCalls) :
    BodyCall headIn.primitives headIn.globals headIn.P headIn.declaration headIn.code applied
      [.tagged 0] state state (.tagged 0) := by
  let entry := (Source.Model.enter state).write ⟨.num `_uniq 1⟩ (.tagged 0)
  refine ⟨.cons (.tagged _ _ rfl) .nil, entry, entry.write ⟨.num `_uniq 2⟩ (.tagged 0),
    rfl, ?_, rfl⟩
  exact .cases (rt := ClosureWorld.sourceOf headIn applied) rfl rfl rfl
    (.letStep (.constructor .nil ⟨rfl, rfl⟩) (.return rfl))

/-- The worker of `List.findSome?` after erasure of the two type parameters. -/
noncomputable abbrev worker := List.findSome?.certified.worlds.callee.List.findSome?._redArg.input

/-- The runtime of the wrapper and its worker. -/
noncomputable abbrev source (applied : SourceCalls) :=
  ClosureWorld.sourceOf findSomeIn applied

/-- Calls of the worker run its recorded body. -/
theorem worker_of_body {applied : SourceCalls} {xs : SourceValue} {state entry : State}
    (bound : bindParams (source applied) worker.declaration.params.toList [.heap 0, xs]
      (Source.Model.enter state) = some entry)
    (run : ∃ later, Exec (source applied) .empty entry worker.code (.returned (.tagged 0) later)) :
    ∃ later, (source applied).call worker.declaration.name [.heap 0, xs] state later
      (.tagged 0) := by
  obtain ⟨_, exec⟩ := run
  exact ⟨_, Runtime.Primitives.closeCallsAt_call
    (primitives := findSomeIn.primitives.withApplyClosure (MatchedApplyClosure applied))
    (P := findSomeIn.P) (globals := findSomeIn.globals) (declaration := worker.declaration)
    (List.mem_cons_of_mem _ List.mem_cons_self) rfl bound exec⟩

/-- At the end of the list the worker frees the last reference to `headOf`. -/
theorem worker_nil (applied : SourceCalls) {state : State}
    (held : state.heap 0 = some (.initialClosure ``headOf 1 [])) :
    ∃ later, (source applied).call worker.declaration.name [.heap 0, .tagged 0] state later
      (.tagged 0) := by
  let entry := ((Source.Model.enter state).write ⟨.num `_uniq 1⟩ (.heap 0)).write
    ⟨.num `_uniq 2⟩ (.tagged 0)
  refine worker_of_body (entry := entry) rfl ?_
  exact ⟨_, .cases (rt := source applied) rfl rfl rfl
    (.decrement rfl (.genericHeap rfl (.tail (.final held .singleThreaded rfl) (.refl _ _)))
      (.letStep (.constructor .nil ⟨rfl, rfl⟩) (.return rfl)))⟩

/-- The worker retains a reference for the recursive call and applies a shared closure.
Application consumes one reference and the callback leaves the remaining one untouched. -/
theorem apply_head {state : State} {applied : SourceCalls}
    (held : state.heap 0 =
      some ((HeapObject.initialClosure ``headOf 1 []).withReferences (.singleThreaded 2)))
    (called : ∀ s, applied ``headOf [.tagged 0] s s (.tagged 0)) :
    MatchedApplyClosure applied (.heap 0) [.tagged 0] state
      (state.replaceObject 0 (.initialClosure ``headOf 1 [])) (.tagged 0) := by
  refine .inr ⟨⟨0, _, ``headOf, [], _, _, rfl, held, ?_, rfl, Nat.zero_lt_one,
    Nat.le_of_ble_eq_true rfl, .nil _, .tail (.nonfinal held rfl) (.refl ..), called _⟩, ?_⟩
  · nofun
  · rintro address object eq found
    cases eq
    rw [held] at found
    cases found
    rfl

/-- The callback sees the empty list, so the worker scans the tail. -/
theorem worker_cons {applied : SourceCalls} {state : State}
    (held : state.heap = searchHeap.heap)
    (called : ∀ s, applied ``headOf [.tagged 0] s s (.tagged 0)) :
    ∃ later, (source applied).call worker.declaration.name [.heap 0, .heap 1] state later
      (.tagged 0) := by
  obtain ⟨locals, heap, next⟩ := state
  change heap = searchHeap.heap at held
  subst heap
  let start := Source.Model.enter ⟨locals, searchHeap.heap, next⟩
  let entry := (start.write ⟨.num `_uniq 1⟩ (.heap 0)).write ⟨.num `_uniq 2⟩ (.heap 1)
  refine worker_of_body (entry := entry) rfl ?_
  refine Exists.imp (fun _ run => .cases (rt := source applied) rfl rfl rfl run) ?_
  refine Exists.imp (fun _ run => .letStep (rt := source applied)
    (.objectProjection (rt := source applied) (object := .heap 1) rfl
      (ObjectProjection.constructor rfl rfl rfl)) run) ?_
  refine Exists.imp (fun _ run => .increment (rt := source applied) rfl
    (Increment.taggedChecked ..) run) ?_
  refine Exists.imp (fun _ run => .letStep (rt := source applied)
    (.objectProjection (rt := source applied) (object := .heap 1) rfl
      (ObjectProjection.constructor rfl rfl rfl)) run) ?_
  refine Exists.imp (fun _ run => .increment (rt := source applied) rfl
    (Increment.taggedChecked ..) run) ?_
  refine Exists.imp (fun _ run => .decrement (rt := source applied) rfl
    (ReferenceDecrement.knownExclusive (address := 1) rfl rfl rfl rfl (Nat.le_refl 2)
      (.succ (.intro rfl rfl rfl (.tail (.tagged ..) (.refl ..)) rfl rfl rfl)
        (.succ (.intro rfl rfl rfl (.tail (.tagged ..) (.refl ..)) rfl rfl rfl)
          (.zero ..)))) run) ?_
  refine Exists.imp (fun _ run => .increment (rt := source applied) rfl
    (Increment.heap (address := 0) rfl) run) ?_
  refine Exists.imp (fun _ run => .letStep (rt := source applied)
    (.closureApply rfl (.cons (.fvar rfl) .nil) (apply_head rfl called)) run) ?_
  refine Exists.imp (fun _ run => .cases (rt := source applied) rfl rfl rfl run) ?_
  exact (worker_nil applied rfl).imp' _ fun _ run => .letStep (rt := source applied)
    (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) run) (.return rfl)

/-- The two erased parameters, the callback and the singleton list. -/
abbrev arguments : List SourceValue := [.tagged 0, .tagged 0, .heap 0, .heap 1]

/-- Each pointer argument names an allocated object of the graph. -/
theorem search_arguments : ∀ v ∈ arguments, GraphValue searchHeap v := by
  intro v member
  simp only [arguments, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact .small (by decide)
  · exact .small (by decide)
  · exact .pointer rfl
  · exact .pointer rfl

/-- The recorded entry calls its worker, whose single application runs the certified `headOf`.
The callback returns `none` and the recursive call reaches the empty list. -/
theorem findSome_run {program : CheckedProgram} {base : MpzGhost → Interface}
    {w : HeaderWorld need program base} (members : w.functions = Member) (depth : Nat) :
    ∃ later, BodyCall findSomeIn.primitives findSomeIn.globals findSomeIn.P
      findSomeIn.declaration findSomeIn.code
      (gradedCalls findSomeIn.primitives findSomeIn.globals findSomeIn.P findSomeIn.built
        w.calls (depth + 1))
      arguments searchHeap later (.tagged 0) := by
  let applied := gradedCalls findSomeIn.primitives findSomeIn.globals findSomeIn.P
    findSomeIn.built w.calls (depth + 1)
  have calls : ∀ s, applied ``headOf [.tagged 0] s s (.tagged 0) := by
    intro s
    have member : w.functions headIn := members ▸ Member.headOf
    exact .inl ⟨List.not_mem_nil, w.calls_succ.mpr
      ⟨headIn, member, rfl, trivial, head_nil s _⟩⟩
  let first := ((Source.Model.enter searchHeap).write ⟨.num `_uniq 8⟩ (.tagged 0)).write
    ⟨.num `_uniq 9⟩ (.tagged 0)
  let entry := (first.write ⟨.num `_uniq 10⟩ (.heap 0)).write ⟨.num `_uniq 11⟩ (.heap 1)
  obtain ⟨later, workerRun⟩ := worker_cons (state := entry) rfl calls
  exact ⟨_, .cons (.tagged _ _ rfl) (.cons (.tagged _ _ rfl)
    (.cons (.heap _ _ rfl) (.cons (.heap _ _ rfl) .nil))), entry, _, rfl,
    .letStep (rt := source applied)
      (.fullApply (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) workerRun) (.return rfl), rfl⟩

/-- The call of `headOf` needs one nested callback depth. -/
noncomputable abbrev searchRuntime (gives : Source.Model.ForeignAnswers)
    (program : CheckedProgram) (depth : Nat) (allocation : BlockAllocation) : Interface :=
  nestedRouteBase program (headerRouteBase (.tables gives) program) (depth + 2)
    (MpzGhost.withMalloc allocation searchHeap.heap).headed

/-- The actual C call of `List.findSome? headOf [[]]` returns the representation of `none`.
The program contains both C files. Its initial memory extends to one layout that works for
every caller frame at all callback depths from one on, for arbitrary foreign answers. -/
theorem findSome_runs (gives : Source.Model.ForeignAnswers) :
    ∃ (program : CheckedProgram) (initial memory : Memory.State) (allocation : BlockAllocation),
      program.input.Contains listFile ∧ program.input.Contains ownFile ∧
      Global.initialMemory program.input = some initial ∧
      Memory.State.PreservesReservedBlocks initial.validBlock initial memory ∧
      ∀ depth caller locals temps continuation temporary, ∃ finalMemory traces,
        ClightSemantics.Steps
          (clightModel program (searchRuntime gives program depth allocation))
          (Clight1FunctionEntry program (searchRuntime gives program depth allocation))
          (.calling (.internal findSomeIn.function)
            [.long (taggedWord 0), .long (taggedWord 0),
              .pointer (allocation.embedding 0) Offset.zero,
              .pointer (allocation.embedding 1) Offset.zero]
            (.call (some temporary) caller locals temps continuation) memory)
          traces
          (.executing caller .skip continuation locals
            (temps.set temporary (.long (taggedWord 0))) finalMemory) := by
  obtain ⟨program, initial, codes, w, list, own, begun, members, _, named, place⟩ :=
    findSome_graphs gives
  obtain ⟨a, m, _, kept, _, _, runs⟩ := place searchHeap (search_graph members named) .witness
  refine ⟨program, initial, m, a, list, own, begun, kept,
    fun depth caller locals temps continuation temporary => ?_⟩
  obtain ⟨_, sourceRun⟩ := findSome_run members depth
  have member : w.functions findSomeIn := members ▸ Member.findSome
  obtain ⟨result, finalMemory, _, traces, steps, _, _, _, value, _⟩ :=
    runs member (fun _ _ _ _ _ _ => False)
      (fun _ _ _ _ _ _ => False.elim) (depth + 1) arguments _ _ search_arguments sourceRun
      caller locals temps continuation temporary
  obtain rfl : result = .long (taggedWord 0) := by
    cases value.representation
    rfl
  exact ⟨finalMemory, traces, steps⟩

/-- info: #assert_axioms: checked 8, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms head_nil worker_of_body worker_nil apply_head worker_cons search_arguments
  findSome_run findSome_runs

end CertiLeanTest.Certify.ConditionalWorld

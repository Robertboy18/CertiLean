/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.ProgramStates
import CertiLeanTest.Certify.EveryWorld

/-!
# A closure in a closed term, applied by another function

`stored f` applies `f` to the closure of `last`. Lean makes this closure once, as a static object of
the C file, so the C function of `stored` reads it from a pointer global and builds no closure.
The condition of the claim over every closed world
(`EndToEnd.RouteFunction.RefinesOverEveryWorld`) covers these objects too: every closure that the
closed terms of the module reach is one of a certified function. Here it holds, and the module shows
it for a caller that runs `stored atNil`:

* `plan`, `plan_sound`, `plan_object`: the static object of the closure of `last`, as the C file
  defines it, at the source address 0;
* `world`, `world_closed`: the world of `atNil` and `last`;
* `start`, `start_closures`: the heap of the caller has that static object and a closure of `atNil`
  that the caller allocated, and the condition of the claim holds, for the closed terms too;
* `stored_run`: the source run. `atNil` applies the static closure, which no release frees;
* `stored_runs`: from the initial memory of the program of the certificate a later memory holds this
  heap, with the pointer global of the closed term at the static object, and from there the C
  function of `stored` returns to every caller. No premise is left;
* `start_reached`, `states_run`: the heap of the caller is a state that the program reaches
  (`EndToEnd.ClosedTerms.Reached`): it starts with the static object, and the caller only allocated a
  closure since then. The same run follows from the claim in all these states
  (`EndToEnd.RouteFunction.RefinesOverEveryState`). Nothing is said about the closure in the closed
  term, for the certificate has the function of it;
* `later_reached`: every call of `stored` leads from such a state to another one;
* `start_computed`, `computed_runs`: the same run from the claim with the closed terms as the
  program computes them (`EndToEnd.RouteFunction.RefinesOverEveryCaller`), whose premise holds in
  every such state;
* `world_reached`, `world_next`: the same state for all functions of the world at once
  (`EndToEnd.World.Reached`). Every call of `atNil` and `last` leads to such a state again, and its
  result reaches only closures of these two. A program of certified functions has no other premise
  here.
-/

namespace CertiLeanTest.Certify.StoredClosure

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Runtime
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws (Clight1FunctionEntry)
open CertiLean.CompCert.V318.Concrete.Runtime
open Everywhere (headerIds call_of_body base object_cast)
open EveryWorld (pointer_of_certified)
open ToClight (pointerPosition?)

/-! ## The functions and their claims -/

/-- Returns its argument. -/
@[noinline, export certilean_test_stored_closure_last] def last (xs : List Nat) : List Nat := xs

/-- Applies its argument to the empty list. -/
@[noinline, export certilean_test_stored_closure_at_nil] def atNil (g : List Nat → List Nat) :
    List Nat := g []

/-- Applies `f` to the closure of `last`, which Lean keeps in a static object. -/
def stored (f : (List Nat → List Nat) → List Nat) : List Nat := f last

/-- info: #assert_axioms: checked 15, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere stored with_members [atNil, last]

/-- The switches of the module. -/
abbrev need : RouteConfig :=
  ({ drops := false, closures := true, tags := false, scalars := false, arrays := false } :
    RouteNeeds)

/-- The certificate of the module. -/
noncomputable abbrev input : Closing.Input := stored.certified.input

/-- The items of the C file. -/
noncomputable abbrev items : List Surface.ExternalItem := input.programCertificate.surfaceUnit.items

/-- The name of the closed term of `stored`. -/
abbrev term : Name := `CertiLeanTest.Certify.StoredClosure.stored._closed_0

/-- The closed term of `stored`, with its C name. -/
abbrev names : List (Name × String) :=
  [(term, "lp_certiLean_CertiLeanTest_Certify_StoredClosure_stored___closed__0")]

/-- **The static object of the C file to which the pointer global of the closed term points**, the
closure of `last`, at the source address 0. -/
noncomputable def plan : StaticPlan :=
  .ofTables items (names.filterMap fun entry => pointerPosition? items entry.2) []
    [("certilean_test_stored_closure_last", ``last)]

/-- The value of the closed term: the address of the static object. -/
noncomputable abbrev value : Name → SourceValue := plan.value items names

/-- `stored` with the data of its claim. -/
noncomputable abbrev storedIn : RouteFunction := stored.certified.route_function value

/-- `atNil` with the data of its claim. -/
noncomputable abbrev atNilIn : RouteFunction :=
  stored.certified.callee.CertiLeanTest.Certify.StoredClosure.atNil.route_function value

/-- `last` with the data of its claim. -/
noncomputable abbrev lastIn : RouteFunction :=
  stored.certified.callee.CertiLeanTest.Certify.StoredClosure.last.route_function value

/-- `stored` calls no table of standard externs. -/
theorem no_tables : storedIn.externs.on ≠ true := Bool.false_ne_true

/-! ## The static object -/

/-- The pointer global of the closed term is the one that the claims read. -/
theorem pointers_eq :
    storedIn.pointers =
      names.map fun entry => (entry.1, LP64ClightContext.sourceIdentifier entry.2) := rfl

/-- The plan holds a static object of the C file. -/
theorem plan_sound : plan.Sound items :=
  plan.sound_of_check rfl (by decide +kernel)

/-- The C function of the static closure is that of `last` in the table of the module. -/
theorem plan_named : plan.Named storedIn.context :=
  StaticPlan.named_of_check (by decide +kernel)

/-- The pointer global of the closed term points to the object of the plan. -/
theorem plan_reads : plan.readsCheck items names = true := by decide +kernel

/-- The closed term has the type of an object in every function of the module. -/
theorem plan_objects :
    Closing.Input.tableObjectsCheck storedIn.members (plan.statics items names).pointers =
      true := by
  decide +kernel

/-- There is one static object. -/
theorem plan_length : plan.positions.length = 1 := by decide +kernel

/-- **The static object is the closure of `last`**, without a count. -/
theorem plan_object :
    plan.object 0 = (HeapObject.initialClosure ``last 1 []).withReferences .uncounted := by
  kernel_rfl

/-- The value of the closed term is the address 0. -/
theorem value_term : value term = .heap 0 := by kernel_rfl

/-- The source heap of the static objects. -/
theorem plan_heap {address : Address} :
    plan.state.heap address =
      if address = 0 then some ((HeapObject.initialClosure ``last 1 []).withReferences .uncounted)
      else none := by
  simp only [StaticPlan.state, GroundStatics.initialSourceOf, plan_length]
  by_cases first : address = 0
  · subst first
    rw [ite_eq_left rfl, ite_eq_left Nat.zero_lt_one, plan_object]
  · rw [ite_eq_right first, ite_eq_right fun below => first (Nat.lt_one_iff.mp below)]

-- The kernel has evaluated the plan. What follows uses only the facts above.
attribute [local irreducible] plan

/-! ## The world -/

/-- The program of the certificate, which has the C file of the module. -/
noncomputable abbrev program : CheckedProgram := input.program

/-- The functions of the world, from the C file of `stored`. -/
inductive Member : RouteFunction → Prop
  | atNil : Member atNilIn
  | last : Member lastIn

section World

variable (gives : Source.Model.ForeignAnswers)

/-- The world of `atNil` and `last`, for any answers of foreign calls. -/
noncomputable def world : World need (base gives program) program headerIds :=
  World.ofFiles input.initialMemory_exists (.base (externs := .tables gives) (fun _ => rfl) program)
    rfl Member (fun _ member on => by cases member <;> exact absurd on Bool.false_ne_true) fun
    | _, .atNil => ⟨_, _,
        stored.certified.callee.CertiLeanTest.Certify.StoredClosure.atNil.certified_in value nofun,
        (Clight.ProgramInput.Contains.refl input.contains.nodup).upToLocals, .refl _⟩
    | _, .last => ⟨_, _,
        stored.certified.callee.CertiLeanTest.Certify.StoredClosure.last.certified_in value nofun,
        (Clight.ProgramInput.Contains.refl input.contains.nodup).upToLocals, .refl _⟩

/-- The names of the functions of the world. -/
theorem names_iff {name : Name} : (world gives).Names name ↔ name = ``atNil ∨ name = ``last := by
  constructor
  · rintro ⟨_, member, rfl⟩
    cases member with
    | atNil => exact .inl rfl
    | last => exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, .atNil, rfl⟩
    · exact ⟨_, .last, rfl⟩

/-- The module partially applies no function: the closure of `last` is a static object. -/
theorem no_applied : modulePaps storedIn.P = [] := by decide +kernel

/-- **The world is closed.** -/
theorem world_closed : (world gives).Closed := by
  intro _ member
  cases member <;> exact fun _ applied => nomatch no_applied ▸ applied

/-! ## The heap of the caller -/

/-- The heap of the caller: the static closure of `last` at 0 and at 1 a closure of `atNil`, which
the caller allocated. -/
noncomputable abbrev start : State := (plan.state.allocateClosure ``atNil 1 []).1

/-- The new closure is at the address 1. -/
theorem start_next : plan.state.next = 1 := by
  simp only [StaticPlan.state, GroundStatics.initialSourceOf, plan_length]

/-- The objects of the caller. -/
theorem start_heap {address : Address} :
    start.heap address =
      if address = 1 then some (.initialClosure ``atNil 1 []) else plan.state.heap address := by
  show (if address = plan.state.next then _ else _) = _
  rw [start_next]

/-- **Every closure that the arguments and the closed terms reach is one of a function of the
world**, the static closure of `last` too. -/
theorem start_closures :
    start.ClosuresOf ((world gives).Roots storedIn [.heap 1])
      fun name => (world gives).Names name ∨ name ∈ modulePaps storedIn.P := by
  intro address _ _ _ _ _ found closure
  rw [names_iff]
  rw [start_heap] at found
  split at found
  · cases found; cases closure; exact .inl (.inl rfl)
  · rw [plan_heap] at found
    split at found
    · cases found; cases closure; exact .inl (.inr rfl)
    · cases found

/-- The module stores the static closure as the value of its closed term. -/
theorem stored_term :
    Closing.tablesStored storedIn.pointers storedIn.cells storedIn.value term = some (.heap 0) :=
  (Closing.tablesStored_of_static (entry := (term, _)) List.mem_cons_self).trans
    (congrArg some value_term)

/-- The closed term is one of the values that the condition is about. -/
theorem term_root : (world gives).Roots storedIn [.heap 1] (.heap 0) :=
  .inr (.inl (.inl ⟨_, stored_term⟩))

/-! ## The source run -/

/-- `last []` returns. -/
theorem last_returns {applied : SourceCalls} {state : State} :
    ∃ later, BodyCall lastIn.primitives lastIn.globals lastIn.P lastIn.declaration lastIn.code
      applied [.tagged 0] state later (.tagged 0) := by
  refine call_of_body (.cons (.tagged _ _ rfl) .nil) rfl ?_
  exact ⟨_, .return rfl⟩

/-- `atNil g` at a static closure `g` calls the function of `g`. The count of `g` stays: nothing is
freed. -/
theorem at_nil_calls {applied : SourceCalls} {state : State} {address : Address} {function : Name}
    (found :
      state.heap address =
        some ((HeapObject.initialClosure function 1 []).withReferences .uncounted))
    (called : ∀ entry : State, ∃ later, applied function [.tagged 0] entry later (.tagged 0)) :
    ∃ later, BodyCall atNilIn.primitives atNilIn.globals atNilIn.P atNilIn.declaration atNilIn.code
      applied [.heap address] state later (.tagged 0) := by
  refine call_of_body (.cons (.heap _ _ rfl) .nil) rfl ?_
  have applies {entry : State} (here : entry.heap = state.heap) :
      ∃ later, MatchedApplyClosure applied (.heap address) [.tagged 0] entry later (.tagged 0) := by
    have found := (congrFun here address).trans found
    refine (called entry).imp fun _ called => .inr ⟨⟨address, _, function, [], entry, entry, rfl,
      found, nofun, rfl, Nat.zero_lt_one, Nat.le_of_ble_eq_true rfl, .nil _,
      .tail (.uncounted found rfl) (.refl _ _), called⟩, ?_⟩
    intro _ _ same other
    cases same
    cases found.symm.trans other
    rfl
  refine ⟨_, .letStep (rt := ClosureWorld.sourceOf atNilIn applied) (value := Value.tagged 0)
    (.constructor .nil ⟨rfl, rfl⟩) (.letStep (rt := ClosureWorld.sourceOf atNilIn applied)
      (.closureApply rfl (.cons (.fvar rfl) .nil) (applies ?_).choose_spec) (.return rfl))⟩
  rfl

section Run

variable (foreign : Nat → SourceCalls) (beside : List Name)

/-- The calls of the closures that the body of `f` applies, at the nesting depth `depth`: those of
the world, of the functions `beside` of the module, and of all other functions (`foreign`). -/
abbrev appliedBy (f : RouteFunction) (depth : Nat) : SourceCalls :=
  gradedCalls f.primitives f.globals f.P f.built
    ((world gives).callsBeside storedIn foreign beside) depth

/-- A run of the body of a function `g` of the world is a call of its closures by `f`, whose module
builds no closure. -/
theorem applied_of_member {f g : RouteFunction} (member : Member g) (none : f.built = [])
    {depth : Nat} {values : List SourceValue} {state : State}
    (run :
      ∃ later, BodyCall g.primitives g.globals g.P g.declaration g.code
        (appliedBy gives foreign beside g depth) values state later (.tagged 0)) :
    ∃ later, appliedBy gives foreign beside f (depth + 1) g.declaration.name values state later
      (.tagged 0) := by
  obtain ⟨later, run⟩ := run
  refine ⟨later, .inl ⟨none ▸ List.not_mem_nil, ?_⟩⟩
  rw [World.callsBeside, worldCalls_succ]
  exact .inr ⟨_, .inl ⟨g, member, rfl⟩, rfl, trivial, run⟩

/-- **The body of `stored` runs on the closure of `atNil`**, at every nesting depth from 2 on: it
reads the static closure of `last` and applies `atNil` to it, and `atNil` applies `last`. -/
theorem stored_run (depth : Nat) :
    ∃ later, BodyCall storedIn.primitives storedIn.globals storedIn.P storedIn.declaration
      storedIn.code (appliedBy gives foreign beside storedIn (depth + 2)) [.heap 1] start later
      (.tagged 0) := by
  have kept : start.heap 0 =
      some ((HeapObject.initialClosure ``last 1 []).withReferences .uncounted) := by
    rw [start_heap, ite_eq_right Nat.zero_ne_one, plan_heap, ite_eq_left rfl]
  have erased : (start.heap.erase 1) 0 = start.heap 0 := ite_eq_right Nat.zero_ne_one
  have read {state : State} (same : state.heap = start.heap) :
      (ClosureWorld.sourceOf storedIn (appliedBy gives foreign beside storedIn (depth + 2))).call
        term [] state state (Value.heap 0) := by
    refine Source.closedCall_prim ?_
    show storedIn.primitives.call term [] state state (Value.heap 0)
    rw [RouteFunction.primitives, Primitives.withWarmCells_call_stored stored_term]
    refine .read stored_term ?_
    intro _ same'
    cases same'
    exact ⟨_, same ▸ kept, rfl⟩
  refine call_of_body (.cons (.heap _ _ rfl) .nil) rfl ?_
  exact Exists.imp (fun _ run => .letStep (rt := ClosureWorld.sourceOf storedIn _)
    (value := Value.heap 0) (.fullApply .nil (read rfl))
    (.increment (rt := ClosureWorld.sourceOf storedIn _) (value := Value.heap 0) rfl
      (.persistent _ _ _ _) run))
    (ClosureWorld.applies_last (address := 1) (fixedArgs := []) (values := [.heap 0]) rfl
      (.cons (.fvar rfl) .nil) (start_heap.trans (ite_eq_left rfl)) Nat.zero_lt_one
      (Nat.le_of_ble_eq_true rfl)
      (applied_of_member gives foreign beside .atNil rfl (at_nil_calls (erased.trans kept) fun _ =>
        applied_of_member gives foreign beside .last rfl last_returns)))

end Run

end World

/-! ## The memory of the caller and the run in C -/

/-- The blocks of the pointer globals of the closed terms. -/
abbrev Reserved : Block → Prop := (plan.statics items names).PointerBlock program.input

/-- The ghost of the big numbers at the static objects, none of which is one. -/
noncomputable abbrev ghost (statics : BlockAllocation) : MpzGhost :=
  (MpzGhost.withMalloc statics plan.state.heap).headed

/-- **From the initial memory of the program a later memory holds the heap of the caller**, under
the counts and the tie. The static closure is at its block in the initial memory, the pointer global
of the closed term holds its address, and the closure of `atNil` is at a new block. -/
theorem start_ready {codes : Name → Concrete.Value}
    (pointers : CodePointers program storedIn.context codes) :
    ∃ (initial memory : Memory.State) (statics allocation : BlockAllocation),
      Global.initialMemory program.input = some initial ∧
        StaticWorld program.input items codes plan statics initial ∧ statics.Extends allocation ∧
          AllocationStateRelation headerIds Reserved allocation start memory ∧
            WithCounts 0 (RouteTie need codes (RouteStrings program) (ghost statics) statics)
              allocation start memory ∧
              (∀ block, Reserved block → memory.validBlock block) ∧
                storedIn.Tables program Reserved allocation memory ∧
                  allocation.ArgumentsRelation [.heap 1]
                    [.pointer (allocation.embedding 1) Offset.zero] := by
  obtain ⟨initial, begun, statics, world⟩ := input.staticWorld_routeTie plan_sound plan_named
  obtain ⟨held, tied⟩ := world codes pointers
  obtain ⟨placed, outside⟩ := input.staticWorld_placed begun held plan_reads
  obtain ⟨_, _, atNilCode⟩ := pointer_of_certified
    (stored.certified.callee.CertiLeanTest.Certify.StoredClosure.atNil.certified_in value nofun)
    (Clight.ProgramInput.Contains.refl input.contains.nodup) pointers
  have first :
      TieReady headerIds (RouteTie need codes (RouteStrings program) (ghost statics) statics)
        statics plan.state initial :=
    ⟨held.relation fun _ _ => False.elim, held.countsReady 0, tied _ _ _⟩
  obtain ⟨allocation, memory, extension, preserved, ready⟩ := first.exists_closure
    ((RouteTie.step (need := need) (code := codes) (strings := RouteStrings program)
      (projectionIds := headerIds) (entry := statics)
      (MpzGhost.withMalloc_framed statics plan.state.heap).headed).closure)
    (arity := 1) (fixedArgs := []) (targets := []) atNilCode (by decide) (by decide) rfl nofun
    (by simp [allObjectValues])
  have frame := preserved.preservesReservedBlocks fun block inside => (outside block inside).1
  refine ⟨initial, memory, statics, allocation, begun, held, extension,
    { ready.1 with
      avoidsReserved := extension.avoids (fun source below inside =>
        (outside _ inside).2 source below rfl) fun block inside => ?_ },
    ready.2, fun block inside => preserved.validBlock (outside block inside).1, ?_,
    .cons (EmbeddedValueRelation.heap_iff.mpr ⟨?_, rfl⟩) .nil⟩
  · rw [held.frontier]
    exact (outside block inside).1
  · refine Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ ⟨fun _ inside => ?_, nofun⟩ extension
      frame
    refine StaticValues.Placed.placedAt (fun entry member => ?_)
      (Closing.Input.of_tableObjectsCheck plan_objects _ inside)
    obtain ⟨block, symbol, pointerBlock, allocated, load⟩ := placed entry member
    exact ⟨block, _, symbol, pointerBlock, trivial, load,
      EmbeddedValueRelation.heap_iff.mpr ⟨allocated, rfl⟩⟩
  · rw [← ready.1.sourceNext_eq]
    show 1 < plan.state.next + 1
    rw [start_next]
    exact Nat.one_lt_two

/-- The claim about the run in C: from the initial memory of the program of the certificate a later
memory holds the static closure of `last` and the closure of `atNil`, and there the C function of
`stored` returns the boxed empty list to every caller, at the nesting depth `depth + 3` of the
runtime. -/
def Runs (gives : Source.Model.ForeignAnswers) (depth : Nat) : Prop :=
  ∃ (initial memory : Memory.State) (statics allocation : BlockAllocation),
    Global.initialMemory program.input = some initial ∧ statics.Extends allocation ∧
      AllocationStateRelation headerIds Reserved allocation start memory ∧
        ∀ caller locals temps continuation temporary,
          ∃ finalMemory traces,
            ClightSemantics.Steps
              (clightModel program
                (nestedRouteBase program (base gives program) (depth + 3) (ghost statics)))
              (Clight1FunctionEntry program
                (nestedRouteBase program (base gives program) (depth + 3) (ghost statics)))
              (.calling (.internal storedIn.function)
                [.pointer (allocation.embedding 1) Offset.zero]
                (.call (some temporary) caller locals temps continuation) memory)
              traces
              (.executing caller .skip continuation locals
                (temps.set temporary (.long (taggedWord 0))) finalMemory)

/-- **The run in C from a claim of `stored` over every closed world**, beside the functions `names`
of its module and for the callers `callers`, when the caller of this run is one of them. -/
theorem runs_of_claim {gives : Source.Model.ForeignAnswers} {names : List Name}
    {callers : World need (base gives program) program headerIds → List SourceValue → State → Prop}
    (claim : storedIn.RefinesBesideOf names program (base gives program) need callers)
    (caller : callers (world gives) [.heap 1] start) (depth : Nat) : Runs gives depth := by
  let codes := codePointerMap program storedIn.context fun _ => .undefined
  have pointers : CodePointers program storedIn.context codes := codePointers_codePointerMap _ _ _
  obtain ⟨initial, memory, statics, allocation, begun, -, extension, related, ready, valid, warm,
    arguments⟩ := start_ready pointers
  let foreign : Nat → SourceCalls := fun _ name _ _ _ _ =>
    ¬ ((world gives).Names name ∨ name ∈ names)
  obtain ⟨_, typed, _, _, bound, run, rfl⟩ := stored_run gives foreign names depth
  have claim := claim (world gives) (world_closed gives) nofun codes
    (fun _ member => by cases member <;> exact pointers) pointers (storedIn.Tables program)
    (Closing.tablesWarm_transport _ _ _ _ _) (Closing.tablesWarm_mono _ _ _ _ _)
    (fun _ _ _ held => held) (fun _ _ _ held _ member => by cases member <;> exact held)
    foreign (fun _ _ _ _ _ _ => id) (depth + 2) statics plan.state.heap [.heap 1] start _ _ _ caller
    typed bound run
  refine ⟨initial, memory, statics, allocation, begun, extension, related,
    fun caller locals temps continuation temporary => ?_⟩
  obtain ⟨result, finalMemory, _, traces, steps, -, -, -, -, value, -⟩ :=
    claim Reserved allocation memory _ caller locals temps continuation temporary related ready
      valid warm arguments (.cons (object_cast trivial) .nil)
  obtain rfl : result = .long (taggedWord 0) := by
    cases value.representation
    rfl
  exact ⟨finalMemory, traces, steps⟩

/-- The program of the certificate has the C file of the module. -/
theorem contained : program.input.ContainsUpToLocals input.whole :=
  (Clight.ProgramInput.Contains.refl input.contains.nodup).upToLocals

/-- **There is a run in C in which the C function of `stored` passes the static closure to another
function, which applies it**, at every nesting depth of the runtime from 3 on and for any answers of
foreign calls (`Runs`). No premise is left. -/
theorem stored_runs (gives : Source.Model.ForeignAnswers) (depth : Nat) : Runs gives depth :=
  runs_of_claim ((stored.certified.refines_over_every_world value nofun).refines contained
    input.initialMemory_exists (.base (fun on => absurd on no_tables) program) (.refl _))
    (start_closures gives) depth

/-! ## The closed term as the program computes it -/

/-- The closed terms of the module, as the generator finds them in the C file. -/
noncomputable abbrev terms : ClosedTerms := stored.certified.worlds.closed_terms

/-- The static object is the one of `plan`. -/
theorem terms_plan : terms.plan = plan := by
  unfold plan
  exact congrArg (StaticPlan.ofTables items · [] _) (by decide +kernel)

/-- The closed terms have no initializer. -/
theorem no_initializers {holds : CellUnit → Prop} : ∀ unit ∈ terms.units, holds unit :=
  fun _ listed => (List.not_mem_nil listed).elim

/-- **The heap of the caller is a state that the program reaches**: the program starts with the static
object of the C file (`ClosedTerms.ReachedBy.initial`), no closed term has an initializer, and the
caller only allocated a closure since then. -/
theorem start_reached : terms.Reached items value start := by
  have first := ClosedTerms.ReachedBy.initial (terms := terms) (items := items)
    (terms_plan ▸ plan_sound) (terms_plan ▸ plan_reads) (value := value) fun entry _ =>
      (congrArg (·.value items terms.statics entry.1) terms_plan).symm
  rw [terms_plan] at first
  exact ClosedTerms.Reached.keeps no_initializers ⟨[], no_initializers, first⟩
    (.allocate _ _ plan.heapBelowNext) (State.allocate_heapBelowNext _ _ plan.heapBelowNext)

/-- The caller of the run: its arguments, the closed terms of the functions of the world and the values
that other threads store reach only closures of functions of the world and of the certificate. -/
theorem start_caller (gives : Source.Model.ForeignAnswers) :
    start.ClosuresOf (fun found => found ∈ [.heap 1] ∨ storedIn.externs.gives.Stores found ∨
        ∃ f, (world gives).functions f ∧ f.Finds found)
      fun name => (world gives).Names name ∨ name ∈ modulePaps storedIn.P ++ terms.held :=
  (start_closures gives).mono (fun _ root => root.imp_right (Or.imp_left .inr)) fun _ named =>
    named.imp_right (List.mem_append_left _)

/-- **The run in C from the claim in every state that the program reaches.** The caller is in such a
state, and no premise is left. -/
theorem states_run (gives : Source.Model.ForeignAnswers) (depth : Nat) : Runs gives depth :=
  runs_of_claim ((stored.certified.worlds.refines_over_every_state value nofun).refines contained
    input.initialMemory_exists (.base (fun on => absurd on no_tables) program) (.refl _))
    ⟨start_caller gives, start_reached⟩ depth

/-- **Every call of `stored` leads from such a state to another one**, with closures of the functions
of the world as its callbacks, at every nesting depth. So the claim holds for the next call too. -/
theorem later_reached (gives : Source.Model.ForeignAnswers) {names : List Name} {depth : Nat}
    {arguments : List SourceValue} {state later : State} {result : SourceValue}
    (reached : terms.Reached items value state)
    (called :
      storedIn.source.Call ((world gives).callsBeside storedIn (fun _ _ _ _ _ _ => False) names)
        depth arguments state later result) : terms.Reached items value later :=
  (stored.certified.worlds.refines_over_every_state value nofun).next (world gives)
    (fun _ _ _ _ _ _ called => called.elim) reached called

/-- **In the heap of the caller the closed term has the contents that the program computes**, as in
every state that the program reaches. -/
theorem start_computed : terms.Computed items value start :=
  start_reached.computed no_initializers

/-- The certificate has the function of the closure in the closed term. -/
theorem terms_held : terms.held = [``last] := rfl

/-- **The run in C from the claim with the closed terms as the program computes them.** In place of
the condition on the closure in the closed term the caller has `start_computed`. -/
theorem computed_runs (gives : Source.Model.ForeignAnswers) (depth : Nat) : Runs gives depth :=
  runs_of_claim ((stored.certified.worlds.refines_over_every_caller value nofun).refines contained
    input.initialMemory_exists (.base (fun on => absurd on no_tables) program) (.refl _))
    ⟨start_caller gives, start_computed⟩ depth

/-! ## All functions of the world -/

/-- The closed terms of the module are those of each function of the world. -/
theorem terms_of {f : RouteFunction} (member : Member f) : terms.Of input f := by
  have source := stored.certified.worlds.closed_terms_source value nofun
  cases member
  · exact source.member atNilIn.function atNilIn.declaration atNilIn.code
  · exact source.member lastIn.function lastIn.declaration lastIn.code

/-- **The program reaches the heap of the caller for all functions of the world.** -/
theorem world_reached (gives : Source.Model.ForeignAnswers) : (world gives).Reached start :=
  fun _ member => ⟨input, terms, terms_of member, no_initializers,
    fun _ held => (names_iff gives).mpr (.inr (List.mem_singleton.mp (terms_held ▸ held))), by
      cases member <;> exact start_reached⟩

/-- **Every call of a function of the world leads to such a state again**, from all arguments that
reach only closures of `atNil` and `last`, and so do its result and these arguments after it. -/
theorem world_next (gives : Source.Model.ForeignAnswers) {f : RouteFunction} (member : Member f)
    {depth : Nat} {arguments : List SourceValue} {state later : State} {result : SourceValue}
    (reached : (world gives).Reached state)
    (closures : state.ClosuresOf (· ∈ arguments) (world gives).Names)
    (called : f.source.Call (world gives).calls depth arguments state later result) :
    (world gives).Reached later ∧
      later.ClosuresOf (fun value => value ∈ arguments ∨ value = result) (world gives).Names :=
  reached.call (world_closed gives) (foreign := fun _ _ _ _ _ _ => False)
    (fun _ _ _ _ _ _ called => called.elim) (fun _ _ _ _ _ _ called => called.elim) member called
    (fun _ listed => listed)
    (fun _ inside _ others => by cases inside <;> exact (Source.Model.ForeignAnswers.not_stores id others).elim)
    closures

/-- info: #assert_axioms: checked 13, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms plan_sound world_closed start_closures stored_run start_ready stored_runs
  start_reached states_run later_reached start_computed computed_runs world_reached world_next

end CertiLeanTest.Certify.StoredClosure

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Union
import CertiLean.Tactic.Certify.Route.Everywhere
import CertiLeanTest.Certify.ClosureWorld

/-!
# Callbacks from another C file

`compose` applies its first argument to the other two. Its C file is that of this module, which also
has `last`, `orElse` and `pairWith`. The callback `apply` is in the C file of `ClosureWorld`. The
caller runs `compose apply (compose apply last) []`, so `compose` applies `apply`, which applies a
closure of `compose` that captured `apply` and `last`. All four closures are applied.

The module shows that the premises of the claim over all worlds
(`EndToEnd.RouteFunction.RefinesOverWorlds`) hold together:

* `exists_program`: a program contains both C files, has an initial memory and has a code map;
* `world`, `world_closed`: the world of `compose`, `last`, `apply` and the boxed version of `orElse`
  in every such program. It is closed because `pairWith` builds closures of the last one only
  (`own_applied`);
* `start`, `start_reaches`, `start_closures`: the heap of the caller. The arguments reach exactly
  the four closures of the call, which are closures of functions of the world. The heap also has a
  closure of `relay`, a function outside the world;
* `compose_run`: the source run, at every nesting depth from 4 on and with any behavior of the
  functions outside the world;
* `start_ready`: a memory with this heap, from every memory, under the counts and the tie;
* `compose_refines`: the C function of `compose` runs from every such memory;
* `compose_runs`: so there is a program with a run of the C function of `compose`, with no premise.

`hold` partially applies `apply`, so its C file only declares the function that the other C file
defines (`apply_declared`). `exists_program_hold` has a program with both, and `holdWorld_closed` has
a closed world, which needs the function of the other file.

`certilean_everywhere` adds the claims beside a certificate of any closure route, and rejects a
function that no counted certificate takes.
-/

namespace CertiLeanTest.Certify.Everywhere

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Runtime
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.CompCert.V318.Concrete.Laws (Clight1FunctionEntry)
open ClosureWorld (apply relay)

/-! ## The functions and their claims -/

/-- Applies its first argument to the other two. -/
def compose (g : (List Nat → List Nat) → List Nat → List Nat) (f : List Nat → List Nat)
    (xs : List Nat) : List Nat := g f xs

/-- Returns its argument. An exported function owns its parameters, so its closures call this C
function and no boxed version. -/
@[export certilean_test_everywhere_last] def last (xs : List Nat) : List Nat := xs

/-- Returns its second argument, or the first when the second is empty. Lean borrows both, so the
closures of this function call its boxed version. -/
@[noinline] def orElse (ys : List Nat) : List Nat → List Nat
  | [] => ys
  | x :: xs => x :: xs

/-- Builds a closure of `orElse` that captures `ys`. -/
def pairWith (ys xs : List Nat) : (List Nat → List Nat) × List Nat := (orElse ys, xs)

/-- info: #assert_axioms: checked 20, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere compose with_members [last, orElse, pairWith]

/-- info: #assert_axioms: checked 8, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere relay

/-- The claim of `compose` over all worlds. -/
example :
    compose.certified.route_function.RefinesOverWorlds compose.certified.input.file
      ({ drops := true, closures := true, tags := true, scalars := false, arrays := false } :
        RouteNeeds) :=
  compose.certified.refines_over_worlds

/-! ## One program with both C files -/

/-- `compose` with the data of its claim. -/
noncomputable abbrev composeIn : RouteFunction := compose.certified.route_function

/-- `last` with the data of its claim. -/
noncomputable abbrev lastIn : RouteFunction :=
  compose.certified.callee.CertiLeanTest.Certify.Everywhere.last.route_function

/-- The boxed version of `orElse` with the data of its claim. -/
noncomputable abbrev orElseIn : RouteFunction :=
  compose.certified.callee.CertiLeanTest.Certify.Everywhere.orElse._boxed.route_function

/-- The name of the boxed version of `orElse`. -/
abbrev orElseName : Name := `CertiLeanTest.Certify.Everywhere.orElse._boxed

/-- `apply`, of the other C file, with the data of its claim. -/
noncomputable abbrev applyIn : RouteFunction :=
  relay.certified.callee.CertiLeanTest.Certify.ClosureWorld.apply.route_function

/-- The C file of `compose`, `last` and `orElse`. -/
noncomputable abbrev ownFile : Clight.ProgramInput := compose.certified.input.file

/-- The C file of `apply` and `relay`. -/
noncomputable abbrev otherFile : Clight.ProgramInput := relay.certified.input.file

/-- The projection identifiers of the header. -/
abbrev headerIds : ProjectionHeaderClight.Identifiers := ClosureWorld.projectionIds

/-- The switches of the tie, which every function of the world can use. -/
abbrev need : RouteConfig := ClosureWorld.need

/-- **A program contains both C files**, has an initial memory and has one code map. -/
theorem exists_program :
    ∃ program : CheckedProgram,
      (program.input.Contains ownFile ∧ program.input.Contains otherFile) ∧
        (∃ memory, Global.initialMemory program.input = some memory) ∧
          ∃ codes, CodePointers program composeIn.context codes ∧
            CodePointers program applyIn.context codes := by
  obtain ⟨program, contains, starts, codes, named⟩ :=
    Closing.Input.exists_program [compose.certified.input, relay.certified.input]
      (List.cons_ne_nil _ _)
      (List.forall_mem_cons.mpr ⟨by kernel_rfl, List.forall_mem_singleton.mpr (by kernel_rfl)⟩)
      (List.pairwise_pair.mpr (by decide +kernel))
  exact ⟨program,
    ⟨contains _ List.mem_cons_self, contains _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
    starts, codes, named _ List.mem_cons_self,
    named _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-! ## The world -/

/-- The tie has the switches of the module of `compose`. -/
theorem extends_own :
    need.Extends
      ({ drops := true, closures := true, tags := true, scalars := false, arrays := false } :
        RouteNeeds) :=
  .refl _

/-- The functions of the world: `compose`, `last` and the boxed version of `orElse` of one C file
and `apply` of the other. -/
inductive Member : RouteFunction → Prop
  | compose : Member composeIn
  | last : Member lastIn
  | orElse : Member orElseIn
  | apply : Member applyIn

section World

variable {program : CheckedProgram} (own : program.input.Contains ownFile)
  (other : program.input.Contains otherFile)
  (starts : ∃ memory, Global.initialMemory program.input = some memory)
  (gives : Source.Model.ForeignAnswers)

/-- No function of the world calls a table of standard externs. -/
theorem no_tables {f : RouteFunction} (member : Member f) : f.externs.on ≠ true := by
  cases member <;> exact Bool.false_ne_true

/-- These files form the same world for any base with the specified contracts. -/
noncomputable def worldFor {base : MpzGhost → Runtime.Interface}
    (meets : RouteRuntime program base (.tables gives) []) : HeaderWorld need program base :=
  World.ofFiles starts meets rfl Member
    (fun _ member on => absurd on (no_tables member)) fun
    | _, .compose => ⟨_, _, compose.certified.certified_in, own.upToLocals, extends_own⟩
    | _, .last => ⟨_, _,
        compose.certified.callee.CertiLeanTest.Certify.Everywhere.last.certified_in,
        own.upToLocals, extends_own⟩
    | _, .orElse => ⟨_, _,
        compose.certified.callee.CertiLeanTest.Certify.Everywhere.orElse._boxed.certified_in,
        own.upToLocals, extends_own⟩
    | _, .apply => ⟨_, _,
        relay.certified.callee.CertiLeanTest.Certify.ClosureWorld.apply.certified_in,
        other.upToLocals, .refl _⟩

/-- The world of these functions in a program that contains both C files, for any answers of foreign
calls. -/
noncomputable def world : HeaderWorld need program (headerRouteBase (.tables gives) program) :=
  worldFor own other starts gives (.base (fun _ => rfl) program)

/-- The names of the functions of the world. -/
theorem names_iff {name : Name} :
    (world own other starts gives).Names name ↔
      name = ``compose ∨ name = ``last ∨ name = orElseName ∨ name = ``apply := by
  constructor
  · rintro ⟨_, member, rfl⟩
    cases member with
    | compose => exact .inl rfl
    | last => exact .inr (.inl rfl)
    | orElse => exact .inr (.inr (.inl rfl))
    | apply => exact .inr (.inr (.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, .compose, rfl⟩
    · exact ⟨_, .last, rfl⟩
    · exact ⟨_, .orElse, rfl⟩
    · exact ⟨_, .apply, rfl⟩

/-- The module of `compose` partially applies the boxed version of `orElse`. -/
theorem own_applied : modulePaps composeIn.P = [orElseName] := by decide +kernel

/-- The module of `apply` partially applies no function. -/
theorem other_applied : modulePaps applyIn.P = [] := by decide +kernel

/-- **The world is closed**: it has the only function that its modules partially apply. -/
theorem world_closed : (world own other starts gives).Closed := by
  have own_names : ∀ name ∈ modulePaps composeIn.P, (world own other starts gives).Names name := by
    rw [own_applied]
    exact List.forall_mem_singleton.mpr ((names_iff own other starts gives).mpr (.inr (.inr (.inl rfl))))
  intro _ member
  cases member with
  | compose | last | orElse => exact own_names
  | apply => rw [other_applied]; exact nofun

/-- A code map with the pointers of both function tables is one for the world. -/
theorem world_named {codes : Name → Concrete.Value}
    (ownCodes : CodePointers program composeIn.context codes)
    (otherCodes : CodePointers program applyIn.context codes) :
    (world own other starts gives).Named codes := by
  intro _ member
  cases member with
  | compose | last | orElse => exact ownCodes
  | apply => exact otherCodes

end World

/-! ## The source run -/

/-- A call of the function `f` runs its body from the state with the arguments. -/
theorem call_of_body {f : RouteFunction} {applied : SourceCalls} {arguments : List SourceValue}
    {state entryState : State} {result : SourceValue}
    (typed : ParametersTyped f.declaration.params.toList arguments)
    (bound :
      bindParams (ClosureWorld.sourceOf f applied) f.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (run :
      ∃ later, Exec (ClosureWorld.sourceOf f applied) .empty entryState f.code
        (.returned result later)) :
    ∃ later, BodyCall f.primitives f.globals f.P f.declaration f.code applied arguments state later
      result :=
  run.imp' _ fun _ run => ⟨typed, _, _, bound, run, rfl⟩

/-- The recorded body of `compose`. -/
theorem compose_code : composeIn.code = body_of% compose := by kernel_rfl

/-- The recorded body of `last` returns its parameter. -/
theorem last_code : lastIn.code = .return ⟨.num `_uniq 5⟩ := by kernel_rfl

/-- `compose g f []` at the last reference to a closure `g` calls the function of `g`. -/
theorem compose_calls {applied : SourceCalls} {state : State} {address captured : Address}
    {function : Name} (found : state.heap address = some (.initialClosure function 2 []))
    (called :
      ∀ entry : State, entry.heap = state.heap.erase address →
        ∃ later, applied function [.heap captured, .tagged 0] entry later (.tagged 0)) :
    ∃ later, BodyCall composeIn.primitives composeIn.globals composeIn.P composeIn.declaration
      composeIn.code applied [.heap address, .heap captured, .tagged 0] state later
      (.tagged 0) := by
  refine call_of_body
    (.cons (.heap _ _ rfl) (.cons (.heap _ _ rfl) (.cons (.tagged _ _ rfl) .nil))) rfl ?_
  rw [compose_code]
  exact ClosureWorld.applies_last (address := address) (fixedArgs := [])
    (values := [.heap captured, .tagged 0]) rfl
    (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) found Nat.zero_lt_two (Nat.le_of_ble_eq_true rfl)
    (called _ rfl)

/-- `apply f []` at the last reference to a closure `f` that misses one argument calls the function
of `f`. -/
theorem apply_calls {applied : SourceCalls} {state : State} {address : Address} {function : Name}
    {fixedArgs : List SourceValue}
    (found :
      state.heap address = some (.initialClosure function (fixedArgs.length + 1) fixedArgs))
    (bounded : fixedArgs.length + 1 ≤ 16)
    (called :
      ∀ entry : State, entry.heap = state.heap.erase address →
        ∃ later, applied function (fixedArgs ++ [.tagged 0]) entry later (.tagged 0)) :
    ∃ later, BodyCall applyIn.primitives applyIn.globals applyIn.P applyIn.declaration applyIn.code
      applied [.heap address, .tagged 0] state later (.tagged 0) := by
  refine call_of_body (.cons (.heap _ _ rfl) (.cons (.tagged _ _ rfl) .nil)) rfl ?_
  rw [show applyIn.code = ClosureWorld.applyCode from ClosureWorld.apply_code]
  exact ClosureWorld.applies_last (address := address) (fixedArgs := fixedArgs)
    (values := [.tagged 0]) rfl (.cons (.fvar rfl) .nil) found Nat.zero_lt_one bounded
    (called _ rfl)

/-- `last []` returns. -/
theorem last_returns {applied : SourceCalls} {state : State} :
    ∃ later, BodyCall lastIn.primitives lastIn.globals lastIn.P lastIn.declaration lastIn.code
      applied [.tagged 0] state later (.tagged 0) := by
  refine call_of_body (.cons (.tagged _ _ rfl) .nil) rfl ?_
  rw [last_code]
  exact ⟨_, .return rfl⟩

/-- The arguments of the call: closures of `apply` and of `compose`, and the empty list. -/
abbrev arguments : List SourceValue := [.heap 3, .heap 2, .tagged 0]

/-- The heap of the caller: closures of `apply` at 0 and of `last` at 1, the closure
`compose apply last` at 2, which captured them (`ClosureWorld.capturing`), a second closure of
`apply` at 3, and at 4 a closure of `relay`, which is outside the world. -/
abbrev start : State :=
  (((ClosureWorld.capturing ``last ``compose).allocateClosure ``apply 2 []).1.allocateClosure
    ``relay 3 []).1

section Run

variable {program : CheckedProgram} (own : program.input.Contains ownFile)
  (other : program.input.Contains otherFile)
  (starts : ∃ memory, Global.initialMemory program.input = some memory)
  (gives : Source.Model.ForeignAnswers) (foreign : Nat → SourceCalls)

/-- The calls of the closures that the body of `f` applies, at the nesting depth `depth`: those of
its module, of the world and of the functions outside it (`foreign`). -/
abbrev appliedBy (f : RouteFunction) (depth : Nat) : SourceCalls :=
  gradedCalls f.primitives f.globals f.P f.built ((world own other starts gives).callsWith foreign) depth

/-- A run of the body of a function `g` of the world is a call of its closures. -/
theorem applied_of_member {f g : RouteFunction} (member : Member g)
    (elsewhere : g.declaration.name ∉ f.built) {depth : Nat} {values : List SourceValue}
    {state : State}
    (run :
      ∃ later, BodyCall g.primitives g.globals g.P g.declaration g.code
        (appliedBy own other starts gives foreign g depth) values state later (.tagged 0)) :
    ∃ later, appliedBy own other starts gives foreign f (depth + 1) g.declaration.name values state later
      (.tagged 0) := by
  obtain ⟨later, run⟩ := run
  refine ⟨later, .inl ⟨elsewhere, ?_⟩⟩
  rw [World.callsWith, worldCalls_succ]
  exact .inr ⟨_, ⟨g, member, rfl⟩, rfl, trivial, run⟩

/-- **The body of `compose` runs on `apply` and `compose apply last`**, at every nesting depth from
4 on and with any behavior `foreign` of the functions outside the world. Every closure that the
arguments reach is applied. -/
theorem compose_run (depth : Nat) :
    ∃ later, BodyCall composeIn.primitives composeIn.globals composeIn.P composeIn.declaration
      composeIn.code (appliedBy own other starts gives foreign composeIn (depth + 4)) arguments start
      later (.tagged 0) :=
  compose_calls rfl fun _ first =>
    applied_of_member own other starts gives foreign .apply (by decide +kernel) <|
      apply_calls (address := 2) (function := ``compose) (fixedArgs := [.heap 0, .heap 1])
        (by rw [first]; rfl) (by decide) fun _ second =>
        applied_of_member own other starts gives foreign .compose (by decide +kernel) <|
          compose_calls (by rw [second, first]; rfl) fun _ third =>
            applied_of_member own other starts gives foreign .apply (by decide +kernel) <|
              apply_calls (address := 1) (function := ``last) (fixedArgs := [])
                (by rw [third, second, first]; rfl) (by decide) fun _ _ =>
                applied_of_member own other starts gives foreign .last (by decide +kernel) last_returns

/-! ## What the arguments reach -/

/-- No function of the world stores closed terms, and no other thread stores a value while one runs. -/
theorem not_found {f : RouteFunction} (member : Member f) {value : SourceValue} :
    ¬ f.Finds value := by
  rintro (⟨_, stored⟩ | others)
  · cases member <;> cases stored
  · cases member <;> exact Source.Model.ForeignAnswers.not_stores id others

/-- **The arguments reach exactly the four closures of the call.** -/
theorem start_reaches {address : Address} :
    start.Reaches ((world own other starts gives).Roots composeIn arguments) address ↔ address < 4 := by
  constructor
  · intro reached
    induction reached with
    | root root =>
      rcases root with given | found | ⟨_, member, found⟩
      · simp only [List.mem_cons, CertiLean.Runtime.Value.heap.injEq, List.not_mem_nil, or_false,
          reduceCtorEq] at given
        rcases given with rfl | rfl <;> decide
      · exact (not_found .compose found).elim
      · exact (not_found member found).elim
    | @value address child object _ lookup held below =>
      match address, below with
      | 0, _ | 1, _ | 3, _ => cases lookup; cases held
      | 2, _ =>
        cases lookup
        simp only [HeapObject.initialClosure, Payload.values, List.mem_cons,
          CertiLean.Runtime.Value.heap.injEq, List.not_mem_nil, or_false] at held
        rcases held with rfl | rfl <;> decide
  · have captured : start.Reaches ((world own other starts gives).Roots composeIn arguments) 2 :=
      .root (.inl (List.mem_cons_of_mem _ List.mem_cons_self))
    intro below
    match address, below with
    | 0, _ => exact .value captured rfl List.mem_cons_self
    | 1, _ => exact .value captured rfl (List.mem_cons_of_mem _ List.mem_cons_self)
    | 2, _ => exact captured
    | 3, _ => exact .root (.inl List.mem_cons_self)

/-- **Every closure that the arguments reach is one of a function of the world.** -/
theorem start_closures :
    start.ClosuresOf ((world own other starts gives).Roots composeIn arguments)
      (world own other starts gives).Names := by
  intro address _ _ _ _ reached found closure
  have below := (start_reaches own other starts gives).mp reached
  rw [names_iff]
  match address, below with
  | 0, _ | 3, _ => cases found; cases closure; exact .inr (.inr (.inr rfl))
  | 1, _ => cases found; cases closure; exact .inr (.inl rfl)
  | 2, _ => cases found; cases closure; exact .inl rfl

/-- The heap has a closure of a function outside the world, which the arguments do not reach. -/
theorem relay_outside :
    start.heap 4 = some (.initialClosure ``relay 3 []) ∧ ¬ (world own other starts gives).Names ``relay ∧
      ¬ start.Reaches ((world own other starts gives).Roots composeIn arguments) 4 := by
  refine ⟨rfl, ?_, fun reached => Nat.lt_irrefl 4 ((start_reaches own other starts gives).mp reached)⟩
  rw [names_iff]
  decide

/-! ## The memory of the caller and the run in C -/

/-- **From every memory a later memory holds the heap of the caller**, under the counts and the tie,
and the C arguments are the pointers to the closures at 3 and 2 and the boxed empty list. -/
theorem start_ready {codes : Name → Concrete.Value} {strings : Prop}
    (applyCode : ∃ block offset, codes ``apply = .pointer block offset)
    (lastCode : ∃ block offset, codes ``last = .pointer block offset)
    (composeCode : ∃ block offset, codes ``compose = .pointer block offset)
    (relayCode : ∃ block offset, codes ``relay = .pointer block offset) (memory : Memory.State) :
    ∃ (allocation : BlockAllocation) (later : Memory.State),
      TieReady headerIds
          (RouteTie need codes strings
            (MpzGhost.withMalloc (BlockAllocation.entry memory.nextBlock) Heap.empty).headed
            (BlockAllocation.entry memory.nextBlock)) allocation start later ∧
        allocation.ArgumentsRelation arguments
          [.pointer (allocation.embedding 3) Offset.zero,
            .pointer (allocation.embedding 2) Offset.zero, .long (taggedWord 0)] := by
  have keeps := (RouteTie.step (need := need) (code := codes) (strings := strings)
    (projectionIds := headerIds) (entry := BlockAllocation.entry memory.nextBlock)
    (MpzGhost.withMalloc_framed (BlockAllocation.entry memory.nextBlock) Heap.empty).headed).closure
  have no_objects : allObjectValues [] := by simp [allObjectValues]
  obtain ⟨_, _, captured⟩ :=
    ClosureWorld.capturing_ready (strings := strings) applyCode lastCode composeCode memory
  obtain ⟨_, _, applyCode⟩ := applyCode
  obtain ⟨_, _, relayCode⟩ := relayCode
  obtain ⟨_, _, -, -, second⟩ := captured.exists_closure keeps (arity := 2) (fixedArgs := [])
    (targets := []) applyCode (by decide) (by decide) rfl nofun no_objects
  obtain ⟨allocation, later, -, -, ready⟩ := second.exists_closure keeps (arity := 3)
    (fixedArgs := []) (targets := []) relayCode (by decide) (by decide) rfl nofun no_objects
  have address : ∀ {address}, address < 5 → allocation.ValueRelation (.heap address)
      (.pointer (allocation.embedding address) Offset.zero) := fun below =>
    EmbeddedValueRelation.heap_iff.mpr ⟨ready.1.sourceNext_eq ▸ below, rfl⟩
  exact ⟨allocation, later, ready, .cons (address (by decide)) (.cons (address (by decide))
    (.cons { representation := .tagged 0 (by decide), allocated := trivial } .nil))⟩

/-- The base runtimes of the claims, with the contracts of the tables of standard externs at the
answers `gives` of foreign calls. -/
noncomputable abbrev base (gives : Source.Model.ForeignAnswers) (program : CheckedProgram) :
    MpzGhost → Runtime.Interface :=
  headerRouteBase (.tables gives) program

/-- The ghost of the big numbers at the entry `entry`, of a caller without big numbers. -/
noncomputable abbrev ghost (entry : BlockAllocation) : MpzGhost :=
  (MpzGhost.withMalloc entry Heap.empty).headed

/-- The runtime of the run in C, with the nesting depth `depth + 5`. -/
noncomputable abbrev runtime (gives : Source.Model.ForeignAnswers) (program : CheckedProgram)
    (depth : Nat) (entry : BlockAllocation) : Runtime.Interface :=
  nestedRouteBase program (base gives program) (depth + 5) (ghost entry)

/-- The cast of an object to the type of an object parameter changes nothing. -/
theorem object_cast {program : CheckedProgram} {runtime : Runtime.Interface} {memory : Memory.State}
    {value : Concrete.Value}
    (canonical : Scalar.CanonicalFor CertiLean.EndToEnd.objectType value) :
    (clightModel program runtime).cast value CertiLean.EndToEnd.objectType
      CertiLean.EndToEnd.objectType memory = some value :=
  Scalar.cast_canonical (Memory.scalarContext program.composites) (memory := memory) canonical

/-- **The C function of `compose` runs on callbacks from both C files**: its claim over all worlds
(`RouteFunction.RefinesOverWorlds`) at the world above, for the caller with the heap `start`. It
holds in every program that contains both C files, at every nesting depth, for every behavior of the
functions outside the world and any answers of foreign calls. -/
theorem compose_refines (depth : Nat) {codes : Name → Concrete.Value}
    (ownCodes : CodePointers program composeIn.context codes)
    (otherCodes : CodePointers program applyIn.context codes)
    (apart :
      ∀ depth ⦃name values state later result⦄, foreign depth name values state later result →
        ¬ (world own other starts gives).Names name)
    (entry : BlockAllocation) :
    ∃ later, ClightCallRunAtWarm
      (WithCounts 0 (RouteTie need codes (RouteStrings program) (ghost entry) entry))
      (fun _ _ _ => True) program (runtime gives program depth entry) headerIds composeIn.function
      (GeneratedValueType · composeIn.declaration.type) arguments start later (.tagged 0) := by
  obtain ⟨_, typed, _, _, bound, run, rfl⟩ := compose_run own other starts gives foreign depth
  have tables : ∀ {f : RouteFunction}, Member f → ∀ {reserved allocation memory},
      f.Tables program reserved allocation memory := by
    intro _ member _ _ _
    cases member <;> exact ⟨fun _ _ => nofun, nofun⟩
  exact ⟨_, compose.certified.refines_over_worlds.refines own.upToLocals starts
    (base := base gives program) (.base (fun on => absurd on (no_tables .compose)) program) extends_own
    (world own other starts gives) (world_closed own other starts gives)
    (world_closed own other starts gives .compose)
    codes (world_named own other starts gives ownCodes otherCodes) ownCodes (fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => tables .compose)
    (fun _ _ _ _ _ member => tables member) foreign apart (depth + 4) entry Heap.empty arguments
    start _ (.tagged 0) _ (start_closures own other starts gives) typed bound run⟩

end Run

/-- The common code map places the caller's heap and the three actual arguments. -/
theorem place_start {program : CheckedProgram} (own : program.input.Contains ownFile)
    (other : program.input.Contains otherFile) {codes : Name → Concrete.Value}
    (ownCodes : CodePointers program composeIn.context codes)
    (otherCodes : CodePointers program applyIn.context codes) (initial : Memory.State) :
    ∃ (allocation : BlockAllocation) (memory : Memory.State),
      TieReady headerIds
          (RouteTie need codes (RouteStrings program) (ghost (.entry initial.nextBlock))
            (.entry initial.nextBlock)) allocation start memory ∧
        allocation.ArgumentsRelation arguments
          [.pointer (allocation.embedding 3) Offset.zero,
            .pointer (allocation.embedding 2) Offset.zero, .long (taggedWord 0)] := by
  have pointer : ∀ {f : RouteFunction} {file : Clight.ProgramInput} {need : RouteConfig},
      f.CertifiedIn file need → program.input.Contains file → CodePointers program f.context codes →
        ∃ block offset, codes f.declaration.name = .pointer block offset :=
    fun certified contains pointers =>
      have ⟨_, _, code⟩ := certified.closureCode program contains.upToLocals codes pointers
      code.pointer
  exact start_ready
    (pointer relay.certified.callee.CertiLeanTest.Certify.ClosureWorld.apply.certified_in other
      otherCodes)
    (pointer compose.certified.callee.CertiLeanTest.Certify.Everywhere.last.certified_in own
      ownCodes)
    (pointer compose.certified.certified_in own ownCodes)
    (pointer relay.certified.certified_in other otherCodes) initial

/-- **There is a program with a run in C on callbacks from another C file.** The program contains
the C files of `compose` and of `apply`. From its initial memory a later memory holds the heap of
the caller, and there the C function of `compose` returns the boxed empty list to every caller, at
every nesting depth of the runtime from 5 on, for any answers of foreign calls. The theorem has no
premise. -/
theorem compose_runs (gives : Source.Model.ForeignAnswers) (depth : Nat) :
    ∃ program : CheckedProgram,
      (program.input.Contains ownFile ∧ program.input.Contains otherFile) ∧
        ∃ (initial memory : Memory.State) (allocation : BlockAllocation),
          Global.initialMemory program.input = some initial ∧
            AllocationStateRelation headerIds (fun _ => False) allocation start memory ∧
              ∀ caller locals temps continuation temporary,
                ∃ finalMemory traces,
                  ClightSemantics.Steps
                    (clightModel program (runtime gives program depth (.entry initial.nextBlock)))
                    (Clight1FunctionEntry program
                      (runtime gives program depth (.entry initial.nextBlock)))
                    (.calling (.internal composeIn.function)
                      [.pointer (allocation.embedding 3) Offset.zero,
                        .pointer (allocation.embedding 2) Offset.zero, .long (taggedWord 0)]
                      (.call (some temporary) caller locals temps continuation) memory)
                    traces
                    (.executing caller .skip continuation locals
                      (temps.set temporary (.long (taggedWord 0))) finalMemory) := by
  obtain ⟨program, ⟨own, other⟩, starts, codes, ownCodes, otherCodes⟩ := exists_program
  obtain ⟨initial, begun⟩ := id starts
  obtain ⟨allocation, memory, ready, related⟩ := place_start own other ownCodes otherCodes initial
  obtain ⟨_, run⟩ := compose_refines own other starts gives
    (fun _ name _ _ _ _ => ¬ (world own other starts gives).Names name) depth ownCodes otherCodes
    (fun _ _ _ _ _ _ => id) (.entry initial.nextBlock)
  refine ⟨program, ⟨own, other⟩, initial, memory, allocation, begun, ready.1,
    fun caller locals temps continuation temporary => ?_⟩
  obtain ⟨result, finalMemory, _, traces, steps, -, -, -, -, value, -⟩ :=
    run (fun _ => False) allocation memory _ caller locals temps continuation temporary ready.1
      ready.2 (fun _ => False.elim) trivial related
      (.cons (object_cast trivial) (.cons (object_cast trivial) (.cons (object_cast trivial) .nil)))
  obtain rfl : result = .long (taggedWord 0) := by
    cases value.representation
    rfl
  exact ⟨finalMemory, traces, steps⟩

/-! ## A C file that only declares the callback -/

/-- Captures its first argument in a closure of `apply`, a function of another Lean module. -/
def hold (f : List Nat → List Nat) (xs : List Nat) : (List Nat → List Nat) × List Nat :=
  (apply f, xs)

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere hold

/-- `hold` with the data of its claim. -/
noncomputable abbrev holdIn : RouteFunction := hold.certified.route_function

/-- The C file of `hold`. -/
noncomputable abbrev holdFile : Clight.ProgramInput := hold.certified.input.file

/-- The C name of `apply`. -/
noncomputable abbrev applySymbol : Clight.Ident :=
  relay.certified.callee.CertiLeanTest.Certify.ClosureWorld.apply.input.identifier

/-- **The C file of `hold` declares `apply`, and the other C file defines it.** -/
theorem apply_declared :
    (holdFile.definitions.lookup applySymbol).any (·.isExternalDeclaration) = true ∧
      (otherFile.definitions.lookup applySymbol).any (·.isInternal) = true := by
  decide +kernel

/-- **A program contains both C files.** Its function `apply` is the one of the other file. -/
theorem exists_program_hold :
    ∃ program : CheckedProgram,
      (program.input.Contains holdFile ∧ program.input.Contains otherFile) ∧
        (∃ memory, Global.initialMemory program.input = some memory) ∧
          ∃ codes, CodePointers program holdIn.context codes ∧
            CodePointers program applyIn.context codes := by
  obtain ⟨program, contains, starts, codes, named⟩ :=
    Closing.Input.exists_program [hold.certified.input, relay.certified.input]
      (List.cons_ne_nil _ _)
      (List.forall_mem_cons.mpr ⟨by kernel_rfl, List.forall_mem_singleton.mpr (by kernel_rfl)⟩)
      (List.pairwise_pair.mpr (by decide +kernel))
  exact ⟨program,
    ⟨contains _ List.mem_cons_self, contains _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
    starts, codes, named _ List.mem_cons_self,
    named _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- `hold` and the function that its closures call. -/
inductive HoldMember : RouteFunction → Prop
  | hold : HoldMember holdIn
  | apply : HoldMember applyIn

/-- Neither function calls a table of standard externs. -/
theorem hold_no_tables {f : RouteFunction} (member : HoldMember f) : f.externs.on ≠ true := by
  cases member <;> exact Bool.false_ne_true

/-- The world of the two functions in a program that contains both C files. -/
noncomputable def holdWorld {program : CheckedProgram} (own : program.input.Contains holdFile)
    (other : program.input.Contains otherFile)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    (gives : Source.Model.ForeignAnswers) :
    HeaderWorld need program (headerRouteBase (.tables gives) program) :=
  World.ofFiles starts (.base (fun _ => rfl) program) rfl HoldMember
    (fun _ member on => absurd on (hold_no_tables member)) fun
    | _, .hold => ⟨_, _, hold.certified.certified_in, own.upToLocals,
        ⟨fun _ => rfl, id, fun _ => rfl, id, id, id, id, id, id, id, id, id⟩, id⟩
    | _, .apply => ⟨_, _,
        relay.certified.callee.CertiLeanTest.Certify.ClosureWorld.apply.certified_in,
        other.upToLocals, .refl _⟩

/-- **The world is closed**: the module of `hold` partially applies only `apply`. -/
theorem holdWorld_closed {program : CheckedProgram} (own : program.input.Contains holdFile)
    (other : program.input.Contains otherFile)
    (starts : ∃ memory, Global.initialMemory program.input = some memory)
    (gives : Source.Model.ForeignAnswers) : (holdWorld own other starts gives).Closed := by
  intro _ member name applied
  cases member with
  | hold =>
    rw [show modulePaps holdIn.P = [``apply] by decide +kernel] at applied
    obtain rfl := List.mem_singleton.mp applied
    exact ⟨_, .apply, rfl⟩
  | apply =>
    rw [other_applied] at applied
    cases applied

/-! ## Rejections and axioms -/

/-- error: certilean_everywhere: with_members asks for a new certificate, and CertiLeanTest.Certify.ClosureWorld.relay.certified.refines exists -/
#guard_msgs in
certilean_everywhere relay with_members [last]

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms exists_program compose_refines compose_runs exists_program_hold holdWorld_closed

end CertiLeanTest.Certify.Everywhere

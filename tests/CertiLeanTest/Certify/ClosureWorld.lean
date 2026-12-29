/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.ApplicationDepth
import CertiLean.Tactic.Certify.Route.World
import CertiLean.Tactic.Certify.Report.ClosureRuns
import CertiLeanTest.Certify.CountedClosures
import CertiLeanTest.Heap.CountedJoins

/-!
# A world of two functions that apply closures of each other

`apply` applies its first argument, and `relay` applies its first argument to the second. So `relay`
may apply a closure of `apply`, and `apply` one of `relay`. `certilean relay` certifies both in one
module, and `certilean_world relay` states its claim over the closures of the two functions, with no
premise on closures.

* `relay_run` is a source run in which both applications happen: `relay apply (relay apply skip)`
  on the list `[7, 8]`, at every nesting depth from 3 on. `apply_run` is the call of `apply` in it.
* `meets`: the calls of the world meet the premise at one nesting depth, `RouteForeignClosuresAt`,
  at every depth and every code map with the pointers of the program.
* `fails`: they do not meet the premise at one relation for all depths, `RouteForeignClosures`, and no
  relation with the call of `apply_run` does (`fails_with`). At depth 0 no layer of the runtime has a
  rule for `lean_apply_1`, with which the C body of `apply` begins (`apply_first`). The memory of the
  proof holds the closures of the run under the counts and the tie of the route (`Holds.ready`).

`certilean_world` rejects a function whose module applies no closure. `CertiLeanTest.Certify.WorldAudit`
has the test of its audit.
-/

namespace CertiLeanTest.Certify.ClosureWorld

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Runtime
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete (CheckedProgram Memory.empty)
open CertiLean.CompCert.V318.Concrete.Runtime

/-! ## The two functions and their world -/

/-- Applies its first argument. -/
@[noinline] def apply (f : List Nat → List Nat) (xs : List Nat) : List Nat := f xs

/-- Applies its first argument to the second when the list has two elements or more. -/
def relay (g : (List Nat → List Nat) → List Nat → List Nat) (f : List Nat → List Nat) :
    List Nat → List Nat
  | [] => []
  | [_] => apply f []
  | _ :: _ :: xs => g f xs

/-- A function of no module here: a value for `relay` that no run applies. -/
def skip (xs : List Nat) : List Nat := xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean relay

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_world relay

/-- The switches of the tie of `relay`. -/
abbrev need : RouteNeeds :=
  { drops := true, closures := true, tags := true, scalars := false, arrays := false }

/-- The names of the projection functions in the header of the program. -/
abbrev projectionIds : ProjectionHeaderClight.Identifiers :=
  Concrete.Program.GeneratedMainInlineHeader.identifiers.projection

/-- The input of the certificate of `apply`. -/
noncomputable abbrev applyInput : Closing.Input :=
  relay.certified.callee.CertiLeanTest.Certify.ClosureWorld.apply.input

/-- The world of `relay` and `apply` over the runtime with nothing but the data layers. There is one over every runtime
with these layers (`RouteRuntime`), for the two functions call no function of the runtime with a contract. -/
noncomputable abbrev world : HeaderWorld need relay.certified.program
    (headerRouteBaseAt [] .none relay.certified.program) :=
  relay.certified.world _ (.least [] .none _)

/-- The declarations of the module. -/
noncomputable abbrev declarations : List (Decl .impure) :=
  [relay.certified.input, applyInput].map (·.declaration)

/-- The function table of the module. -/
noncomputable abbrev context : Direct.Context :=
  relay.certified.input.resolved.context relay.certified.input.runtime

/-- The claim of `relay` in every runtime with the data layers, over the closures of `relay` and `apply` that the bodies
get from anywhere: its only premise is on the code map. -/
example {base : MpzGhost → Concrete.Runtime.Interface} (runtime : RouteRuntime relay.certified.program base .none [])
    (codes : Name → Concrete.Value) (named : CodePointers relay.certified.program context codes)
    (depth : Nat) :
    RouteWarmModuleCallRefinesAt codes (.ofDecls declarations) need
      (nestedRouteBase relay.certified.program base (depth + 1))
      ((Source.Model.prims.withWarmCells
          (Closing.tablesStored [] [] fun _ => .erased)).withApplyClosure
        (MatchedApplyClosure
          (gradedCalls (Source.Model.prims.withWarmCells (Closing.tablesStored [] [] fun _ => .erased))
            (.ofDecls declarations) declarations [] (relay.certified.world base runtime).calls depth)))
      (Closing.TablesWarm [relay.certified.input, applyInput] relay.certified.program.input [] []
        fun _ => .erased)
      relay.certified.program projectionIds declarations relay.certified.function
      relay.certified.declaration relay.certified.code :=
  relay.certified.refines_world base runtime codes named depth

/-- The same at every memory reached from the initial memory of the program: no premise on closures and
none on the arguments. -/
example {base : MpzGhost → Concrete.Runtime.Interface} (runtime : RouteRuntime relay.certified.program base .none [])
    (codes : Name → Concrete.Value) (named : CodePointers relay.certified.program context codes)
    (depth : Nat) :
    ∃ held,
      CountedStaticReachedRunsAt codes relay.certified.program
        (fun entry entryHeap =>
          nestedRouteBase relay.certified.program base (depth + 1)
            (MpzGhost.withMalloc entry entryHeap).headed)
        projectionIds
        (((Source.Model.prims.withWarmCells
            (Closing.tablesStored [] [] fun _ => .erased)).withApplyClosure
          (MatchedApplyClosure
            (gradedCalls
              (Source.Model.prims.withWarmCells (Closing.tablesStored [] [] fun _ => .erased))
              (.ofDecls declarations) declarations [] (relay.certified.world base runtime).calls
              depth))).closeCallsAt
          (.ofDecls declarations) declarations)
        (nonvoidEntries relay.certified.declaration.params.toList) (fun _ => held)
        relay.certified.function relay.certified.declaration relay.certified.code :=
  ⟨_, relay.certified.refines_world_reached base runtime codes named depth⟩

-- The report finds the hypothesis on the runs of closures in the claims of `relay`, and none in those
-- over the world.
run_meta do
  let runs? (claim : Name) : MetaM (Option CertiLeanCertify.ClosureRuns) := do
    CertiLeanCertify.closureRuns? (← getConstInfo claim).type
  for claim in [``relay.certified.refines, ``relay.certified.refines_reached] do
    if (← runs? claim).isNone then throwError "{claim}: no hypothesis on closures"
  for claim in [``relay.certified.refines_world, ``relay.certified.refines_world_reached] do
    if let some runs ← runs? claim then throwError "{claim}: {runs.hypotheses}"

/-- The function of the world with the certificate input `input`. -/
noncomputable abbrev member (input : Closing.Input) : RouteFunction where
  context := context
  members := [relay.certified.input, applyInput]
  pointers := []
  cells := []
  value := fun _ => .erased
  globals := .ofDecls declarations
  built := []
  P := declarations
  function := input.function
  declaration := input.declaration
  code := input.code

theorem relay_mem : world.functions (member relay.certified.input) :=
  ⟨_, List.mem_cons_self .., by decide +kernel, _,
    relay.certified.ready.toCalleeEntryReady.value, _, rfl, rfl⟩

theorem apply_mem : world.functions (member applyInput) :=
  ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by decide +kernel, _,
    relay.certified.callee.CertiLeanTest.Certify.ClosureWorld.apply.ready.toCalleeEntryReady.value, _,
    rfl, rfl⟩

/-! ## A run in which each applies a closure of the other -/

/-- The recorded body of `relay`. -/
abbrev relayCode : Code .impure := body_of% relay

/-- The recorded body of `apply`. -/
abbrev applyCode : Code .impure := body_of% apply

theorem relay_code : relay.certified.input.code = relayCode := by kernel_rfl

theorem apply_code : applyInput.code = applyCode := by kernel_rfl

/-- The source model of the body of the function `f`, where `applied` gives the calls of closures. -/
noncomputable abbrev sourceOf (f : RouteFunction) (applied : SourceCalls) : RuntimeModel :=
  Runtime.model ((f.primitives.withApplyClosure (MatchedApplyClosure applied)).closeCallsAt f.globals
    f.P)

/-- The source model of the bodies of the world. -/
noncomputable abbrev source (applied : SourceCalls) : RuntimeModel :=
  sourceOf (member applyInput) applied

/-- The body of a function of the world runs from `arguments` and `state` to `result` and
`finalState`, where `applied` gives the calls of closures. -/
abbrev Runs (applied : SourceCalls) (input : Closing.Input) (arguments : List SourceValue)
    (state finalState : State) (result : SourceValue) : Prop :=
  BodyCall (member input).primitives (.ofDecls declarations) declarations input.declaration input.code
    applied arguments state finalState result

section Steps

variable {applied : SourceCalls} {joins : JoinEnv} {state : State} {x z : FVarId}
  {address : Address} {result : ExecResult (source applied)} {next : Code .impure}

/-- The decrement of the last reference to a closure without captured values frees it. -/
theorem release_step {function : Name} {arity : Nat} (read : state.read x = some (.heap address))
    (found : state.heap address = some (.initialClosure function arity []))
    (run : Exec (source applied) joins (state.eraseObject address) next result) :
    Exec (source applied) joins state (.dec x 1 false false none next) result :=
  .decrement (rt := source applied) read
    (.genericHeap rfl (.tail (.final found .singleThreaded rfl) (.refl _ _))) run

/-- The application of the last reference to a closure that misses the arguments `values` frees the
closure and calls its function, and the rest `rest` of the body goes on with the result: in the body of
any function `f`. -/
theorem applies_then {f : RouteFunction} {function binder : Name} {fixedArgs values : List SourceValue}
    {returned : SourceValue} {arguments : Array (Arg .impure)} {type : Expr} {rest : Code .impure}
    {later : State} {final : ExecResult (sourceOf f applied)}
    (read : state.read x = some (.heap address))
    (evaluated : EvalArgs (sourceOf f applied) state arguments.toList values)
    (found :
      state.heap address =
        some (.initialClosure function (fixedArgs.length + values.length) fixedArgs))
    (nonempty : 0 < values.length) (bounded : fixedArgs.length + values.length ≤ 16)
    (called : applied function (fixedArgs ++ values) (state.eraseObject address) later returned)
    (run : Exec (sourceOf f applied) joins (later.write z returned) rest final) :
    Exec (sourceOf f applied) joins state (.let ⟨z, binder, type, .fvar x arguments⟩ rest) final :=
  .letStep (rt := sourceOf f applied)
    (.closureApply read evaluated
      (.inl ⟨address, _, function, fixedArgs, rfl, found, rfl, rfl, nonempty, bounded, called⟩)) run

/-- `applies_then` when the body returns the result of the call. -/
theorem applies_last {f : RouteFunction} {function binder : Name} {fixedArgs values : List SourceValue}
    {returned : SourceValue} {arguments : Array (Arg .impure)} {type : Expr}
    (read : state.read x = some (.heap address))
    (evaluated : EvalArgs (sourceOf f applied) state arguments.toList values)
    (found :
      state.heap address =
        some (.initialClosure function (fixedArgs.length + values.length) fixedArgs))
    (nonempty : 0 < values.length) (bounded : fixedArgs.length + values.length ≤ 16)
    (called :
      ∃ later, applied function (fixedArgs ++ values) (state.eraseObject address) later returned) :
    ∃ later, Exec (sourceOf f applied) joins state
      (.let ⟨z, binder, type, .fvar x arguments⟩ (.return z)) (.returned returned later) := by
  obtain ⟨later, called⟩ := called
  exact ⟨_, applies_then read evaluated found nonempty bounded called
    (.return (show (later.write z returned).read z = some returned by
      simp [State.read, State.write]))⟩

end Steps

/-- The heap holds the value `relay apply skip` at the address 2, a closure with two captured
closures. -/
structure Holds (state : State) : Prop where
  apply : state.heap 0 = some (.initialClosure ``apply 2 [])
  skip : state.heap 1 = some (.initialClosure ``skip 1 [])
  relay : state.heap 2 = some (.initialClosure ``relay 3 [.heap 0, .heap 1])

/-- `relay apply skip []`: `relay` releases its two closures and returns the list, whatever `applied`
is. -/
theorem relay_nil {applied : SourceCalls} {state : State} (held : Holds state) :
    Runs applied relay.certified.input [.heap 0, .heap 1, .tagged 0] (state.eraseObject 2)
      (((state.eraseObject 2).eraseObject 1).eraseObject 0) (.tagged 0) := by
  unfold Runs
  rw [relay_code]
  exact ⟨.cons (.heap _ _ rfl) (.cons (.heap _ _ rfl) (.cons (.tagged _ _ rfl) .nil)), _, _, rfl,
    .cases (rt := source applied) rfl rfl rfl
      (release_step (address := 1) rfl held.skip
        (release_step (address := 0) rfl held.apply (.return rfl))), rfl⟩

/-- `apply (relay apply skip) []`: `apply` applies the closure of `relay`. -/
theorem apply_relay {applied : SourceCalls} {state : State} (held : Holds state)
    (called : ∀ entry, Holds entry →
      ∃ later, applied ``relay [.heap 0, .heap 1, .tagged 0] (entry.eraseObject 2) later
        (.tagged 0)) :
    ∃ later, Runs applied applyInput [.heap 2, .tagged 0] state later (.tagged 0) := by
  unfold Runs
  rw [apply_code]
  obtain ⟨_, run⟩ := applies_last (f := member applyInput) (applied := applied) (joins := .empty)
    (x := ⟨.num `_uniq 1⟩) (z := ⟨.num `_uniq 3⟩) (binder := .num `_x 3) (type := .const `tobj [])
    (state := ((Source.Model.enter state).write ⟨.num `_uniq 1⟩ (.heap 2)).write ⟨.num `_uniq 2⟩
      (.tagged 0))
    (address := 2) (fixedArgs := [.heap 0, .heap 1]) (arguments := #[.fvar ⟨.num `_uniq 2⟩]) rfl
    (.cons (.fvar rfl) .nil) held.relay Nat.zero_lt_one (Nat.le_of_ble_eq_true rfl)
    (called _ ⟨held.apply, held.skip, held.relay⟩)
  exact ⟨_, .cons (.heap _ _ rfl) (.cons (.tagged _ _ rfl) .nil), _, _, rfl, run, rfl⟩

/-- A list cell. -/
abbrev cell (head tail : SourceValue) : HeapObject :=
  .initialConstructor { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
    [head, tail]

/-- The heap of the value `outer apply inner` alone, for a function `inner` with one parameter and a
function `outer` with three: its closure at 2 captured the closures at 0 and 1. -/
abbrev capturing (inner outer : Name) : State :=
  (((State.empty.allocateClosure ``apply 2 []).1.allocateClosure inner 1 []).1.allocateClosure outer 3
    [.heap 0, .heap 1]).1

/-- The heap of `relay apply skip` alone. -/
abbrev closures : State := capturing ``skip ``relay

/-- That heap, a second closure of `apply` at the address 3 and the list `[7, 8]` at the address 5. -/
abbrev start : State :=
  (((closures.allocateClosure ``apply 2 []).1.allocate (cell (.tagged 8) (.tagged 0))).1.allocate
    (cell (.tagged 7) (.heap 4))).1

/-- `relay apply (relay apply skip) [7, 8]`: `relay` takes the list apart, frees its cells and applies
the closure of `apply`. -/
theorem relay_cons {applied : SourceCalls}
    (called : ∀ entry, Holds entry →
      ∃ later, applied ``apply [.heap 2, .tagged 0] entry later (.tagged 0)) :
    ∃ later, Runs applied relay.certified.input [.heap 3, .heap 2, .heap 5] start later
      (.tagged 0) := by
  unfold Runs
  rw [relay_code]
  suffices run : ∃ later, Exec (source applied) JoinEnv.empty
      ((((Source.Model.enter start).write ⟨.num `_uniq 4⟩ (.heap 3)).write ⟨.num `_uniq 5⟩
        (.heap 2)).write ⟨.num `_uniq 6⟩ (.heap 5)) relayCode (.returned (.tagged 0) later) by
    obtain ⟨_, run⟩ := run
    exact ⟨_, .cons (.heap _ _ rfl) (.cons (.heap _ _ rfl) (.cons (.heap _ _ rfl) .nil)), _, _, rfl,
      run, rfl⟩
  refine Exists.imp (fun _ run => .cases (rt := source applied) rfl rfl rfl run) ?_
  refine Exists.imp (fun _ run => .letStep (rt := source applied)
    (.objectProjection (rt := source applied) (object := .heap 5) rfl
      (ObjectProjection.constructor rfl rfl rfl)) run) ?_
  refine Exists.imp (fun _ run => .increment (rt := source applied) rfl
    (Increment.heap (address := 4) rfl) run) ?_
  refine Exists.imp (fun _ run => .decrement (rt := source applied) rfl
    (ReferenceDecrement.knownExclusive (address := 5) rfl rfl rfl rfl (Nat.le_refl 2)
      (.succ (.intro rfl rfl rfl (.tail (.tagged ..) (.refl ..)) rfl rfl rfl)
        (.succ (.intro rfl rfl rfl (.tail (.nonfinal rfl rfl) (.refl ..)) rfl rfl rfl)
          (.zero ..)))) run) ?_
  refine Exists.imp (fun _ run => .cases (rt := source applied) rfl rfl rfl run) ?_
  refine Exists.imp (fun _ run => .letStep (rt := source applied)
    (.objectProjection (rt := source applied) (object := .heap 4) rfl
      (ObjectProjection.constructor rfl rfl rfl)) run) ?_
  refine Exists.imp (fun _ run => .increment (rt := source applied) rfl
    (Increment.taggedChecked ..) run) ?_
  refine Exists.imp (fun _ run => .decrement (rt := source applied) rfl
    (ReferenceDecrement.knownExclusive (address := 4) rfl rfl rfl rfl (Nat.le_refl 2)
      (.succ (.intro rfl rfl rfl (.tail (.tagged ..) (.refl ..)) rfl rfl rfl)
        (.succ (.intro rfl rfl rfl (.tail (.tagged ..) (.refl ..)) rfl rfl rfl)
          (.zero ..)))) run) ?_
  exact applies_last (address := 3) (fixedArgs := []) rfl
    (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl Nat.zero_lt_two (Nat.le_of_ble_eq_true rfl)
    (called _ ⟨rfl, rfl, rfl⟩)

/-- **The world has the call `apply (relay apply skip) []` at every depth from 2 on**: `apply` applies
the closure of `relay`. -/
theorem apply_run (depth : Nat) {state : State} (held : Holds state) :
    ∃ later, world.calls (depth + 2) ``apply [.heap 2, .tagged 0] state later (.tagged 0) := by
  obtain ⟨later, run⟩ := apply_relay
    (applied := gradedCalls (member applyInput).primitives (.ofDecls declarations) declarations []
      world.calls (depth + 1)) held fun entry held =>
    ⟨_, .inl ⟨List.not_mem_nil, world.calls_succ.mpr
      ⟨_, relay_mem, rfl, trivial, relay_nil held⟩⟩⟩
  exact ⟨later, world.calls_succ.mpr ⟨_, apply_mem, rfl, trivial, run⟩⟩

/-- **The world has the call `relay apply (relay apply skip) [7, 8]` at every depth from 3 on**:
`relay` applies the closure of `apply`, and `apply` that of `relay`. -/
theorem relay_run (depth : Nat) :
    ∃ later, world.calls (depth + 3) ``relay [.heap 3, .heap 2, .heap 5] start later
      (.tagged 0) := by
  obtain ⟨later, run⟩ := relay_cons
    (applied := gradedCalls (member relay.certified.input).primitives (.ofDecls declarations)
      declarations [] world.calls (depth + 2)) fun entry held =>
    (apply_run depth held).imp fun _ run => .inl ⟨List.not_mem_nil, run⟩
  exact ⟨later, world.calls_succ.mpr ⟨_, relay_mem, rfl, trivial, run⟩⟩

/-! ## The world meets the premise at each depth -/

/-- The program has a code map with its pointers, which sends every other name to a pointer. -/
theorem exists_codes : ∃ codes, CodePointers relay.certified.program context codes ∧
    ∃ block offset, codes ``skip = .pointer block offset :=
  ⟨_, codePointers_codePointerMap _ _ fun _ => .pointer .one Concrete.Offset.zero, _, _, rfl⟩

/-- A code map with the pointers of the program has those of every function of the world. -/
theorem named {codes : Name → Concrete.Value}
    (pointers : CodePointers relay.certified.program context codes) : world.Named codes := by
  rintro _ ⟨_, _, _, _, _, _, _, rfl⟩
  exact pointers

/-- **The calls of the world meet the premise on closures at every depth.** -/
theorem meets {codes : Name → Concrete.Value}
    (pointers : CodePointers relay.certified.program context codes) (depth : Nat) :
    RouteForeignClosuresAt need (headerRouteBaseAt [] .none relay.certified.program)
      relay.certified.program projectionIds codes [] world.Tables
      (world.calls depth) depth :=
  world.closuresRun (named pointers) world.tables_transport world.tables_mono
    (fun _ _ _ held => held) depth

/-! ## It does not meet the premise at one relation for all depths -/

open ClosureApplicationRuntimeLayer (applyExternal applyOneArity) in
/-- The C body of `apply` begins with the call of `lean_apply_1`. -/
theorem apply_first : AppliesFirst relay.certified.program applyInput.function :=
  ⟨LP64ClightContext.sourceIdentifier "lean_apply_1",
    applyExternal LP64ClightContext.context applyOneArity,
    List.replicate 2 (RuntimeHeaderClight.objectPointerType LP64ClightContext.context),
    RuntimeHeaderClight.objectPointerType LP64ClightContext.context,
    Clight.defaultCallingConvention,
    ⟨relay.certified.input.programCertificate.definitionNamesNodup,
      relay.certified.input.inlineHeader_mem rfl (by kernel_rfl) rfl, by decide +kernel⟩,
    ⟨_, rfl⟩, by kernel_rfl⟩

/-- **From every memory a later memory holds the value `outer apply inner`** (`capturing`), under the
counts and the tie of the route. -/
theorem capturing_ready {codes : Name → Concrete.Value} {strings : Prop} {inner outer : Name}
    (applyCode : ∃ block offset, codes ``apply = .pointer block offset)
    (innerCode : ∃ block offset, codes inner = .pointer block offset)
    (outerCode : ∃ block offset, codes outer = .pointer block offset)
    (memory : Concrete.Memory.State) :
    ∃ (allocation : BlockAllocation) (later : Concrete.Memory.State),
      TieReady projectionIds
        (RouteTie need codes strings
          (MpzGhost.withMalloc (BlockAllocation.entry memory.nextBlock) Heap.empty).headed
          (BlockAllocation.entry memory.nextBlock))
        allocation (capturing inner outer) later := by
  obtain ⟨_, _, applyCode⟩ := applyCode
  obtain ⟨_, _, innerCode⟩ := innerCode
  obtain ⟨_, _, outerCode⟩ := outerCode
  have framed := MpzGhost.withMalloc_framed (BlockAllocation.entry memory.nextBlock) Heap.empty
  have keeps := (RouteTie.step (need := need) (code := codes) (strings := strings)
    (projectionIds := projectionIds) (entry := BlockAllocation.entry memory.nextBlock)
    framed.headed).closure
  have no_objects : allObjectValues [] := by simp [allObjectValues]
  obtain ⟨_, _, -, -, first⟩ := (RouteTie.ready_empty (projectionIds := projectionIds)
    memory).exists_closure keeps (arity := 2) (fixedArgs := []) (targets := []) applyCode (by decide)
      (by decide) rfl nofun no_objects
  obtain ⟨world, _, -, -, second⟩ := first.exists_closure keeps
    (arity := 1) (fixedArgs := []) (targets := []) innerCode (by decide) (by decide) rfl nofun
      no_objects
  have address : ∀ {address}, address < 2 → world.ValueRelation (.heap address)
      (.pointer (world.embedding address) Concrete.Offset.zero) := fun below =>
    EmbeddedValueRelation.heap_iff.mpr ⟨second.1.sourceNext_eq ▸ below, rfl⟩
  obtain ⟨later, _, -, -, third⟩ := second.exists_closure keeps
    (arity := 3) (fixedArgs := [.heap 0, .heap 1])
    (targets := [.pointer (world.embedding 0) .zero, .pointer (world.embedding 1) .zero])
    outerCode (by decide) (by decide) rfl
    (fun index _ _ field lookup => by
      match index with
      | 0 => cases field; cases lookup; exact address Nat.zero_lt_two
      | 1 => cases field; cases lookup; exact address Nat.one_lt_two
      | _ + 2 => cases field)
    (by simp [allObjectValues, Value.IsObject])
  exact ⟨later, _, third⟩

/-- **A memory holds the closures of the run**, under the counts and the tie of the route, with
C arguments for the call of `apply`. -/
theorem closures_ready {codes : Name → Concrete.Value} {strings : Prop}
    (apply : ∃ block offset, codes ``apply = .pointer block offset)
    (skip : ∃ block offset, codes ``skip = .pointer block offset)
    (relay : ∃ block offset, codes ``relay = .pointer block offset) :
    ∃ (entry allocation : BlockAllocation) (memory : Concrete.Memory.State)
      (values : List Concrete.Value),
      TieReady projectionIds
          (RouteTie need codes strings (MpzGhost.withMalloc entry Heap.empty).headed entry) allocation
          closures memory ∧
        allocation.ArgumentsRelation [.heap 2, .tagged 0] values :=
  have ⟨allocation, memory, ready⟩ := capturing_ready apply skip relay Memory.empty
  ⟨_, allocation, memory, _, ready,
    .cons (EmbeddedValueRelation.heap_iff.mpr ⟨ready.1.sourceNext_eq ▸ Nat.lt_succ_self 2, rfl⟩)
      (.cons { representation := .tagged 0 (by decide), allocated := trivial } .nil)⟩

/-- **No relation with the call `apply (relay apply skip) []` meets the premise at one relation for all
depths**, in any base runtime without a rule for `lean_apply_n` and at any code map with the pointers of
the program and a pointer for `skip`. -/
theorem fails_with {base : MpzGhost → Concrete.Runtime.Interface} (apart : WithoutApply base)
    {codes : Name → Concrete.Value}
    (pointers : CodePointers relay.certified.program context codes)
    (skip : ∃ block offset, codes ``skip = .pointer block offset) {call : SourceCalls}
    {later : State} (called : call ``apply [.heap 2, .tagged 0] closures later (.tagged 0)) :
    ¬ RouteForeignClosures need base relay.certified.program projectionIds codes [] call := by
  obtain ⟨_, _, _, _, ready, related⟩ := closures_ready
    ((world.certified apply_mem).pointer pointers) skip
    ((world.certified relay_mem).pointer pointers)
  -- The code comes from the certified world. The runtime without apply is arbitrary.
  obtain ⟨_, fixed, code⟩ := (world.certified apply_mem).closureCode codes pointers
  exact (apply_first.renameLocals fixed).not_foreignClosures world.tied apart List.not_mem_nil
    called code.found ready related

/-- **The calls of the world do not meet the premise at one relation for all depths**, at every depth
from 2 on: neither in the runtime that this module asks for nor in the one with every outcome. -/
theorem fails {codes : Name → Concrete.Value}
    (pointers : CodePointers relay.certified.program context codes)
    (skip : ∃ block offset, codes ``skip = .pointer block offset) (depth : Nat) :
    ∀ base ∈ [headerRouteBaseAt [] .none relay.certified.program,
        headerRouteBase .none relay.certified.program],
      ¬ RouteForeignClosures need base relay.certified.program projectionIds codes []
        (world.calls (depth + 2)) := by
  obtain ⟨_, called⟩ := apply_run depth (state := closures) ⟨rfl, rfl, rfl⟩
  rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
  · exact fails_with (headerRouteBaseAt_not_apply rfl .none _) pointers skip called
  · exact fails_with (headerRouteBase_not_apply .none _) pointers skip called

/-! ## Rejections -/

/-- error: certilean_world: CertiLeanTest.Certify.CountedClosures.addersOf.certified.refines is not the claim of the counted route for a module that applies closures -/
#guard_msgs in
certilean_world CountedClosures.addersOf

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms relay.certified.refines_world relay_run meets fails World.closuresRun
  World.not_foreignClosures

end CertiLeanTest.Certify.ClosureWorld

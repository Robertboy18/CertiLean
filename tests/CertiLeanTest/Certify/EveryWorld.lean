/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanTest.Certify.Everywhere
import CertiLean.EndToEnd.Closing.Closure.Certificates

/-!
# A world without the functions that a module builds closures of

`through g f xs` applies `g` to a closure of `call` that captures `f`. Its C file certifies `call`, so
`through` has its claim over every closed world of certified functions
(`EndToEnd.RouteFunction.RefinesOverEveryWorld`), also over one without `call`. The callback `apply`
is in the C file of `ClosureWorld`, and `final` in a third C file.

The module shows that the premises of this claim hold together, for a caller that runs
`through apply (call final) []`:

* `exists_program`: a program contains the three C files, has an initial memory and has a code map;
* `world`, `world_closed`, `call_outside`: the world of `apply` and `final`. It is closed, and `call`,
  of which `through` builds closures, is none of its functions;
* `start`, `start_closures`: the heap of the caller, with closures of `apply`, `final` and `call`;
* `through_run`: the source run, at every nesting depth from 4 on and with any behavior of all other
  functions. The function `apply` of the world applies the closure of `call` that `through` built,
  and `call` applies the one of the caller, which applies `final`;
* `start_ready`: a memory with this heap, from every memory, under the counts and the tie;
* `through_refines`: the C function of `through` runs from every such memory;
* `through_runs`: so there is a program with such a memory, and from there the C function of `through`
  returns to every caller. No premise is left.

`beyond` applies its argument to a closure of `apply`, which is in another C file. Its claim over every
closed world names this function, and the world of `apply` and `final` has it (`world_has_apply`).
`needed_world`: the certificates of the two functions alone give a closed world of a program, for the
one of `beyond` needs only `apply`, and the other one needs no function (`Callback.link`).

The second part is a run over the world without functions. `next f xs` applies `f` and builds a closure
of `keep`, which its C file certifies. The caller runs `next (keep []) []`, so the callback is a
closure of a function that the module of `next` builds closures of itself:

* `alone_roots`: over this world the condition on the caller is only about its arguments;
* `next_run`: the source run, which applies the callback;
* `next_runs`: from the initial memory of the program of the certificate a later memory holds the heap
  of the caller, and from there the C function of `next` returns the pointer to a closure. No premise
  is left.
-/

namespace CertiLeanTest.Certify.EveryWorld

open Lean
open Lean.Compiler.LCNF
open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Runtime
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws (Clight1FunctionEntry)
open CertiLean.CompCert.V318.Concrete.Runtime
open ClosureWorld (apply relay)
open Everywhere (applyIn headerIds need otherFile call_of_body apply_calls base ghost runtime
  object_cast)

/-! ## The functions and their claims -/

/-- Applies its first argument to the second. An exported function owns its parameters, so its
closures call this C function and no boxed version. -/
@[noinline, export certilean_test_every_world_call] def call (f : List Nat → List Nat)
    (xs : List Nat) : List Nat := f xs

/-- Applies `g` to a closure of `call` that captures `f`. -/
def through (g : (List Nat → List Nat) → List Nat → List Nat) (f : List Nat → List Nat)
    (xs : List Nat) : List Nat := g (call f) xs

/-- Applies `g` to a closure of `apply`, a function of another C file. -/
def beyond (g : (List Nat → List Nat) → List Nat) (f : List Nat → List Nat) : List Nat := g (apply f)

/-- Returns its argument. -/
@[noinline, export certilean_test_every_world_final] def final (xs : List Nat) : List Nat := xs

/-- info: #assert_axioms: checked 8, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere through

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere final

/-- info: #assert_axioms: checked 4, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere beyond

/-- The switches of the modules of `through` and `final`. -/
abbrev ownNeed : RouteConfig :=
  ({ drops := false, closures := true, tags := false, scalars := false, arrays := false } :
    RouteNeeds)

/-- The claim of `through` over every closed world. -/
example :
    through.certified.route_function.RefinesOverEveryWorld through.certified.input.whole ownNeed :=
  through.certified.refines_over_every_world

/-- The claim of `beyond` over every closed world that has `apply`: its C file does not certify this
function. -/
example :
    beyond.certified.route_function.RefinesOverEveryWorld beyond.certified.input.whole ownNeed
      [``apply] :=
  beyond.certified.refines_over_every_world

/-- `through` with the data of its claim. -/
noncomputable abbrev throughIn : RouteFunction := through.certified.route_function

/-- `call` with the data of its claim. -/
noncomputable abbrev callIn : RouteFunction :=
  through.certified.callee.CertiLeanTest.Certify.EveryWorld.call.route_function

/-- `final` with the data of its claim. -/
noncomputable abbrev finalIn : RouteFunction := final.certified.route_function

/-- The recorded body of `call`. -/
theorem call_code : callIn.code = body_of% call := by kernel_rfl

/-- The recorded body of `through`. -/
theorem through_code : throughIn.code = body_of% through := by kernel_rfl

/-- The recorded body of `final` returns its parameter. -/
theorem final_code : finalIn.code = body_of% final := by kernel_rfl

/-- `through` calls no table of standard externs. -/
theorem through_no_tables : throughIn.externs.on ≠ true := Bool.false_ne_true

/-- The C file of `through` and `call`. -/
noncomputable abbrev ownFile : Clight.ProgramInput := through.certified.input.file

/-- The C file of `final`. -/
noncomputable abbrev finalFile : Clight.ProgramInput := final.certified.input.file

/-- The module of `through` partially applies `call`. -/
theorem own_applied : modulePaps throughIn.P = [``call] := by decide +kernel

/-- `call` is a function that the module of `through` partially applies, with the data of its source
runs. -/
theorem call_built : throughIn.BuiltSource callIn.source :=
  have certified :=
    through.certified.callee.CertiLeanTest.Certify.EveryWorld.call.certified_in
  ⟨_, certified.declared, own_applied ▸ List.mem_singleton.mpr rfl, _, certified.isCode, rfl⟩

/-! ## One program and the world -/

/-- **A program contains the three C files**, has an initial memory and has one code map. -/
theorem exists_program :
    ∃ program : CheckedProgram,
      (program.input.Contains ownFile ∧ program.input.Contains otherFile ∧
          program.input.Contains finalFile) ∧
        (∃ memory, Global.initialMemory program.input = some memory) ∧
          ∃ codes, CodePointers program throughIn.context codes ∧
            CodePointers program applyIn.context codes ∧
              CodePointers program finalIn.context codes := by
  obtain ⟨program, contains, starts, codes, named⟩ :=
    Closing.Input.exists_program
      [through.certified.input, relay.certified.input, final.certified.input]
      (List.cons_ne_nil _ _)
      (List.forall_mem_cons.mpr ⟨by kernel_rfl, List.forall_mem_cons.mpr
        ⟨by kernel_rfl, List.forall_mem_singleton.mpr (by kernel_rfl)⟩⟩)
      (List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
        ⟨by decide +kernel, List.forall_mem_singleton.mpr (by decide +kernel)⟩,
        List.pairwise_pair.mpr (by decide +kernel)⟩)
  have second : relay.certified.input ∈
      [through.certified.input, relay.certified.input, final.certified.input] := .tail _ (.head _)
  have third : final.certified.input ∈
      [through.certified.input, relay.certified.input, final.certified.input] :=
    .tail _ (.tail _ (.head _))
  exact ⟨program, ⟨contains _ List.mem_cons_self, contains _ second, contains _ third⟩, starts, codes,
    named _ List.mem_cons_self, named _ second, named _ third⟩

/-- The tie has the switches of the modules of `through` and `final`. -/
theorem extends_own : need.Extends ownNeed :=
  ⟨⟨fun _ => rfl, id, fun _ => rfl, id, id, id, id, id, id, id, id, id⟩, id⟩

/-- The functions of the world, from two C files. -/
inductive Member : RouteFunction → Prop
  | apply : Member applyIn
  | final : Member finalIn

section World

variable {program : CheckedProgram} (other : program.input.Contains otherFile)
  (third : program.input.Contains finalFile)
  (starts : ∃ memory, Global.initialMemory program.input = some memory)
  (gives : Source.Model.ForeignAnswers)

/-- No function of the world calls a table of standard externs. -/
theorem no_tables {f : RouteFunction} (member : Member f) : f.externs.on ≠ true := by
  cases member <;> exact Bool.false_ne_true

/-- The world of `apply` and `final`, for any answers of foreign calls. -/
noncomputable def world : HeaderWorld need program (headerRouteBase (.tables gives) program) :=
  World.ofFiles starts (.base (fun _ => rfl) program) rfl Member
    (fun _ member on => absurd on (no_tables member)) fun
    | _, .apply => ⟨_, _,
        relay.certified.callee.CertiLeanTest.Certify.ClosureWorld.apply.certified_in,
        other.upToLocals, .refl _⟩
    | _, .final => ⟨_, _, final.certified.certified_in, third.upToLocals, extends_own⟩

/-- The names of the functions of the world. -/
theorem names_iff {name : Name} :
    (world other third starts gives).Names name ↔ name = ``apply ∨ name = ``final := by
  constructor
  · rintro ⟨_, member, rfl⟩
    cases member with
    | apply => exact .inl rfl
    | final => exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, .apply, rfl⟩
    · exact ⟨_, .final, rfl⟩

/-- **The world has `apply`**, which the claim of `beyond` asks for. -/
theorem world_has_apply :
    ∀ name ∈ [``apply], (world other third starts gives).Names name :=
  List.forall_mem_singleton.mpr ((names_iff other third starts gives).mpr (.inl rfl))

/-- **The world is closed**: its modules partially apply no function. -/
theorem world_closed : (world other third starts gives).Closed := by
  intro _ member
  cases member with
  | apply => rw [Everywhere.other_applied]; exact nofun
  | final => rw [show modulePaps finalIn.P = [] by decide +kernel]; exact nofun

/-- **The world does not have `call`**, a function that the module of `through` partially applies. So
the claim of `through` over all worlds (`RouteFunction.RefinesOverWorlds`) says nothing about it. -/
theorem call_outside :
    ``call ∈ modulePaps throughIn.P ∧ ¬ (world other third starts gives).Names ``call := by
  rw [own_applied, names_iff]
  decide

end World

/-- At the empty list, the default, `Certifies` says what it said before it had the list. -/
example (f : RouteFunction) (names : List Name) (file : Clight.ProgramInput) (need : RouteConfig) :
    f.Certifies names file need ↔
      (f.P.map (·.name)).Nodup ∧
        ∀ name ∈ names, ∃ function declaration code, declaration.name = name ∧
          RouteFunction.CertifiedIn { f with function, declaration, code } file need :=
  ⟨fun certifies => ⟨certifies.nodup, fun name listed =>
      (certifies.certified name listed).resolve_left List.not_mem_nil⟩,
    fun ⟨nodup, certified⟩ =>
      ⟨nodup, fun _ _ => List.not_mem_nil, fun name listed => .inr (certified name listed)⟩⟩

/-- `beyond` and the function that its certificate needs. -/
inductive Needed : RouteFunction → Prop
  | beyond : Needed beyond.certified.route_function
  | apply : Needed applyIn

/-- This caller builds a closure from another module. -/
private noncomputable def beyondCallback : Callback :=
  .ofClaims beyond.certified.input beyond.certified.certified_in beyond.certified.certifies_built

/-- The certificate of `apply` comes from `relay`'s file. -/
private noncomputable def applyCallback : Callback :=
  .ofClaims relay.certified.input
    relay.certified.callee.CertiLeanTest.Certify.ClosureWorld.apply.certified_in
    (relay.certified.certifies_built.member _ _ _)

/-- The check rejects an unresolved callback. -/
example : Callback.check [beyondCallback] = false := by kernel_rfl

/-- The union of the two files supplies exactly the required switches. -/
example : Callback.switches [beyondCallback, applyCallback] = need := by kernel_rfl

/-- **The certificates of `beyond` and `apply` give a closed world** of a program that contains their C
files and has an initial memory, for any answers of foreign calls. -/
theorem needed_world (gives : Source.Model.ForeignAnswers) :
    ∃ program : CheckedProgram, (∃ memory, Global.initialMemory program.input = some memory) ∧
      ∃ w : HeaderWorld need program (headerRouteBase (.tables gives) program),
        w.Closed ∧ ∀ ⦃f⦄, Needed f → w.functions f := by
  obtain ⟨program, starts, _, _, w, closed, cert⟩ :=
    Callback.link [beyondCallback, applyCallback] (List.cons_ne_nil _ _) (by kernel_rfl) (by kernel_rfl)
      (List.pairwise_pair.mpr (by decide +kernel)) (.tables gives)
      (List.forall_mem_cons.mpr ⟨fun h => absurd h Bool.false_ne_true,
        List.forall_mem_singleton.mpr fun h => absurd h Bool.false_ne_true⟩)
      (by kernel_rfl) (headerRouteBase (.tables gives))
      (fun p => RouteRuntime.base (fun _ => rfl) p)
  exact ⟨program, starts, w, closed, fun
    | _, .beyond => (cert _ List.mem_cons_self).1
    | _, .apply => (cert _ (List.mem_cons_of_mem _ List.mem_cons_self)).1⟩

/-! ## The source run -/

/-- `call f []` at the last reference to a closure `f` that misses one argument calls the function of
`f`. -/
theorem call_calls {applied : SourceCalls} {state : State} {address : Address} {function : Name}
    {fixedArgs : List SourceValue}
    (found :
      state.heap address = some (.initialClosure function (fixedArgs.length + 1) fixedArgs))
    (bounded : fixedArgs.length + 1 ≤ 16)
    (called :
      ∀ entry : State, entry.heap = state.heap.erase address →
        ∃ later, applied function (fixedArgs ++ [.tagged 0]) entry later (.tagged 0)) :
    ∃ later, BodyCall callIn.primitives callIn.globals callIn.P callIn.declaration callIn.code
      applied [.heap address, .tagged 0] state later (.tagged 0) := by
  refine call_of_body (.cons (.heap _ _ rfl) (.cons (.tagged _ _ rfl) .nil)) rfl ?_
  rw [call_code]
  exact ClosureWorld.applies_last (address := address) (fixedArgs := fixedArgs)
    (values := [.tagged 0]) rfl (.cons (.fvar rfl) .nil) found Nat.zero_lt_one bounded
    (called _ rfl)

/-- `final []` returns. -/
theorem final_returns {applied : SourceCalls} {state : State} :
    ∃ later, BodyCall finalIn.primitives finalIn.globals finalIn.P finalIn.declaration finalIn.code
      applied [.tagged 0] state later (.tagged 0) := by
  refine call_of_body (.cons (.tagged _ _ rfl) .nil) rfl ?_
  rw [final_code]
  exact ⟨_, .return rfl⟩

/-- The arguments of the call: closures of `apply` and of `call`, and the empty list. -/
abbrev arguments : List SourceValue := [.heap 0, .heap 2, .tagged 0]

/-- The heap of the caller: closures of `apply` at 0 and of `final` at 1, and at 2 the closure
`call final`, of a function outside the world. -/
abbrev start : State :=
  (((State.empty.allocateClosure ``apply 2 []).1.allocateClosure ``final 1 []).1.allocateClosure
    ``call 2 [.heap 1]).1

/-- `through apply (call final) []` allocates the closure `call (call final)` at 3 and applies `apply`
to it. -/
theorem through_calls {applied : SourceCalls}
    (called :
      ∀ entry : State, entry.heap = (start.allocateClosure ``call 2 [.heap 2]).1.heap.erase 0 →
        ∃ later, applied ``apply [.heap 3, .tagged 0] entry later (.tagged 0)) :
    ∃ later, BodyCall throughIn.primitives throughIn.globals throughIn.P throughIn.declaration
      throughIn.code applied arguments start later (.tagged 0) := by
  refine call_of_body
    (.cons (.heap _ _ rfl) (.cons (.heap _ _ rfl) (.cons (.tagged _ _ rfl) .nil))) rfl ?_
  rw [through_code]
  refine Exists.imp (fun _ run => .letStep (rt := ClosureWorld.sourceOf throughIn applied)
    (.partialApply (.cons (.fvar rfl) .nil) (closurePartialApply_iff.mpr
      ⟨2, by decide +kernel, Nat.one_lt_two, List.forall_mem_singleton.mpr trivial, rfl, rfl⟩))
    run) ?_
  exact ClosureWorld.applies_last (address := 0) (fixedArgs := [])
    (values := [.heap 3, .tagged 0]) rfl (.cons (.fvar rfl) (.cons (.fvar rfl) .nil)) rfl
    Nat.zero_lt_two (Nat.le_of_ble_eq_true rfl) (called _ rfl)

section Run

variable {program : CheckedProgram} (own : program.input.Contains ownFile)
  (other : program.input.Contains otherFile) (third : program.input.Contains finalFile)
  (starts : ∃ memory, Global.initialMemory program.input = some memory)
  (gives : Source.Model.ForeignAnswers) (foreign : Nat → SourceCalls)

/-- The calls of the closures that the body of `f` applies, at the nesting depth `depth`: those of
its module, of the world, of `call`, and of all other functions (`foreign`). -/
abbrev appliedBy (f : RouteFunction) (depth : Nat) : SourceCalls :=
  gradedCalls f.primitives f.globals f.P f.built
    ((world other third starts gives).callsBeside throughIn foreign) depth

/-- A run of the body of a function `g`, one of the world or `call`, is a call of its closures by a
function `f` whose module does not build them. -/
theorem applied_of_source {f g : RouteFunction} (source : Member g ∨ throughIn.BuiltSource g.source)
    (elsewhere : g.declaration.name ∉ f.built) {depth : Nat} {values : List SourceValue}
    {state : State}
    (run :
      ∃ later, BodyCall g.primitives g.globals g.P g.declaration g.code
        (appliedBy other third starts gives foreign g depth) values state later (.tagged 0)) :
    ∃ later, appliedBy other third starts gives foreign f (depth + 1) g.declaration.name values state later
      (.tagged 0) := by
  obtain ⟨later, run⟩ := run
  refine ⟨later, .inl ⟨elsewhere, ?_⟩⟩
  rw [World.callsBeside, worldCalls_succ]
  exact .inr ⟨_, source.imp_left fun member => ⟨g, member, rfl⟩, rfl, trivial, run⟩

/-- A run of the body of `call` is a call of its closures by `call`, whose module builds them. -/
theorem applied_of_call {depth : Nat} {values : List SourceValue} {state : State}
    (run :
      ∃ later, BodyCall callIn.primitives callIn.globals callIn.P callIn.declaration callIn.code
        (appliedBy other third starts gives foreign callIn depth) values state later (.tagged 0)) :
    ∃ later, appliedBy other third starts gives foreign callIn (depth + 1) ``call values state later
      (.tagged 0) :=
  have certified :=
    through.certified.callee.CertiLeanTest.Certify.EveryWorld.call.certified_in
  run.imp fun _ run => .inr ⟨by decide +kernel, trivial, _, certified.declared, rfl, _,
    certified.isCode, run⟩

/-- **The body of `through` runs on `apply` and `call final`**, at every nesting depth from 4 on and
with any behavior `foreign` of the functions outside the world and the module. -/
theorem through_run (depth : Nat) :
    ∃ later, BodyCall throughIn.primitives throughIn.globals throughIn.P throughIn.declaration
      throughIn.code (appliedBy other third starts gives foreign throughIn (depth + 4)) arguments start
      later (.tagged 0) :=
  through_calls fun _ first =>
    applied_of_source other third starts gives foreign (.inl .apply) (by decide +kernel) <|
      apply_calls (address := 3) (function := ``call) (fixedArgs := [.heap 2])
        (by rw [first]; rfl) (by decide) fun _ second =>
        applied_of_source other third starts gives foreign (.inr call_built) (by decide +kernel) <|
          call_calls (address := 2) (function := ``call) (fixedArgs := [.heap 1])
            (by rw [second, first]; rfl) (by decide) fun _ third_ =>
            applied_of_call other third starts gives foreign <|
              call_calls (address := 1) (function := ``final) (fixedArgs := [])
                (by rw [third_, second, first]; rfl) (by decide) fun _ _ =>
                applied_of_source other third starts gives foreign (.inl .final) (by decide +kernel)
                  final_returns

/-- **Every closure in the heap of the caller is one of a function of the world or of `call`.** -/
theorem start_closures :
    start.ClosuresOf ((world other third starts gives).Roots throughIn arguments)
      fun name => (world other third starts gives).Names name ∨ name ∈ modulePaps throughIn.P := by
  intro address _ _ _ _ _ found closure
  rw [names_iff, own_applied]
  match address with
  | 0 => cases found; cases closure; exact .inl (.inl rfl)
  | 1 => cases found; cases closure; exact .inl (.inr rfl)
  | 2 => cases found; cases closure; exact .inr (List.mem_singleton.mpr rfl)
  | _ + 3 => cases found

/-! ## The memory of the caller and the run in C -/

/-- A function that may be called through its closures has a code pointer. -/
theorem pointer_of_certified {program : CheckedProgram} {f : RouteFunction}
    {file : Clight.ProgramInput} {need : RouteConfig} (certified : f.CertifiedIn file need)
    (contains : program.input.Contains file) {codes : Name → Concrete.Value}
    (pointers : CodePointers program f.context codes) :
    ∃ block offset, codes f.declaration.name = .pointer block offset :=
  have ⟨_, _, code⟩ := certified.closureCode program contains.upToLocals codes pointers
  code.pointer

/-- **From every memory a later memory holds the heap of the caller**, under the counts and the tie,
and the C arguments are the pointers to the closures at 0 and 2 and the boxed empty list. -/
theorem start_ready {codes : Name → Concrete.Value} {strings : Prop}
    (applyCode : ∃ block offset, codes ``apply = .pointer block offset)
    (finalCode : ∃ block offset, codes ``final = .pointer block offset)
    (callCode : ∃ block offset, codes ``call = .pointer block offset) (memory : Memory.State) :
    ∃ (allocation : BlockAllocation) (later : Memory.State),
      TieReady headerIds
          (RouteTie need codes strings
            (MpzGhost.withMalloc (BlockAllocation.entry memory.nextBlock) Heap.empty).headed
            (BlockAllocation.entry memory.nextBlock)) allocation start later ∧
        allocation.ArgumentsRelation arguments
          [.pointer (allocation.embedding 0) Offset.zero,
            .pointer (allocation.embedding 2) Offset.zero, .long (taggedWord 0)] := by
  obtain ⟨_, _, applyCode⟩ := applyCode
  obtain ⟨_, _, finalCode⟩ := finalCode
  obtain ⟨_, _, callCode⟩ := callCode
  have keeps := (RouteTie.step (need := need) (code := codes) (strings := strings)
    (projectionIds := headerIds) (entry := BlockAllocation.entry memory.nextBlock)
    (MpzGhost.withMalloc_framed (BlockAllocation.entry memory.nextBlock) Heap.empty).headed).closure
  have no_objects : allObjectValues [] := by simp [allObjectValues]
  obtain ⟨_, _, -, -, first⟩ := (RouteTie.ready_empty (projectionIds := headerIds)
    memory).exists_closure keeps (arity := 2) (fixedArgs := []) (targets := []) applyCode (by decide)
      (by decide) rfl nofun no_objects
  obtain ⟨before, _, -, -, second⟩ := first.exists_closure keeps (arity := 1) (fixedArgs := [])
    (targets := []) finalCode (by decide) (by decide) rfl nofun no_objects
  obtain ⟨allocation, later, -, -, ready⟩ := second.exists_closure keeps (arity := 2)
    (fixedArgs := [.heap 1]) (targets := [.pointer (before.embedding 1) .zero]) callCode (by decide)
    (by decide) rfl
    (fun index _ _ field lookup => by
      match index with
      | 0 =>
        cases field
        cases lookup
        exact EmbeddedValueRelation.heap_iff.mpr ⟨second.1.sourceNext_eq ▸ Nat.one_lt_two, rfl⟩
      | _ + 1 => cases field)
    (by simp [allObjectValues, Value.IsObject])
  have address : ∀ {address}, address < 3 → allocation.ValueRelation (.heap address)
      (.pointer (allocation.embedding address) Offset.zero) := fun below =>
    EmbeddedValueRelation.heap_iff.mpr ⟨ready.1.sourceNext_eq ▸ below, rfl⟩
  exact ⟨allocation, later, ready, .cons (address (by decide)) (.cons (address (by decide))
    (.cons { representation := .tagged 0 (by decide), allocated := trivial } .nil))⟩

include own in
/-- **The C function of `through` runs on callbacks of the world and closures of `call`**: its claim
over every closed world, at the world of `apply` and `final`, which does not have `call`. It holds in
every program that contains the three C files, at every nesting depth and for every behavior of all
other functions. -/
theorem through_refines (depth : Nat) {codes : Name → Concrete.Value}
    (ownCodes : CodePointers program throughIn.context codes)
    (otherCodes : CodePointers program applyIn.context codes)
    (finalCodes : CodePointers program finalIn.context codes)
    (apart :
      ∀ depth ⦃name values state later result⦄, foreign depth name values state later result →
        ¬ ((world other third starts gives).Names name ∨ name ∈ modulePaps throughIn.P))
    (entry : BlockAllocation) :
    ∃ later, ClightCallRunAtWarm
      (WithCounts 0 (RouteTie need codes (RouteStrings program) (ghost entry) entry))
      (fun _ _ _ => True) program (runtime gives program depth entry) headerIds throughIn.function
      (GeneratedValueType · throughIn.declaration.type) arguments start later (.tagged 0) := by
  obtain ⟨_, typed, _, _, bound, run, rfl⟩ := through_run other third starts gives foreign depth
  exact ⟨_, through.certified.refines_over_every_world.refines own.upToLocals starts
    (base := base gives program) (.base (fun on => absurd on through_no_tables) program) extends_own
    (world other third starts gives)
    (world_closed other third starts gives) nofun codes
    (by
      intro _ member
      cases member with
      | apply => exact otherCodes
      | final => exact finalCodes)
    ownCodes (fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => ⟨fun _ _ => nofun, nofun⟩)
    (fun _ _ _ _ _ member => by cases member <;> exact ⟨fun _ _ => nofun, nofun⟩) foreign apart
    (depth + 4) entry Heap.empty arguments start _ (.tagged 0) _ (start_closures other third starts gives)
    typed bound run⟩

end Run

/-- **There is a program with such a run in C.** It contains the three C files, from its initial memory
a later memory holds the heap of the caller and its arguments, and there the C function of `through`
returns the boxed empty list to every caller, at every nesting depth of the runtime from 5 on and for
any answers of foreign calls. No premise is left. -/
theorem through_runs (gives : Source.Model.ForeignAnswers) (depth : Nat) :
    ∃ program : CheckedProgram,
      (program.input.Contains ownFile ∧ program.input.Contains otherFile ∧
          program.input.Contains finalFile) ∧
        ∃ (initial memory : Memory.State) (allocation : BlockAllocation),
          Global.initialMemory program.input = some initial ∧
            AllocationStateRelation headerIds (fun _ => False) allocation start memory ∧
              ∀ caller locals temps continuation temporary,
                ∃ finalMemory traces,
                  ClightSemantics.Steps
                    (clightModel program (runtime gives program depth (.entry initial.nextBlock)))
                    (Clight1FunctionEntry program
                      (runtime gives program depth (.entry initial.nextBlock)))
                    (.calling (.internal throughIn.function)
                      [.pointer (allocation.embedding 0) Offset.zero,
                        .pointer (allocation.embedding 2) Offset.zero, .long (taggedWord 0)]
                      (.call (some temporary) caller locals temps continuation) memory)
                    traces
                    (.executing caller .skip continuation locals
                      (temps.set temporary (.long (taggedWord 0))) finalMemory) := by
  obtain ⟨program, ⟨own, other, third⟩, starts, codes, ownCodes, otherCodes, finalCodes⟩ :=
    exists_program
  obtain ⟨initial, begun⟩ := id starts
  obtain ⟨allocation, memory, ready, related⟩ := start_ready (strings := RouteStrings program)
    (pointer_of_certified
      relay.certified.callee.CertiLeanTest.Certify.ClosureWorld.apply.certified_in other otherCodes)
    (pointer_of_certified final.certified.certified_in third finalCodes)
    (pointer_of_certified through.certified.callee.CertiLeanTest.Certify.EveryWorld.call.certified_in
      own ownCodes) initial
  obtain ⟨_, run⟩ := through_refines own other third starts gives
    (fun _ name _ _ _ _ =>
      ¬ ((world other third starts gives).Names name ∨ name ∈ modulePaps throughIn.P))
    depth ownCodes otherCodes finalCodes (fun _ _ _ _ _ _ => id) (.entry initial.nextBlock)
  refine ⟨program, ⟨own, other, third⟩, initial, memory, allocation, begun, ready.1,
    fun caller locals temps continuation temporary => ?_⟩
  obtain ⟨result, finalMemory, _, traces, steps, -, -, -, -, value, -⟩ :=
    run (fun _ => False) allocation memory _ caller locals temps continuation temporary ready.1
      ready.2 (fun _ => False.elim) trivial related
      (.cons (object_cast trivial) (.cons (object_cast trivial) (.cons (object_cast trivial) .nil)))
  obtain rfl : result = .long (taggedWord 0) := by
    cases value.representation
    rfl
  exact ⟨finalMemory, traces, steps⟩

/-! ## A run over the world without functions -/

/-- A step of a computation on lists. -/
structure Step where
  /-- What the step does. -/
  run : List Nat → List Nat

/-- Returns its second list, and its first one when the second is empty. An exported function owns its
parameters, so its closures call this C function and no boxed version. -/
@[noinline, export certilean_test_every_world_keep] def keep (ys : List Nat) : List Nat → List Nat
  | [] => ys
  | x :: xs => x :: xs

/-- Applies `f` and builds a closure of `keep` that captures the result. -/
def next (f : List Nat → List Nat) (xs : List Nat) : Step := ⟨keep (f xs)⟩

/-- info: #assert_axioms: checked 8, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_everywhere next

/-- `next` with the data of its claim. -/
noncomputable abbrev nextIn : RouteFunction := next.certified.route_function

/-- `keep` with the data of its claim. -/
noncomputable abbrev keepIn : RouteFunction :=
  next.certified.callee.CertiLeanTest.Certify.EveryWorld.keep.route_function

/-- `next` calls no table of standard externs. -/
theorem next_no_tables : nextIn.externs.on ≠ true := Bool.false_ne_true

/-- The recorded body of `next`. -/
theorem next_code : nextIn.code = body_of% next := by kernel_rfl

/-- The recorded body of `keep`. -/
theorem keep_code : keepIn.code = body_of% keep := by kernel_rfl

/-- The switches of the module of `next`. -/
abbrev nextNeed : RouteConfig :=
  ({ drops := true, closures := true, tags := true, scalars := false, arrays := false } :
    RouteNeeds)

/-- The program of the certificate of `next`. -/
noncomputable abbrev nextProgram : CheckedProgram := next.certified.input.program

/-- The module of `next` partially applies `keep`. -/
theorem next_applied : modulePaps nextIn.P = [``keep] := by decide +kernel

/-- **The world without functions**, in the program of the certificate of `next`. -/
noncomputable def alone (gives : Source.Model.ForeignAnswers) :
    World nextNeed (base gives nextProgram) nextProgram headerIds :=
  World.ofFiles next.certified.input.initialMemory_exists
    (.base (externs := .tables gives) (fun _ => rfl) nextProgram) rfl (fun _ => False)
    (fun {_} member => member.elim) (fun {_} member => member.elim)
    (fun {_} member => member.elim)

/-- **Over the world without functions the condition on the caller is only about its arguments**: the
module of `next` reads no closed terms, and it calls no function at which other threads act. -/
theorem alone_roots {gives : Source.Model.ForeignAnswers} {values : List SourceValue}
    {value : SourceValue} : (alone gives).Roots nextIn values value ↔ value ∈ values := by
  refine ⟨?_, .inl⟩
  rintro (given | (stored | others) | ⟨_, member, _⟩)
  · exact given
  · exact (RouteFunction.not_stored rfl rfl stored).elim
  · exact (Source.Model.ForeignAnswers.not_stores id others).elim
  · exact member.elim

/-- The heap of the caller: the closure `keep []` at 0. -/
abbrev first : State := (State.empty.allocateClosure ``keep 2 [.tagged 0]).1

/-- `keep [] []` returns. -/
theorem keep_returns {applied : SourceCalls} {state : State} :
    ∃ later, BodyCall keepIn.primitives keepIn.globals keepIn.P keepIn.declaration keepIn.code
      applied [.tagged 0, .tagged 0] state later (.tagged 0) := by
  refine call_of_body (.cons (.tagged _ _ rfl) (.cons (.tagged _ _ rfl) .nil)) rfl ?_
  rw [keep_code]
  exact ⟨_, .cases (rt := ClosureWorld.sourceOf keepIn applied) rfl rfl rfl (.return rfl)⟩

/-- `call_of_body` for a body that returns an object. -/
theorem object_of_body {f : RouteFunction} {applied : SourceCalls} {arguments : List SourceValue}
    {state entryState : State}
    (typed : ParametersTyped f.declaration.params.toList arguments)
    (bound :
      bindParams (ClosureWorld.sourceOf f applied) f.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (run :
      ∃ address later, Exec (ClosureWorld.sourceOf f applied) .empty entryState f.code
        (.returned (.heap address) later)) :
    ∃ later address, BodyCall f.primitives f.globals f.P f.declaration f.code applied arguments state
      later (.heap address) :=
  let ⟨address, run⟩ := run
  (call_of_body typed bound run).imp fun _ run => ⟨address, run⟩

/-- **The body of `next` runs on the callback `keep []`**, which it applies, at every nesting depth from
1 on, whatever the closures of all other functions do (`calls`). It returns a closure. -/
theorem next_run (calls : Nat → SourceCalls) (depth : Nat) :
    ∃ later address, BodyCall nextIn.primitives nextIn.globals nextIn.P nextIn.declaration nextIn.code
      (gradedCalls nextIn.primitives nextIn.globals nextIn.P nextIn.built calls (depth + 1))
      [.heap 0, .tagged 0] first later (.heap address) := by
  have certified := next.certified.callee.CertiLeanTest.Certify.EveryWorld.keep.certified_in
  have called (entry : State) :
      ∃ later, gradedCalls nextIn.primitives nextIn.globals nextIn.P nextIn.built calls (depth + 1)
        ``keep [.tagged 0, .tagged 0] entry later (.tagged 0) :=
    keep_returns.imp fun _ run =>
      .inr ⟨by decide +kernel, trivial, _, certified.declared, rfl, _, certified.isCode, run⟩
  refine object_of_body (.cons (.heap _ _ rfl) (.cons (.tagged _ _ rfl) .nil)) rfl ?_
  rw [next_code]
  exact (called _).elim fun _ called => ⟨_, _, ClosureWorld.applies_then (address := 0)
    (fixedArgs := [.tagged 0]) (values := [.tagged 0]) rfl (.cons (.fvar rfl) .nil) rfl Nat.zero_lt_one
    (Nat.le_of_ble_eq_true rfl) called
    (.letStep (rt := ClosureWorld.sourceOf nextIn _)
      (.partialApply (.cons (.fvar rfl) .nil) (closurePartialApply_iff.mpr
        ⟨2, by decide +kernel, Nat.one_lt_two,
          List.forall_mem_singleton.mpr (show Value.IsObject (.tagged 0) from trivial), rfl, rfl⟩))
      (.return rfl))⟩

/-- **There is a run in C over the world without functions in which a callback is applied.** From the
initial memory of the program of the certificate a later memory holds the heap of the caller, and there
the C function of `next` applies the closure `keep []` and returns the pointer to a closure to every
caller, at every nesting depth of the runtime from 2 on and for any answers of foreign calls. No premise
is left. -/
theorem next_runs (gives : Source.Model.ForeignAnswers) (depth : Nat) :
    ∃ (initial memory : Memory.State) (allocation : BlockAllocation),
      Global.initialMemory nextProgram.input = some initial ∧
        AllocationStateRelation headerIds (fun _ => False) allocation first memory ∧
          ∀ caller locals temps continuation temporary,
            ∃ block finalMemory traces,
              ClightSemantics.Steps
                (clightModel nextProgram
                  (nestedRouteBase nextProgram (base gives nextProgram) (depth + 2)
                    (ghost (.entry initial.nextBlock))))
                (Clight1FunctionEntry nextProgram
                  (nestedRouteBase nextProgram (base gives nextProgram) (depth + 2)
                    (ghost (.entry initial.nextBlock))))
                (.calling (.internal nextIn.function)
                  [.pointer (allocation.embedding 0) Offset.zero, .long (taggedWord 0)]
                  (.call (some temporary) caller locals temps continuation) memory)
                traces
                (.executing caller .skip continuation locals
                  (temps.set temporary (.pointer block Offset.zero)) finalMemory) := by
  have own : nextProgram.input.Contains next.certified.input.whole :=
    .refl next.certified.input.contains.nodup
  have starts := next.certified.input.initialMemory_exists
  obtain ⟨initial, begun⟩ := id starts
  let codes := codePointerMap nextProgram nextIn.context fun _ => .undefined
  have pointers : CodePointers nextProgram nextIn.context codes :=
    codePointers_codePointerMap _ _ _
  obtain ⟨_, _, keepCode⟩ := pointer_of_certified
    next.certified.callee.CertiLeanTest.Certify.EveryWorld.keep.certified_in own pointers
  have empty : EmbeddedValueRelation (BlockAllocation.entry initial.nextBlock).embedding
      (.tagged 0) (.long (taggedWord 0)) :=
    { representation := .tagged 0 (by decide), allocated := trivial }
  obtain ⟨allocation, memory, -, -, ready⟩ := (RouteTie.ready_empty (projectionIds := headerIds)
    initial).exists_closure
      ((RouteTie.step (need := nextNeed) (code := codes) (strings := RouteStrings nextProgram)
        (projectionIds := headerIds) (entry := BlockAllocation.entry initial.nextBlock)
        (MpzGhost.withMalloc_framed (BlockAllocation.entry initial.nextBlock)
          Heap.empty).headed).closure)
      (arity := 2) (fixedArgs := [.tagged 0]) (targets := [.long (taggedWord 0)]) keepCode (by decide)
      (by decide) rfl
      (fun index _ _ field lookup => by
        match index with
        | 0 => cases field; cases lookup; exact empty
        | _ + 1 => cases field)
      (by simp [allObjectValues, Value.IsObject])
  have related : allocation.ArgumentsRelation [.heap 0, .tagged 0]
      [.pointer (allocation.embedding 0) Offset.zero, .long (taggedWord 0)] :=
    .cons (EmbeddedValueRelation.heap_iff.mpr ⟨ready.1.sourceNext_eq ▸ Nat.zero_lt_one, rfl⟩)
      (.cons { representation := .tagged 0 (by decide), allocated := trivial } .nil)
  obtain ⟨_, _, typed, _, _, bound, run, rfl⟩ := next_run
    ((alone gives).callsBeside nextIn fun _ name _ _ _ _ => name ∉ modulePaps nextIn.P) depth
  have claim := next.certified.refines_over_every_world.refines own.upToLocals starts
    (base := base gives nextProgram)
    (.base (fun on => absurd on next_no_tables) nextProgram) (.refl _) (alone gives)
    (fun _ member => member.elim) nofun codes (fun _ member => member.elim) pointers
    (fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => ⟨fun _ _ => nofun, nofun⟩) (fun _ _ _ _ _ member => member.elim)
    (fun _ name _ _ _ _ => name ∉ modulePaps nextIn.P)
    (fun _ _ _ _ _ _ outside => fun
      | .inl ⟨_, member, _⟩ => member
      | .inr applied => outside applied)
    (depth + 1) (.entry initial.nextBlock) Heap.empty [.heap 0, .tagged 0] first _ _ _
    (by
      intro address _ _ _ _ _ found closure
      match address with
      | 0 => cases found; cases closure; exact .inr (next_applied ▸ List.mem_singleton.mpr rfl)
      | _ + 1 => cases found) typed bound run
  refine ⟨initial, memory, allocation, begun, ready.1,
    fun caller locals temps continuation temporary => ?_⟩
  obtain ⟨result, finalMemory, _, traces, steps, -, -, -, -, value, -⟩ :=
    claim (fun _ => False) allocation memory _ caller locals temps continuation temporary ready.1
      ready.2 (fun _ => False.elim) trivial related
      (.cons (object_cast trivial) (.cons (object_cast trivial) .nil))
  obtain ⟨block, rfl⟩ : ∃ block, result = .pointer block Offset.zero := by
    cases value.representation
    exact ⟨_, rfl⟩
  exact ⟨block, finalMemory, traces, steps⟩

/-- info: #assert_axioms: checked 5, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms exists_program through_refines through_runs next_run next_runs

end CertiLeanTest.Certify.EveryWorld

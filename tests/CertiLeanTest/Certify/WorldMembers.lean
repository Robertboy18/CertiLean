/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Certify.Route.World
import CertiLean.Tactic.Certify.Report.ClosureRuns

/-!
# A world of requested functions

`certilean f with_members [g, …]` certifies `f` on the counted route in one module with the functions
`g, …`, also when no body of the module calls them, and `certilean_world f` states the claim of `f`
over the closures of all of them. `certilean_world f` alone, or with the same list, does both by the
counted route.

* `alone` applies its first argument, and calls no function of this file. Its certificate is that of
  an older route: the closures of every function have to run in one fixed runtime (`CalleesRun`).
  `certilean_world` does not take it.
* `beside` has the same body and is certified with `apply` and `skip`, which it does not call. Its
  module has the three functions (`beside_refines`), all of them are in its world (`all_mem`), and its
  claim over this world has no premise on closures (`beside_world`).
* `counted` has the same body too, and no certificate before `certilean_world`, which decides it by
  the counted route alone.
* `guarded` calls `isShort`, which returns a `Bool`. A closure of `isShort` has its boxed version,
  which nothing here partially applies, so only `guarded` is in the world (`guarded_mem`).
* `pick` applies a test. With the member `isShort` its world has the boxed version of `isShort`
  (`pick_mem`), the function of the closures that `isShort` has in a program.
* `pickAt` takes a `UInt64`. Heap unboxing lets its boxed version join the boxed version of
  `isShort` in the world. Check both members and exclude all others (`pickAt_mem`).
* `choose` takes a `Bool`, and the parameter of `skip` is borrowed. The command adds the boxed
  versions of both, so the world of `choose` with the member `skip` has the closures of both
  (`choose_mem`).
* `late` has the body of `choose` and a certificate of `certilean`, whose module has no boxed
  version: `lean_apply_n` may call none of its functions, and `certilean_world` fails.
* `onMain` has a `cases` with a default arm on an object, so its claim reads only tags below `2 ^ 32`
  (`smallTags`). Its claim over its world has the same switch (`onMain_world`).
* A requested member without a body in the module is a rejection with its name, a certificate that
  exists takes no further members, and a command that fails adds nothing.
-/

namespace CertiLeanTest.Certify.WorldMembers

open Lean
open CertiLean CertiLean.EmitC CertiLean.EndToEnd CertiLean.Tactic.Certify
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime
open Lean.Compiler.LCNF (mkBoxedName)

/-- Applies its first argument. -/
@[noinline] def apply (f : List Nat → List Nat) (xs : List Nat) : List Nat := f xs

/-- Applies nothing. -/
@[noinline] def skip (xs : List Nat) : List Nat := xs

/-- Applies its first argument to the second. -/
def beside (g : (List Nat → List Nat) → List Nat → List Nat) (f : List Nat → List Nat)
    (xs : List Nat) : List Nat := g f xs

/-- The body of `beside`. -/
def alone (g : (List Nat → List Nat) → List Nat → List Nat) (f : List Nat → List Nat)
    (xs : List Nat) : List Nat := g f xs

/-- The body of `beside`. -/
def counted (g : (List Nat → List Nat) → List Nat → List Nat) (f : List Nat → List Nat)
    (xs : List Nat) : List Nat := g f xs

/-- Takes an object and returns a scalar. -/
@[noinline] def isShort (xs : List Nat) : Bool :=
  match xs with
  | [] => true
  | _ :: _ => false

/-- Applies its first argument to a list that is not short. -/
def guarded (f : List Nat → List Nat) (xs : List Nat) : List Nat :=
  if isShort xs then xs else f xs

/-- Applies its first argument, a test, to the second. -/
def pick (p : List Nat → Bool) (xs : List Nat) : List Nat :=
  if p xs then xs else []

/-- Applies its first argument, a test, to the third when the second is zero. -/
def pickAt (p : List Nat → Bool) (word : UInt64) (xs : List Nat) : List Nat :=
  if word == 0 then if p xs then xs else [] else xs

/-- Applies its first argument when the second is true. -/
def choose (f : List Nat → List Nat) (now : Bool) (xs : List Nat) : List Nat :=
  if now then f xs else xs

/-- The body of `choose`. -/
def late (f : List Nat → List Nat) (now : Bool) (xs : List Nat) : List Nat :=
  if now then f xs else xs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean alone
#assert_axioms alone.certified.refines alone.certified.total

/-- error: certilean_world: CertiLeanTest.Certify.WorldMembers.alone.certified.refines is not the claim of the counted route for a module that applies closures -/
#guard_msgs in
certilean_world alone

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_world counted with_members [skip]

/-- error: certilean_world: with_members asks for a new certificate, and CertiLeanTest.Certify.WorldMembers.counted.certified.refines exists -/
#guard_msgs in
certilean_world counted with_members [apply]

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean beside with_members [apply, skip]

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_world beside

/-- The switches of the tie of `beside`. -/
abbrev need : RouteNeeds :=
  { drops := false, closures := true, tags := false, scalars := false, arrays := false }

/-- The inputs of the certificates of the module of `beside`. -/
noncomputable abbrev inputs : List Closing.Input :=
  [beside.certified.input, beside.certified.callee.CertiLeanTest.Certify.WorldMembers.apply.input,
    beside.certified.callee.CertiLeanTest.Certify.WorldMembers.skip.input]

/-- The claim of `beside` in the module of the three functions. -/
theorem beside_refines :
    HeaderRouteClosuresModuleCallRefines need beside.certified.program
      (beside.certified.input.resolved.context beside.certified.input.runtime) inputs [] []
      (fun _ => .erased) (.ofDecls (inputs.map (·.declaration))) [] (inputs.map (·.declaration))
      beside.certified.function beside.certified.declaration beside.certified.code
      (asked := []) :=
  beside.certified.refines

/-- Every function of the module is in the world of `beside`. -/
theorem all_mem :
    ∀ name ∈ [``beside, ``apply, ``skip],
      ∃ f, (beside.certified.world _ (.least _ _ _)).functions f ∧ f.declaration.name = name := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨_, ⟨_, List.mem_cons_self .., by decide +kernel, _,
      beside.certified.ready.toCalleeEntryReady.value, _, rfl, rfl⟩, rfl⟩,
    ⟨_, ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by decide +kernel, _,
      beside.certified.callee.CertiLeanTest.Certify.WorldMembers.apply.ready.toCalleeEntryReady.value,
      _, rfl, rfl⟩, rfl⟩,
    ⟨_, ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      by decide +kernel, _,
      beside.certified.callee.CertiLeanTest.Certify.WorldMembers.skip.ready.toCalleeEntryReady.value,
      _, rfl, rfl⟩, rfl⟩⟩

/-- The claim of `beside` in every runtime with the data layers, over the closures of the three functions: its only
premise is on the code map. -/
theorem beside_world {base : MpzGhost → Concrete.Runtime.Interface}
    (runtime : RouteRuntime beside.certified.program base .none []) (codes : Name → Concrete.Value)
    (named :
      CodePointers beside.certified.program
        (beside.certified.input.resolved.context beside.certified.input.runtime) codes) (depth : Nat) :
    RouteWarmModuleCallRefinesAt codes (.ofDecls (inputs.map (·.declaration))) need
      (nestedRouteBase beside.certified.program base (depth + 1))
      ((Source.Model.prims.withWarmCells
          (Closing.tablesStored [] [] fun _ => .erased)).withApplyClosure
        (MatchedApplyClosure
          (gradedCalls (Source.Model.prims.withWarmCells (Closing.tablesStored [] [] fun _ => .erased))
            (.ofDecls (inputs.map (·.declaration))) (inputs.map (·.declaration)) []
            (beside.certified.world base runtime).calls depth)))
      (Closing.TablesWarm inputs beside.certified.program.input [] [] fun _ => .erased)
      beside.certified.program Concrete.Program.GeneratedMainInlineHeader.identifiers.projection
      (inputs.map (·.declaration)) beside.certified.function beside.certified.declaration
      beside.certified.code :=
  beside.certified.refines_world base runtime codes named depth

/-! ## Functions that take or return a scalar -/

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_world guarded

/-- `isShort` is a member of the module of `guarded` and not in its world. -/
theorem guarded_mem :
    ∀ f, (guarded.certified.world _ (.least _ _ _)).functions f → f.declaration.name = ``guarded := by
  rintro _ ⟨_, _, named, _, _, _, _, rfl⟩
  exact List.mem_singleton.mp named

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_world pick with_members [isShort]

/-- The boxed version of `isShort` is in the world of `pick`. -/
theorem pick_mem :
    ∃ f, (pick.certified.world _ (.least _ _ _)).functions f ∧ f.declaration.name = mkBoxedName ``isShort :=
  ⟨_, ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    by decide +kernel, _,
    pick.certified.callee.CertiLeanTest.Certify.WorldMembers.isShort._boxed.ready.toCalleeEntryReady.value,
    _, rfl, rfl⟩, rfl⟩

#guard_msgs (drop warning, drop info, all) in
certilean_world pickAt with_members [isShort]

/-- The world contains exactly the two boxed members, including the one that unboxes a word, for any
answers of foreign calls. -/
theorem pickAt_mem (gives : CertiLean.Source.Model.ForeignAnswers) (name : Name) :
    (∃ f, (pickAt.certified.world gives _ (.least _ _ _)).functions f ∧ f.declaration.name = name) ↔
      name ∈ [mkBoxedName ``pickAt, mkBoxedName ``isShort] := by
  constructor
  · rintro ⟨_, ⟨_, _, named, _, _, _, _, rfl⟩, rfl⟩
    exact named
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · exact ⟨_, ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        by decide +kernel, _,
        pickAt.certified.callee.CertiLeanTest.Certify.WorldMembers.pickAt._boxed.ready.toCalleeEntryReady.value,
        _, rfl, rfl⟩, rfl⟩
    · exact ⟨_, ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_self ..))), by decide +kernel, _,
        pickAt.certified.callee.CertiLeanTest.Certify.WorldMembers.isShort._boxed.ready.toCalleeEntryReady.value,
        _, rfl, rfl⟩, rfl⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_world choose with_members [skip]

/-- The world of `choose` has the requested member and the boxed versions of both functions: the
parameter of `skip` is borrowed. -/
theorem choose_mem :
    ∀ f, (choose.certified.world _ (.least _ _ _)).functions f →
      f.declaration.name ∈ [``skip, mkBoxedName ``choose, mkBoxedName ``skip] := by
  rintro _ ⟨_, _, named, _, _, _, _, rfl⟩
  exact named

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean late with_members [isShort]

/-- error: certilean_world: `lean_apply_n` may call no function of the module of CertiLeanTest.Certify.WorldMembers.late -/
#guard_msgs in
certilean_world late

/-! ## A default arm on an object -/

/-- A list with one of three uses. -/
inductive Role where
  | main (xs : List Nat)
  | spare (xs : List Nat)
  | old (xs : List Nat)

/-- Applies its first argument to the list of a main role. -/
def onMain (f : List Nat → List Nat) : Role → List Nat
  | .main xs => f xs
  | _ => []

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean_world onMain with_members [skip]

example := (onMain.certified.refines :
  HeaderRouteClosuresModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ _ .none true (asked := []))

/-- Every function of the world of `onMain` has the switch of its claim. -/
theorem onMain_world : ∀ f, (onMain.certified.world _ (.least _ _ _)).functions f → f.smallTags = true := by
  rintro _ ⟨_, _, _, _, _, _, _, rfl⟩
  rfl

/-! ## The report and the failures -/

-- What the report says of the runs of closures in these claims.
run_meta do
  let runs (claim : Name) : MetaM (Option (Array Name)) := do
    return (← CertiLeanCertify.closureRuns? (← getConstInfo claim).type).map (·.hypotheses)
  for (claim, expected) in [(``alone.certified.refines, some #[``CalleesRun]),
      (``beside.certified.refines, some #[``RouteForeignClosuresAt]),
      (``beside.certified.refines_world, none), (``counted.certified.refines_world, none)] do
    unless (← runs claim) == expected do throwError "{claim}: {← runs claim}"

/-- info: the requested member absent has no definition with a body -/
#guard_msgs in
run_meta do
  let .ok evaluation := evaluate Config.lp64InlineClosure beside.certified.record
    | throwError "no evaluation"
  match CountedRoute.candidate ``beside beside.certified.record evaluation [`absent] with
  | .ok members => throwError "the module {members}"
  | .error reason => logInfo reason

-- A command that fails leaves the environment as it was: the certificate of `skip` is not one of a
-- module that applies closures.
/-- error: certilean_world: CertiLeanTest.Certify.WorldMembers.skip.certified.refines is not the claim of the counted route for a module that applies closures -/
#guard_msgs (drop warning, all) in
certilean_world skip

run_meta do
  if (← getEnv).contains (certileanNamespace (← getEnv) ``skip ++ `refines) then
    throwError "a certificate of `skip` is left"

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms beside_refines all_mem beside_world guarded_mem pick_mem pickAt_mem
  choose_mem onMain_world counted.certified.refines_world_reached

end CertiLeanTest.Certify.WorldMembers

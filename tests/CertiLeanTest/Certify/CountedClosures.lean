/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Tactic.Certify.Linked
import CertiLean.Tactic.Certify.Route.ArrayTargets
import CertiLean.Simulation.Concrete.Laws
import CertiLeanCertify.Claim

/-!
# Closures on the counted route

The counted route (`Tactic.Certify.CountedRoute`) takes bodies that build closures (`pap`) and
bodies that apply one.

* `addersOf` builds a closure for each element of a list and applies none. Its claim is
  `EndToEnd.HeaderRouteBuiltModuleCallRefines`, and at the reached memories it has no premise.
* `appendsOf` partially applies a function of another module, at the arity that the function table
  of its C file gives.
* `applyAll` applies its argument. Its claim is `EndToEnd.HeaderRouteClosuresModuleCallRefines`,
  with the premise `RouteForeignClosuresAt` on the calls of the closure at each nesting depth, which
  the report names.
* `addTwice` builds a closure and gives it to a member that applies it. The claim names the function
  of this closure: its calls are runs of its body, certified here, and the premise is about the
  other closures.

* `member` gives the equality test of its type to `List.elem`, a function of another module that is
  compiled beside it: the application is in the body of `List.elem`, and the premise is about its
  closure.

The original claims pass exactly the arguments that the closure misses. The direct companions
also cover prefixes and calls on returned closures. Without the switch `closures` no node on
closures passes the check, for every body and every profile.

The rules of `lean_apply_n` are those of Lean 4.37, which releases the closure before the call: a
relation of calls that need the closure at its address has no application of a closure with one
reference (`callee_without_closure`).
-/

namespace CertiLeanTest.Certify.CountedClosures

open Lean
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete.Runtime

/-! ## A module that builds closures and applies none -/

/-- One closure for each element. -/
def addersOf : List Nat → List (Nat → Nat)
  | [] => []
  | k :: ks => (fun x => x + k) :: addersOf ks

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addersOf

example := (addersOf.certified.refines : HeaderRouteBuiltModuleCallRefines
  { drops := true, closures := true, tags := true, scalars := false, arrays := false }
  _ _ _ _ _ _ _ _ _ _ _ (asked := []))

/-- `addersOf` at every reached memory and every code map with the pointers of its program: no
premise on the arguments. -/
example (codes : Name → Concrete.Value)
    (named : CodePointers addersOf.certified.program
      (addersOf.certified.input.resolved.context addersOf.certified.input.runtime) codes) :
    ∃ runtime projectionIds model view warm,
      CountedStaticReachedRunsAt codes addersOf.certified.program runtime projectionIds model view
        (fun _ => warm) addersOf.certified.function addersOf.certified.declaration
        addersOf.certified.code :=
  ⟨_, _, _, _, _, addersOf.certified.refines_reached _ (.least _ _ _) codes named⟩

/-- The program has such a code map. -/
example : ∃ codes, CodePointers addersOf.certified.program
    (addersOf.certified.input.resolved.context addersOf.certified.input.runtime) codes :=
  ⟨_, codePointers_codePointerMap _ _ fun _ => .undefined⟩

/-- For each list a closure of a function of another module. -/
def appendsOf : List (List Nat) → List (List Nat → List Nat)
  | [] => []
  | x :: xs => List.append x :: appendsOf xs

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean appendsOf

/-- The arities of the claim have that of the function of the other module: with its type argument
it has three parameters. -/
example : ∃ globals : CertiLean.GlobalInfo, globals.functionArity ``List.appendTR = some 3 ∧
    ∃ need program context members pointers cells value P,
      HeaderRouteBuiltModuleCallRefines need program context members pointers cells value globals P
        appendsOf.certified.function appendsOf.certified.declaration appendsOf.certified.code
        (asked := []) := by
  refine ⟨_, ?_, _, _, _, _, _, _, _, _, appendsOf.certified.refines⟩
  decide +kernel

/-! ## Modules that apply closures -/

/-- Applies `f` to every element. -/
def applyAll (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => f y :: applyAll f ys

/-- Applies `f` two times. -/
@[noinline] def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)

/-- Gives a closure of this module to a member that applies it. -/
def addTwice (k x : Nat) : Nat := twice (fun y => y + k) x

/-- Gives the equality test of `α` to a function of another module that applies it. -/
def member {α : Type} [BEq α] (x : α) (xs : List α) : Bool := xs.elem x

/-- The callee of an application of a closure with one reference runs in the state without the
closure: calls that need the closure at its address have no such application. -/
theorem callee_without_closure
    {call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject}
    {arguments : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} (found : state.heap address = some object)
    (exclusive : object.header.references = .singleThreaded 1)
    (needs :
      ∀ name values entry returned value,
        call name values entry returned value → entry.heap address ≠ none) :
    ¬ MatchedApplyClosure call (.heap address) arguments state later result := by
  rintro (⟨_, _, _, _, same, _, _, _, _, _, run⟩ | ⟨⟨_, _, _, _, _, _, same, there, shared, _⟩, -⟩)
  · cases same
    exact needs _ _ _ _ _ run (by simp [CertiLean.Runtime.State.eraseObject])
  · cases same
    cases found.symm.trans there
    exact shared exclusive

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean applyAll

/-- No function of a closure is certified in this module. -/
example := (applyAll.certified.refines : HeaderRouteClosuresModuleCallRefines
  { drops := true, closures := true, tags := true, scalars := false, arrays := false }
  _ _ _ _ _ _ _ [] _ _ _ _ (asked := []))

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean addTwice

/-- The function of the closure is certified in this module. -/
example := (addTwice.certified.refines : HeaderRouteClosuresModuleCallRefines
  { drops := true, closures := true, tags := false, scalars := false, arrays := false }
  _ _ _ _ _ _ _ [`CertiLeanTest.Certify.CountedClosures.addTwice._lam_0._boxed] _ _ _ _
    (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-- The direct claim uses the checked body of the same closure. -/
example := (addTwice.certified.refines_direct_built : HeaderRouteDirectModuleCallRefines
  { drops := true, closures := true, tags := false, scalars := false, arrays := false }
  _ _ _ _ _ _ _ [`CertiLeanTest.Certify.CountedClosures.addTwice._lam_0._boxed] _ _ _ _
    (asked := Contract.registry ++ Contract.NatArith.family.entries))

/-- At any nesting depth and return bound, with a code map and the
premise on calls from outside this module both discharged. -/
example (fallback : Name → Concrete.Block) (bound depth : Nat) :
    let codes := codePointerMap addTwice.certified.program
      (addTwice.certified.input.resolved.context addTwice.certified.input.runtime)
      (fun name => .pointer (fallback name) Concrete.Offset.zero)
    ∃ runtime projectionIds model view warm,
      CountedStaticReachedRunsAt codes addTwice.certified.program runtime projectionIds model view
        (fun _ => warm) addTwice.certified.function addTwice.certified.declaration
        addTwice.certified.code :=
  ⟨_, _, _, _, _, addTwice.certified.refines_direct_built.reachedRuns
    (fun _ => .of_noScalars rfl) (.least _ _ _) _ (codePointers_codePointerMap _ _ _)
    (codePointerMap_pointer _ _ fallback) (fun _ _ _ _ _ _ => False) bound depth
    (fun _ _ => RouteForeignClosuresAt.none 0)⟩

/-- The symbol condition alone cannot justify a copy at a missing name. -/
example (program : Concrete.CheckedProgram) (context : CertiLean.EmitC.Direct.Context)
    (name : Name) (missing : ¬ ∃ info, CertiLean.EmitC.Direct.requireFunction context name =
      .ok info) :
    let codes := codePointerMap program context (fun _ => .undefined)
    CodePointers program context codes ∧ ¬ ∀ f, ∃ b o, codes f = .pointer b o := by
  refine ⟨codePointers_codePointerMap _ _ _, ?_⟩
  intro all
  obtain ⟨_, _, eq⟩ := all name
  unfold codePointerMap at eq
  split at eq
  · exact missing ⟨_, by assumption⟩
  · cases eq

/-- info: #assert_axioms: checked 3, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms applyAll.certified.refines_direct_built addTwice.certified.refines_direct_built
  HeaderRouteDirectModuleCallRefines.reachedRuns

/-- The premise holds when no closure of another function is applied, so the claim covers every run
that applies the closures of the module only, at every nesting depth. -/
example (codes : Name → Concrete.Value)
    (named : CodePointers addTwice.certified.program
      (addTwice.certified.input.resolved.context addTwice.certified.input.runtime) codes)
    (depth : Nat) :
    ∃ runtime projectionIds model view warm,
      CountedStaticReachedRunsAt codes addTwice.certified.program runtime projectionIds model view
        (fun _ => warm) addTwice.certified.function addTwice.certified.declaration
        addTwice.certified.code :=
  ⟨_, _, _, _, _, addTwice.certified.refines_reached _ (.least _ _ _) codes named _ depth
    fun below _ => .none below⟩

/-- The premise at one relation for all depths gives the claim too: it holds at each depth. -/
example (codes : Name → Concrete.Value)
    (named : CodePointers applyAll.certified.program
      (applyAll.certified.input.resolved.context applyAll.certified.input.runtime) codes)
    {call : SourceCalls}
    (foreign : RouteForeignClosures
      { drops := true, closures := true, tags := true, scalars := false, arrays := false }
      (headerRouteBaseAt [] .none applyAll.certified.program) applyAll.certified.program
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection codes [] call)
    (depth : Nat) :
    ∃ runtime projectionIds model view warm,
      CountedStaticReachedRunsAt codes applyAll.certified.program runtime projectionIds model view
        (fun _ => warm) applyAll.certified.function applyAll.certified.declaration
        applyAll.certified.code :=
  ⟨_, _, _, _, _, applyAll.certified.refines_reached _ (.least _ _ _) codes named (fun _ => call) depth
    fun below _ => foreign.at below⟩

-- The body of `member` applies no closure, the linked `List.elem` does. The route alone, with
-- `List.elem` compiled beside `member`, gives the claim of a module that applies closures, with the
-- premise on closures from elsewhere. (`certilean member with_imports` gives that of an older route.)
run_elab do
  let saved ← getEnv
  discard <| CertiLean.Tactic.Decide.linkRequired ``member 64
  let verdict : CertiLean.Tactic.Certify.DecisionM _ := do
    let (_, recording) ← CertiLean.Tactic.Certify.addRecorded
      (← CertiLean.Tactic.Certify.recordDeclaration ``member) (``member ++ `certified.record)
    CertiLean.Tactic.Certify.CountedRoute.build ``member recording
  match ← verdict.run with
  | .error rejection => throwError "member: {rejection.phase}: {rejection.reason}"
  | .ok certified =>
      let env ← getEnv
      let type := (← getConstInfo certified.refines).type
      unless type.isAppOf ``HeaderRouteClosuresModuleCallRefines &&
          (type.getArg! 8).isAppOf ``List.nil do throwError "member: {type}"
      let ((premises?, _), _) := CertiLeanCertify.claimReportWithReached env
        (certified.refines.getPrefix ++ `refines_reached)
      unless premises? == some #[CertiLeanCertify.nestedClosuresPremise] do
        throwError "member: {premises?}"
  setEnv saved

/-! ## The report -/

run_meta do
  let env ← getEnv
  let report := CertiLeanCertify.claimReportWithReached env
  let expect (claim : Name) (premises : Array String) : MetaM Unit := do
    let ((found?, scope), _) := report claim
    unless found? == some premises do throwError "{claim}: {found?}"
    let silent := (scope.splitOn "silent on a run that applies a closure").length > 1
    unless silent == premises.contains CertiLeanCertify.nestedClosuresPremise do
      throwError "{claim}: {scope}"
  expect ``addersOf.certified.refines_reached #[]
  expect ``appendsOf.certified.refines_reached #[]
  expect ``applyAll.certified.refines_reached #[CertiLeanCertify.nestedClosuresPremise]
  expect ``addTwice.certified.refines_reached #[CertiLeanCertify.nestedClosuresPremise]
  -- At any memory the premise on foreign closures comes after the counts and the parts of the tie.
  for claim in [``applyAll.certified.refines, ``addTwice.certified.refines] do
    let some premises := (report claim).1.1 | throwError "{claim} is not classified"
    unless premises.back? == some CertiLeanCertify.nestedClosuresPremise &&
        premises.contains "CountsReady entry" do
      throwError "{claim}: {premises}"
  if env.contains (``addersOf ++ `certified.refines_direct_built) then
    throwError "unexpected application claim for a module without applications"
  for name in [``applyAll, ``addTwice] do
    let ordinary := name ++ `certified.refines
    let direct := name ++ `certified.refines_direct_built
    let ((some ps, scope), _) := report direct | throwError "{direct} is not classified"
    unless ps.any (·.contains "RouteForeignDirect") && ps.any (·.contains "pointer for every") &&
        scope.contains "Excess arguments" && scope.contains "every finite nesting" do
      throwError "{direct} has incomplete conditions"
    let rows ← CertiLeanCertify.closureRunRows [("original", ordinary), ("direct", direct)] ordinary
    unless rows.size == 2 && rows.all (·.runs.limit.contains "nesting depth") do
      throwError "missing nesting depth for {name}"
  let some premises := (report ``addersOf.certified.refines).1.1
    | throwError "addersOf is not classified"
  if premises.contains CertiLeanCertify.nestedClosuresPremise then
    throwError "addersOf: {premises}"

/-! ## The switch -/

section Switch

variable {program : Concrete.CheckedProgram} {runtime : Concrete.Runtime.Interface}
  {projectionIds : CertiLean.EmitC.ProjectionHeaderClight.Identifiers}
  {runtimeHeader : CertiLean.EmitC.Program.HeaderBoundary}
  {primitives : CertiLean.Runtime.Primitives}
  (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
  (callee : JoinedCallee program runtime) (drops scalars : Bool)
  {declaration : LetDecl .impure} {next : Code .impure}

/-- Without the switch no application of a closure passes the check. -/
example {closure : FVarId} {arguments : Array (Arg .impure)}
    (value : declaration.value = .fvar closure arguments) :
    RouteWitness.plainCheck profile callee drops scalars false (.let declaration next) = false := by
  simp [RouteWitness.plainCheck, value]

/-- Without the switch no partial application passes it. -/
example {name : Name} {arguments : Array (Arg .impure)} {excluded : List Name}
    {checked : List (Decl .impure)} (value : declaration.value = .pap name arguments) :
    RouteWitness.letCheck callee scalars false excluded checked declaration next = false := by
  simp [RouteWitness.letCheck, value]

end Switch

namespace ArrayEntry

open CertiLean.CompCert.V318.Concrete.Laws.SeventeenArguments
open CertiLean.EmitC

-- The lowered seventeen-argument wrapper takes a pointer to an array.
example : Closing.ArrayEntry.check 17 lowered.function = true := by
  unfold Closing.ArrayEntry.check
  rw [lowered_parameters]
  rfl

-- Neither a short declaration nor a direct pointer parameter qualifies.
example : Closing.ArrayEntry.check 16 lowered.function = false ∧
    Closing.ArrayEntry.check 17 { lowered.function with parameters :=
      [(.one, RuntimeHeaderClight.objectPointerType LP64ClightContext.context)] } = false := by
  exact ⟨rfl, rfl⟩

@[noinline] def before (a : Nat) (f : Nat → Nat) : Nat :=
  if a = 0 then f 3 else a

/-- The possible call in `before` precedes the creation of the eighteen-argument
closure. The body returns that closure without calling its array entry. -/
def capture (f : Nat → Nat) (a b c d e g h i j k l m n o p : Nat) :
    Option (Nat → Nat → Nat) :=
  let r := before a f
  some fun x y => a + b + c + d + e + g + h + i + j + k + l + m + n + o + p + r + x + y

example (f : Nat → Nat) : (capture f 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15).isSome = true := rfl

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean capture

#assert_axioms capture.certified.refines capture.certified.refines_reached
  capture.certified.refines_direct_built Closing.ArrayEntry.notDirect Closing.ArrayEntry.noDirectRun

end ArrayEntry

end CertiLeanTest.Certify.CountedClosures

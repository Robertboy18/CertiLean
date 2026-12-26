/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Closure.OneResult
import CertiLeanCertify.Report

/-!
# The contracts that a claim asks for

A claim of the counted route is about every base runtime that has what the claim asks for (`EndToEnd.RouteRuntime`), and
the C code runs in this runtime itself. A module that applies closures runs in it with the calls of `lean_apply_n` added
(`EndToEnd.nestedRouteBase`). The argument `asked` of the claim is the list of the contracts for numbers: those of each
family of which the module uses a function.

* `Tree.find?` looks up a key with a comparison that it gets as an argument, as the maps of the standard library do. Its
  C code calls no function of the runtime for numbers. So its claims ask for no contract. This includes the claim that
  the report puts in front, `refines_graph` (`expectScopes`).
* `Tree.count` adds numbers. Its claims ask for the contracts of the `Nat` arithmetic and for those of the registry,
  which come with every arithmetic (`Closing.selectedContracts`).
* `measured` calls a function of the tables of standard externs, and `prefixed` reads a once cell whose initializer has a
  constant from `2 ^ 64` on. The claims of `prefixed` after the initializers also ask for the contract of
  `lean_cstr_to_nat`.
* Every claim of these certificates is about every such runtime (`expectScopes`). No statement names one runtime.
* A runtime with one result for each call has all contracts that a claim can ask for (`every_list`), and the claims hold
  there.
* The runtime with no contract has only the calls of the data layers (`calls_of_none`).
* The report reads `asked` from the statement and names the contracts. It has no words for a list with another contract,
  and none for a claim about one runtime (`runtimeOf`).
-/

namespace CertiLeanTest.Certify.AskedContracts

open Lean Meta Elab
open CertiLean CertiLean.EndToEnd CertiLean.EmitC CertiLean.Tactic.Certify CertiLeanCertify
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete (CheckedProgram)
open CertiLean.CompCert.V318.Concrete.Runtime

/-- A search tree whose keys and values are lists. Like the trees of the standard library it stores the number of its
nodes. -/
inductive Tree
  | leaf
  | node (size : Nat) (key value : List Nat) (left right : Tree)

/-- The value at a key, found with the comparison `compare`. -/
def Tree.find? (compare : List Nat → List Nat → Ordering) (key : List Nat) : Tree → Option (List Nat)
  | .leaf => none
  | .node _ found value left right =>
    match compare key found with
    | .lt => find? compare key left
    | .gt => find? compare key right
    | .eq => some value

/-- The number of nodes. -/
def Tree.count : Tree → Nat
  | .leaf => 0
  | .node _ _ _ left right => left.count + right.count + 1

/-- The number of entries and the first number. -/
def measured (bytes : ByteArray) (first : Nat) : Nat := bytes.size + first

/-- Puts a number from `2 ^ 64` on before the entries. -/
def prefixed (entries : List Nat) : List Nat := 18446744073709551617 :: entries

/-- Certify `f` as `lake exe certify` does: when its first claim has a premise, the counted route adds `refines_graph`. -/
elab "certify_graph " id:ident : command => Command.liftTermElabM do
  let f ← realizeGlobalConstNoOverload id
  let action : DecisionM Certified := do
    certifyRecorded f (← prepareDeclaration f).2.1 (← constructorCounts f) (← optionParameter f)
      (retry := retryConditional f)
  let .ok _ ← action.run | throwError "rejected {f}"

set_option certified.callerHeaps true in
certify_graph Tree.find?

set_option certified.callerHeaps true in
certify_graph Tree.count

set_option certified.callerHeaps true in
certify_graph measured

set_option certified.callerHeaps true in
certify_graph prefixed

/-- The claim of `Tree.find?` is about every runtime with the layers of the route. -/
example := (Tree.find?.certified.refines_counted :
  HeaderRouteClosuresModuleCallRefines _ _ _ _ _ _ _ _ _ _ _ _ _ .none _ [])

/-- The claim of `Tree.count` is about every such runtime with the contracts of the registry and of the `Nat`
arithmetic. -/
example := (Tree.count.certified.refines :
  HeaderRouteModuleCallRefines _ _ _ _ _ _ .none _ (Contract.registry ++ Contract.NatArith.family.entries))

/-- The claim of `measured` is about every such runtime that also has the contracts of the tables. -/
example := fun gives => (measured.certified.refines_counted gives :
  HeaderRouteModuleCallRefines _ _ _ _ _ _ (.tables gives) _
    (Contract.registry ++ Contract.NatArith.family.entries))

/-- **The claim of `Tree.count` holds in a runtime with one result for each call.** -/
example := Tree.count.certified.refines _ (RouteRuntime.chosen _ (externs := .none) rfl (by
  intro entry member
  apply List.mem_append_left
  rcases List.mem_append.mp member with found | found
  · exact Closing.registry_subset_mapContracts found
  · exact List.mem_append_right _ (List.mem_append_left _ found)))

/-- **Each list of contracts that certify puts into a claim has such a runtime**: the lists are these six and those that
append some of them. -/
theorem every_list {externs : Source.Model.Externs} (unanswered : externs.gives = .none) (program : CheckedProgram) :
    RouteRuntime program (chosenBase program) externs
      (Contract.registry ++ Contract.layerRegistry ++ Contract.NatArith.family.entries ++
        Contract.IntArith.family.entries ++ [Contract.cstrToNatEntry] ++ Contract.BigWord.entries) :=
  .chosen program unanswered (by
    intro entry member
    simp only [Closing.askedContracts, Closing.mapContracts, Closing.initializerContracts,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with ((((registered | layered) | nat) | int) | decimal) | big
    · exact .inl (.inl (Contract.mem_layerRegistry_of_mem_registry registered))
    · exact .inl (.inl layered)
    · exact .inl (.inr (.inl nat))
    · exact .inl (.inr (.inr int))
    · exact .inr (.inl decimal)
    · exact .inr (.inr big))

/-! ## The report -/

/-- Whether `text` has the words `part`. -/
def says (text part : String) : Bool := (text.splitOn part).length > 1

/-- Check every claim of the certificate of `f` that is about the runtimes of the counted route, among them the one
`front` in front: no statement names one runtime, and each scope has the words `contracts` for what the claim asks for, or
`later` when the claim is about the memories after the initializers. -/
def expectScopes (f front : Name) (contracts : String) (later : String := contracts) : MetaM Unit := do
  let env ← getEnv
  let generated := (certificateSuffixes.map (f ++ `certified ++ ·)).toArray.filter env.contains
  let reported := (← reportedClaim f (f ++ `certified ++ `refines) generated).reported
  unless reported == f ++ `certified ++ front do throwError "the claim in front is {reported}"
  let mut checked := #[]
  for claim in generated do
    let some info := env.find? claim | continue
    if info.type.getUsedConstants.any [``headerRouteBase, ``headerRouteBaseAt].contains then
      throwError "{claim} is about one runtime"
    let scope := claimScope env claim
    unless says scope "EndToEnd.RouteRuntime" do continue
    unless says scope contracts || says scope later do throwError "{claim}: {scope}"
    checked := checked.push claim
  unless checked.size ≥ 2 && checked.contains reported do throwError "{checked} of {f}"

run_meta expectScopes ``Tree.find? `refines_graph "(EndToEnd.RouteRuntime), without any assumed contract"

run_meta expectScopes ``Tree.count `refines_graph "(EndToEnd.RouteRuntime) that has some outcome of each call in the assumed contracts of the comparisons of numbers, of \
    the Nat arithmetic"

run_meta expectScopes ``measured `refines_graph "that has some outcome of each call in the assumed contracts of the comparisons of numbers, of the Nat arithmetic, of \
    the exported Nat runtime functions"

run_meta expectScopes ``prefixed `refines_graph "(EndToEnd.RouteRuntime), without any assumed contract" "that has some outcome of each call in the assumed contracts of lean_cstr_to_nat"

/-- What the report reads from the runtime `headerRouteBaseAt asked externs`, at which it reads a claim about every
runtime: whether the claim asks for the contracts of the tables of standard externs, and the other ones in words. -/
def runtimeOf (asked externs : Term) : TermElabM (Option (Bool × List String)) := do
  let runtime ← Term.elabTermAndSynthesize (← `(fun (gives : Source.Model.ForeignAnswers) (program : CheckedProgram)
    (ghost : MpzGhost) => headerRouteBaseAt $asked ($externs gives) program ghost)) none
  let runtime ← Core.betaReduce (← instantiateMVars runtime)
  return (routeRuntime? (← getEnv) runtime).map fun form => (form.externs, form.asked)

run_elab do
  let silent ← `(fun _ => Source.Model.Externs.none)
  let tables ← `(Source.Model.Externs.tables)
  let expect (asked externs : Term) (form : Option (Bool × List String)) : TermElabM Unit := do
    let found ← runtimeOf asked externs
    unless found == form do throwError "{asked}: {repr found}"
  expect (← `([])) silent (some (false, []))
  expect (← `([])) tables (some (true, []))
  expect (← `(Contract.registry)) silent (some (false, ["the comparisons of numbers"]))
  expect (← `(Contract.layerRegistry ++ Contract.IntArith.family.entries)) tables
    (some (true, ["the comparisons of numbers and Int.ofNat", "the Int arithmetic"]))
  expect (← `([Contract.cstrToNatEntry] ++ Contract.BigWord.entries)) silent
    (some (false, ["lean_cstr_to_nat", "lean_intN_of_big_int and lean_big_uint64_to_nat"]))
  -- The report has no words for another contract.
  expect (← `([Contract.unboxEntry])) silent none
  expect (← `(Contract.registry ++ [Contract.unboxEntry])) silent none

-- A claim at one runtime has no form, for the scopes of the report are about every one.
run_meta do
  let claim := ``Tree.count.certified.refines_reached
  let type := (← getConstInfo claim).type
  let some (program, externs, asked, _) := Answers.overRuntimes? type | throwError "no quantifier over the runtimes"
  let least := mkApp3 (mkConst ``headerRouteBaseAt) asked externs program
  let fixed ← Meta.instantiateForall type #[least, mkApp3 (mkConst ``RouteRuntime.least) asked externs program]
  unless (claimForm? (← getEnv) type).isSome do throwError "no form for {claim}"
  if (claimForm? (← getEnv) fixed).isSome then throwError "a form for a claim at one runtime"

/-! ## The runtime without contracts -/

/-- It has only the calls of the data layers. -/
theorem calls_of_none {program : CheckedProgram} {ghost : MpzGhost} {external : Clight.ExternalFunction}
    {arguments : List Concrete.Value} {memory finalMemory : Concrete.Memory.State} {trace} {result : Concrete.Value} :
    (headerRouteBaseAt [] .none program ghost).externalCall external arguments memory trace result finalMemory ↔
      (DataRuntime dispatcherBase program
          Concrete.Program.GeneratedMainInlineHeader.identifiers.projection).externalCall
        external arguments memory trace result finalMemory :=
  ⟨fun
    | .inl call => call
    | .inr (.entry member ..) => absurd member List.not_mem_nil, .inl⟩

/-- A claim in every program that asks for no contract holds there. -/
example {f : RouteFunction} {file : Clight.ProgramInput} {need : RouteConfig} (refines : f.RefinesIn file need)
    (silent : f.externs = .none) (unused : f.contracts = []) {program : CheckedProgram}
    (contains : program.input.ContainsUpToLocals file)
    (starts : ∃ memory, Concrete.Global.initialMemory program.input = some memory)
    (tied : (need.drops || need.closures) = true) :
    f.Refines need (headerRouteBaseAt [] .none program) program
      Concrete.Program.GeneratedMainInlineHeader.identifiers.projection :=
  refines.refines contains starts (by rw [silent, unused]; exact .least [] .none program) (.refl _) tied

/-- info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Tree.find?.certified.refines_graph Tree.count.certified.refines_graph measured.certified.refines_graph
  prefixed.certified.refines_initial_cells every_list calls_of_none

end CertiLeanTest.Certify.AskedContracts

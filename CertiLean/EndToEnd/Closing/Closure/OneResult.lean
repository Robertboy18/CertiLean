/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Everywhere
public import CertiLean.Tactic.Certify.Route.OneResult

/-!
# A runtime with one result per call meets the premise of the claims

The claims are about every base runtime with the layers of the route and the contracts of the tables of standard
externs (`RouteRuntime`), and with the contracts of the arithmetic that the module of the claim uses. A C function has
one result for the same arguments and memory. Such a runtime meets the premise, also where a contract leaves the outcome
open, as those of the functions that allocate a big number do:

* `chosenBase`: the generated runtime, with one outcome for each call that a contract admits.
* `oneResult_chosenBase`: it has one result per call.
* `RouteRuntime.chosen`: it meets the premise of the claims, for every program and for all contracts that a claim can
  ask for.
* `RouteRuntime.beside`: base runtimes that meet the premise where the calling thread is alone meet it for all
  interleavings when other threads act around their calls.
* `RouteRuntime.chosen_beside`: so the premise holds for all interleavings at `chosenBase` beside other threads.

The claims run the C code in the base runtime itself, for a module that applies closures with the calls of `lean_apply_n`
added (`nestedRouteBase`). So a claim says something about the runs with the one outcome of each call that such a runtime
has.

This is about contracts without answers of the system: for each answer the claims ask for a further result of the same
call. They also do so for each choice of changes by other threads, and `RouteRuntime.beside` has these.

Proof scope: a fact about the premise of the claims, no claim about a source function.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The projection identifiers of the inline-closure header. -/
local notation "headerIds" => Program.GeneratedMainInlineHeader.identifiers.projection

/-- **A base runtime with one result per call**: the generated runtime, with one outcome for each call that a contract
of the counted route admits. -/
def chosenBase (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  externalUnion (GeneratedRuntime .empty program headerIds)
    (ContractLayer.Chosen runtimeContracts ghost (GeneratedRuntime .empty program headerIds))

/-- It has one result per call: the layers have it, and no layer has a C function of the contracts. -/
theorem oneResult_chosenBase (program : CheckedProgram) (ghost : MpzGhost) :
    OneResult (chosenBase program ghost)
      (GeneratedRuntime.functions ++ runtimeContracts.map Contract.Entry.external) :=
  ContractLayer.oneResult_chosen (GeneratedRuntime.oneResult program headerIds) runtimeContracts_distinct
    (runtimeContracts_single ghost) (by decide +kernel)

/-- It meets the contracts of a list from the tables. -/
private theorem chosenBase_includes (program : CheckedProgram) (ghost : MpzGhost) {entries : List Contract.Entry}
    (sub : ∀ entry ∈ entries, entry ∈ tableContracts) :
    ContractLayer.IncludesOf entries (chosenBase program ghost) ghost :=
  (ContractLayer.includesOf_chosen _ _ _).mono fun entry member => List.mem_append_left _ (sub entry member)

/-- It meets the contracts of the registry, of the arrays, of the `Nat` arithmetic and of initializers. -/
private theorem chosenBase_route (program : CheckedProgram) (ghost : MpzGhost) :
    ContractLayer.IncludesOf routeContracts (chosenBase program ghost) ghost :=
  routeContracts_of_runtimeContracts (ContractLayer.includesOf_chosen _ _ _)

/-- **A runtime with one result per call meets the premise of the claims** in every program, with all contracts that
the function map of a module and its initializers can use (`Closing.askedContracts`), for modules without calls of the
tables and for those with such calls, where the foreign calls have no answers. -/
theorem RouteRuntime.chosen (program : CheckedProgram) {externs : Source.Model.Externs}
    (unanswered : externs.gives = .none) {asked : List Contract.Entry}
    (known : ∀ ⦃entry⦄, entry ∈ asked → entry ∈ Closing.askedContracts := by known_contracts) :
    RouteRuntime program (chosenBase program) externs asked where
  layers ghost :=
    { data := (DataRuntimeIncludes.dataRuntime _ program headerIds).lift _
      closures := (ClosureRuntimeLayer.includes_generatedRuntime _ program headerIds).lift _
      unboxes := fun _ => chosenBase_includes program ghost fun _ member =>
        List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ member))))) }
  tables _ ghost := by
    rw [unanswered]
    exact chosenBase_includes program ghost fun _ member =>
      mem_tableContracts (List.mem_append_left _ member)
  arrays _ ghost := (chosenBase_route program ghost).mono fun _ member =>
    List.mem_append_left _ (List.mem_append_left _ (match List.mem_append.mp member with
      | .inl registered => List.mem_append_left _ (Contract.mem_layerRegistry_of_mem_registry registered)
      | .inr array => List.mem_append_right _ array))
  contracts ghost :=
    have route := chosenBase_route program ghost
    ((Closing.mapContracts_of_layers (route.mono fun _ => List.mem_append_left _)
      (chosenBase_includes program ghost fun _ member =>
        mem_tableContracts (List.mem_append_right _ member))).append
      (route.mono fun _ => List.mem_append_right _)).mono known
  silent _ _ := rfl

/-- A runtime beside other threads is the runtime with further calls. -/
private theorem externalUnion_beside (runtime : Runtime.Interface) (ghost : MpzGhost) :
    externalUnion runtime (runtime.beside ghost).externalCall = runtime.beside ghost := by
  unfold externalUnion Interface.beside
  congr 1
  funext external args m trace v out
  exact propext ⟨fun run => run.elim (fun call => ⟨_, _, .refl, call, .refl⟩) id, .inr⟩

/-- **From the calling thread alone to all interleavings, for the whole premise of the claims.** Let the base runtimes
`base` meet it where the calling thread is alone. Then they meet it for all interleavings beside other threads: each of
their calls with any changes before and after it that keep the rules of `Contract.Moves` (`Interface.beside`). The claim
can ask for any contracts `asked`: a call without a change around it is one of the calls of `Interface.beside` too. -/
theorem RouteRuntime.beside {program : CheckedProgram} {base : MpzGhost → Runtime.Interface}
    {gives : Source.Model.ForeignAnswers} {asked : List Contract.Entry}
    (runtime : RouteRuntime program base (.tables gives.alone) asked) :
    RouteRuntime program (fun ghost => (base ghost).beside ghost) (.tables gives) asked where
  layers ghost :=
    { data := externalUnion_beside (base ghost) ghost ▸ (runtime.layers ghost).data.lift _
      closures := externalUnion_beside (base ghost) ghost ▸ (runtime.layers ghost).closures.lift _
      unboxes := fun on => Contract.includesOf_interface_beside ((runtime.layers ghost).unboxes on) }
  tables on ghost := includesOf_routeTableEntries_all (runtime.tables on ghost)
  arrays on ghost := Contract.includesOf_interface_beside (runtime.arrays on ghost)
  contracts ghost := Contract.includesOf_interface_beside (runtime.contracts ghost)
  silent := runtime.silent

/-- **A runtime with other threads meets the premise of the claims for all interleavings** in every program, with all
contracts that the function map of a module and its initializers can use, where the foreign calls have no answers:
`chosenBase` beside other threads. Each call of the calling thread has one result, and the other threads can make any
changes that keep the rules of `Contract.Moves` before and after it.

These contracts (`Closing.askedContracts`) are those of the registry, of the `Nat` and `Int` arithmetic and of the calls
in initializers. They have no part for other threads: the premise asks there for a call without a change around it. One
part for each interleaving is only in the contracts of the tables, at the calls at which other threads act
(`CallFamily.concurrent`). -/
theorem RouteRuntime.chosen_beside (program : CheckedProgram) {gives : Source.Model.ForeignAnswers}
    (unanswered : gives.has = Source.Model.ForeignAnswers.none.has) {asked : List Contract.Entry}
    (known : ∀ ⦃entry⦄, entry ∈ asked → entry ∈ Closing.askedContracts := by known_contracts) :
    RouteRuntime program (fun ghost => (chosenBase program ghost).beside ghost) (.tables gives) asked :=
  .beside (.chosen program (by cases gives; cases unanswered; rfl) known)

end CertiLean.EndToEnd

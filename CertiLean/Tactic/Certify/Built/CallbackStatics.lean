/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Built.CallbackFiles

/-!
# Caller graphs over a program with static closures

A pointer global may already reach a closure before the caller allocates anything. The
`certifies_held` certificate includes its function, even when no body partially applies it.
`RouteFunction.CertifiedIn.staticGraphs` places the static objects in the initial C memory
and proves returns on all extensions by graphs with closures of the same functions.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.ToClight
open CertiLean.Runtime (State)

namespace RouteFunction

variable {need : RouteConfig} {input : Closing.Input} {f : RouteFunction}
  {terms : ClosedTerms} {gives : Source.Model.ForeignAnswers}

/-- The program's closed terms and caller graph can use the entry, its module's partial
applications and the functions recorded in its closed terms. -/
def staticNames (f : RouteFunction) (terms : ClosedTerms) : List Name :=
  f.declaration.name :: (modulePaps f.P ++ terms.held)

/-- The certificate for the held closures gives a closed world with exactly these names.
All functions in it use the same tables. -/
theorem CertifiedIn.withStatics (cert : f.CertifiedIn input.whole need)
    (held : f.Certifies (modulePaps f.P ++ terms.held) input.whole need)
    (answers : f.externs.on = true → Source.Model.Externs.tables gives = f.externs)
    (known : ∀ ⦃entry⦄, entry ∈ f.contracts → entry ∈ Closing.mapContracts) :
    ∃ w : HeaderWorld CallbackFile.layout input.program
        (headerRouteBase (.tables gives) input.program),
      w.functions f ∧ w.Closed ∧
      (∀ name, w.Names name ↔ name ∈ f.staticNames terms) ∧
      (∀ codes, CodePointers input.program f.context codes → w.Named codes) ∧
      ∀ reserved allocation memory, f.Tables input.program reserved allocation memory →
        w.Tables reserved allocation memory := by
  have contains : input.program.input.Contains input.whole := .refl input.contains.nodup
  let members := fun g : RouteFunction =>
    ∃ fn decl code, g = {f with function := fn, declaration := decl, code} ∧
      decl.name ∈ f.staticNames terms ∧ g.CertifiedIn input.whole need
  let w := World.ofFiles (more := CallbackFile.layout) input.initialMemory_exists
    (RouteRuntime.base (asked := f.contracts) (externs := .tables gives)
      (fun _ => rfl) input.program known) rfl members
    (by
      rintro _ ⟨_, _, _, rfl, _⟩
      exact answers)
    (by
      rintro _ ⟨_, _, _, _, _, entry⟩
      exact ⟨_, _, entry, contains.upToLocals, ⟨RouteNeeds.all_extends _, fun _ => rfl⟩⟩)
    (by
      rintro _ ⟨_, _, _, rfl, _⟩ _ listed
      exact listed)
  have root : w.functions f := ⟨_, _, _, rfl, List.mem_cons_self, cert⟩
  have names : ∀ name, w.Names name ↔ name ∈ f.staticNames terms := by
    intro name
    constructor
    · rintro ⟨_, ⟨_, _, _, rfl, listed, _⟩, rfl⟩
      exact listed
    · intro listed
      rcases List.mem_cons.mp listed with same | other
      · exact ⟨_, root, same.symm⟩
      obtain ⟨fn, decl, code, same, certified⟩ :=
        (held.certified name other).resolve_left List.not_mem_nil
      exact ⟨_, ⟨fn, decl, code, rfl, same.symm ▸ listed, certified⟩, same⟩
  refine ⟨w, root, ?_, names, ?_, ?_⟩
  · rintro _ ⟨_, _, _, rfl, _⟩ name applied
    exact (names name).mpr (List.mem_cons_of_mem _ (List.mem_append_left _ applied))
  · rintro _ pointers _ ⟨_, _, _, rfl, _⟩
    exact pointers
  · rintro _ _ _ tables _ ⟨_, _, _, rfl, _⟩
    exact tables

/-- A program that reads only pointer globals starts with its statics in place. From that
heap, every extension by a caller graph has one layout at which all graph calls return. -/
def RunsWithStatics (f : RouteFunction) (input : Closing.Input) (terms : ClosedTerms)
    (gives : Source.Model.ForeignAnswers) : Prop :=
  let items := input.programCertificate.surfaceUnit.items
  let statics := terms.plan.statics items terms.statics
  let reserved := statics.PointerBlock input.program.input
  let codes := codePointerMap input.program f.context fun _ => .undefined
  ∃ w : HeaderWorld CallbackFile.layout input.program
        (headerRouteBase (.tables gives) input.program), ∃ initial first,
    w.functions f ∧ w.Closed ∧ w.Named codes ∧
    (∀ name, w.Names name ↔ name ∈ f.staticNames terms) ∧
    Global.initialMemory input.program.input = some initial ∧
    StaticWorld input.program.input items codes terms.plan first initial ∧
    GroundStatics.Placed input.program.input statics reserved first initial ∧
    ∀ digits : DigitTable, ∀ state,
      HeapGraph.Extended (callerCodes w.Names codes) terms.plan.state state →
      ∃ allocation memory, (first.withDigits digits).Extends allocation ∧
        allocation.digits = digits ∧
        Memory.State.PreservesReservedBlocks reserved initial memory ∧
        HeapHeld .all codes True reserved allocation state memory ∧
        w.GraphRuns reserved allocation state memory

/-- The same file certificates discharge the origins of closures in the initial heap and in
all subsequent argument allocations. The pointer check validates the types of the globals.
The only values used for the closed terms are the ones read back from the static plan. -/
theorem CertifiedIn.staticGraphs (cert : f.CertifiedIn input.whole need)
    (held : f.Certifies (modulePaps f.P ++ terms.held) input.whole need)
    (data : terms.Of input f) (gives : Source.Model.ForeignAnswers)
    (pointers : f.pointers = terms.statics.map (fun entry =>
      (entry.1, LP64ClightContext.sourceIdentifier entry.2)) := by kernel_rfl)
    (values : f.value = terms.plan.value input.programCertificate.surfaceUnit.items
      terms.statics := by rfl)
    (empty : f.cells = [] := by rfl)
    (objects : Closing.Input.tableObjectsCheck f.members f.pointers = true := by kernel_rfl)
    (answers : f.externs.on = true → Source.Model.Externs.tables gives = f.externs := by
      first | exact fun _ => rfl | exact fun on => absurd on Bool.false_ne_true)
    (known : ∀ ⦃entry⦄, entry ∈ f.contracts → entry ∈ Closing.mapContracts := by
      first | exact fun _ found => Closing.selectedContracts_subset found | known_contracts) :
    f.RunsWithStatics input terms gives := by
  obtain ⟨w, root, closed, names, named, tables⟩ := cert.withStatics held answers known
  let codes := codePointerMap input.program f.context fun _ => .undefined
  have pointed : CodePointers input.program f.context codes := codePointers_codePointerMap _ _ _
  obtain ⟨m, init, first, worlds⟩ := input.staticWorld data.sound
  have world := worlds codes (data.named.codesAt pointed)
  obtain ⟨placed, outside⟩ := input.staticWorld_placed init world data.reads
  have ready := world.writerTie (input := input) init CallbackFile.layout True first.digits.ghost
  have prior : terms.plan.state.CallbacksIn w.Names := by
    refine StaticPlan.callbacks data.sound ?_
    intro position listed cName arity fixed found
    exact (names _).mpr (List.mem_cons_of_mem _ (List.mem_append_right _
      (ClosedTerms.plan_of_check data.checked position listed cName arity fixed found)))
  let reserved := (terms.plan.statics input.programCertificate.surfaceUnit.items
    terms.statics).PointerBlock input.program.input
  refine ⟨w, m, first, root, closed, named codes pointed, names, init, world, placed, ?_⟩
  intro digits state graph
  have memory : HeapHeld .all codes True reserved (first.withDigits digits) terms.plan.state m :=
    TieHeld.heapHeld (projectionIds := dispatcherIds)
      ⟨world.relation fun source below inside => (outside _ inside).2 source below rfl,
        world.countsReady 0, world.routeTie .all True digits.ghost⟩
      fun block inside => (outside block inside).1
  have warm : w.Tables reserved (first.withDigits digits) m := by
    apply tables
    unfold Tables
    rw [pointers, values, empty]
    rw [pointers] at objects
    exact ⟨fun member h => (GroundStatics.placed_iff.mp placed).placedAt
      (Closing.Input.of_tableObjectsCheck objects member h), nofun⟩
  obtain ⟨a, after, ext, same, kept, placed, returns⟩ :=
    World.extendGraphs closed (named codes pointed) prior memory
      (fun _ => ⟨ready.byteSpace rfl, ready.byteOwner rfl⟩) warm graph
  exact ⟨a, after, ext, same, kept, placed, returns.runs (named codes pointed) placed⟩

end RouteFunction

end CertiLean.EndToEnd

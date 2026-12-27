/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.NestedRuns
public import CertiLean.Simulation.Concrete.Layers.SameCalls
public import CertiLean.Tactic.Certify.Route.Closures

/-!
# The claims in two programs with the same calls

A claim of the counted route speaks of a program through its symbols, its composite types, the names
of its functions and the calls of its functions. So it passes from a program to every program with
the same calls (`CertiLean.CompCert.V318.Concrete.SameCalls`), for example to the program where the
functions have other local names (`SameCalls.renameLocals`):

* the premises of the claims are the same in both programs: the code pointers
  (`CodePointers.congr`), the closed terms in place (`Closing.TablesWarm.congr`), the condition on
  strings (`RouteStrings.congr`), the runtimes at every nesting depth (`nestedRouteBase_congr`,
  `RouteLayers.congr`) and the runs of the closures of other functions
  (`RouteForeignClosuresAt.congr`);
* `ClightCallRunAtWarm.move`: a run of a function from a caller of the first program is one of the
  other function in the second program, when the calls of the function move (`CallMoves`);
* `RouteClosuresModuleCallRefines.move`: **the claim of the counted route passes to the second
  program**.

All results are for every pair of programs with the same calls (compiler IR → C refinement).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

variable {first second : CheckedProgram}

/-- The code maps of a program are those of every program with the same symbols. -/
theorem CodePointers.congr (same : SameCalls first second) {context : Direct.Context}
    {codes : Name → Value} (pointers : CodePointers first context codes) :
    CodePointers second context codes :=
  fun _ _ source block found =>
    pointers source block ((same.symbols source.identifier).symm.trans found)

/-- The casts of the arguments depend on the composite types of the program only. -/
theorem ArgumentsCasted.congr (composites : second.composites = first.composites)
    {runtime : Runtime.Interface} {memory : Memory.State} {types : List Clight.CType}
    {values : List Value} (casted : ArgumentsCasted first runtime memory types values) :
    ArgumentsCasted second runtime memory types values := by
  have casts : Scalar.cast (Memory.scalarContext second.composites) =
      Scalar.cast (Memory.scalarContext first.composites) := by rw [composites]
  induction casted with
  | nil => exact .nil
  | cons cast _ rest =>
      exact .cons ((congrFun (congrFun (congrFun (congrFun casts _) _) _) _).trans cast) rest

/-- **A run of a function from a caller of `first` is a run of the other function in `second`**: the
callee returns to the caller, so its run is one that returns to the empty continuation, which moves
(`CallMoves`). -/
theorem ClightCallRunAtWarm.move (composites : second.composites = first.composites)
    {function other : Clight.Function} (moves : CallMoves first function second other)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {resultTyped : CertiLean.Runtime.Value → Prop} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (run : ClightCallRunAtWarm good warm first runtime projectionIds function resultTyped arguments
      state finalState result) :
    ClightCallRunAtWarm good warm second runtime projectionIds other resultTyped arguments state
      finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds valid held related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, _, steps, rest⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps .stop temporary
      relation holds valid held related
      (moves.parameterTypes ▸ casted.congr composites.symm)
  obtain ⟨_, returning⟩ := ClightSemantics.Steps.returning_of_callReturn steps
  exact ⟨resultValue, finalMemory, finalAllocation, _,
    (moves.runs _ _ _ _ _ _ returning).callReturn (some temporary) caller callerLocals callerTemps
      continuation, rest⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

variable {first second : CheckedProgram}

/-- The closed terms are in place in a program when they are in every program with the same
symbols. -/
theorem Closing.TablesWarm.congr (same : SameCalls first second) {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {reserved : Block → Prop} {allocation : BlockAllocation} {memory : Memory.State}
    (held : Closing.TablesWarm members first.input pointers cells value reserved allocation memory) :
    Closing.TablesWarm members second.input pointers cells value reserved allocation memory := by
  refine ⟨fun member mem entry listed => ?_, fun entry listed => ?_⟩
  · obtain ⟨block, word, found, rest⟩ := held.1 member mem entry listed
    exact ⟨block, word, (same.symbols _).trans found, rest⟩
  · obtain ⟨slot, cell, target, slotSymbol, slotReserved, cellSymbol, rest⟩ := held.2 entry listed
    exact ⟨slot, cell, target, (same.symbols _).trans slotSymbol, slotReserved,
      (same.symbols _).trans cellSymbol, rest⟩

/-- The two programs define the same functions that read strings. -/
theorem RouteStrings.congr (same : SameCalls first second) :
    RouteStrings second = RouteStrings first := by
  have moved : ∀ {first second : CheckedProgram}, SameCalls first second →
      RouteStrings second → RouteStrings first := by
    rintro first second same (⟨op, reads, identifier, fundef, named, member⟩ |
      ⟨kind, op, reads, identifier, fundef, named, member⟩)
    · obtain ⟨fundef, member⟩ := (same.defined identifier).mp ⟨fundef, member⟩
      exact .inl ⟨op, reads, identifier, fundef, named, member⟩
    · obtain ⟨fundef, member⟩ := (same.defined identifier).mp ⟨fundef, member⟩
      exact .inr ⟨kind, op, reads, identifier, fundef, named, member⟩
  exact propext ⟨moved same, moved same.symm⟩

/-- The base runtimes of all nesting depths are the same for both programs. -/
theorem nestedRouteBase_congr (same : SameCalls first second)
    (base : MpzGhost → Runtime.Interface) :
    ∀ depth, nestedRouteBase second base depth = nestedRouteBase first base depth
  | 0 => rfl
  | depth + 1 => funext fun ghost => by
      simp only [nestedRouteBase, nestedRouteBase_congr same base depth,
        ClosureApplicationRuntimeLayer.extend_congr same]

/-- A runtime with the layers of the check of the bodies for a program has those for every program
with the same composite types. -/
theorem RouteLayers.congr (composites : second.composites = first.composites)
    {runtime : Runtime.Interface} {ghost : MpzGhost} {externs : Bool}
    (layers : RouteLayers first runtime ghost externs) :
    RouteLayers second runtime ghost externs :=
  { layers with data := layers.data.congr composites }

/-- A call that is a run of the function at its code pointer in `first` is one in `second`. -/
theorem Closing.CalleeRunWithin.move (moves : CallsMove first second)
    {base : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {code : Name → Value} {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {name : Name}
    {arguments : List SourceValue} {state finalState : CertiLean.Runtime.State}
    {result : SourceValue}
    (run : Closing.CalleeRunWithin first base projectionIds code good warm name arguments state
      finalState result) :
    Closing.CalleeRunWithin second base projectionIds code good warm name arguments state finalState
      result := by
  intro runtime reserved rootMemory returnType targetLocals rootAllocation
  obtain ⟨_, found, type, run⟩ :=
    run runtime reserved rootMemory returnType targetLocals rootAllocation
  obtain ⟨other, found, moved⟩ := moves found
  refine ⟨other, found, moved.type.trans type, ?_⟩
  intro reserved allocation memory argumentValues relation counts closures premises valid related
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, rest⟩ :=
    run reserved allocation memory argumentValues relation counts closures premises valid related
  exact ⟨resultValue, finalMemory, finalAllocation, traces, moved.runs _ _ _ _ _ _ steps, rest⟩

/-- **`lean_apply_n` may call the function of a declaration in the program when it may in the program
with renamed functions**: the program has this function at the same pointer, with some other local
names. -/
theorem Closing.ClosureCode.of_renameLocals {program : CheckedProgram}
    {renamings : Clight.Ident → Clight.Renaming}
    (fixes : ∀ name, (renamings name).Fixes program.input) {base : Concrete.Runtime.Interface}
    {codes : Name → Value} {declaration : Decl .impure} {function : Clight.Function}
    (code :
      Closing.ClosureCode (program.renameLocals renamings) base codes declaration function) :
    ∃ names : Clight.Renaming, names.Fixes program.input ∧
      Closing.ClosureCode program base codes declaration (function.renameLocals names) :=
  have ⟨name, found⟩ := program.findFunction_of_renameLocals code.found
  ⟨(renamings name).symm, (fixes name).symm, code.objects, found,
    (fundefType_renameLocals _ (.internal function)).trans code.type⟩

/-- The premise on the closures of other functions is the same in both programs. -/
theorem RouteForeignClosuresAt.congr (same : SameCalls first second) {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {codes : Name → Value} {built : List Name}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} {call : SourceCalls}
    {depth : Nat}
    (foreign :
      RouteForeignClosuresAt need base first projectionIds codes built warm call depth) :
    RouteForeignClosuresAt need base second projectionIds codes built warm call depth where
  keeps := foreign.keeps
  objects := foreign.objects
  runs entry entryHeap _ _ _ _ _ called := by
    rw [nestedRouteBase_congr same, RouteStrings.congr same]
    exact (foreign.runs entry entryHeap called).move same.calls

/-- **The claim of the counted route passes to every program with the same calls**
(`SameCalls`), for a function of this program to which the calls of `function` move
(`CallMoves`). -/
theorem RouteClosuresModuleCallRefines.move (same : SameCalls first second) {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {context : Direct.Context}
    {projectionIds : ProjectionHeaderClight.Identifiers} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {globals : GlobalInfo} {built : List Name} {P : List (Decl .impure)}
    {function other : Clight.Function} (moves : CallMoves first function second other)
    {declaration : Decl .impure} {code : Code .impure} {externs : Source.Model.Externs}
    {smallTags : Bool}
    (refines :
      RouteClosuresModuleCallRefines need base first context projectionIds members pointers cells
        value globals built P function declaration code externs smallTags) :
    RouteClosuresModuleCallRefines need base second context projectionIds members pointers cells
      value globals built P other declaration code externs smallTags := by
  intro codes codePointers warm transport mono tables calls depth foreign entry entryHeap arguments
    state entryState result bodyState typed bound execution
  have run := refines codes (codePointers.congr same.symm) warm transport mono
    (fun _ _ _ held => (tables held).congr same.symm) calls depth
    (fun below le => (foreign below le).congr same.symm) entry entryHeap arguments state entryState
    result bodyState typed bound execution
  rw [← nestedRouteBase_congr same, ← RouteStrings.congr same] at run
  exact run.move same.composites moves

end CertiLean.EndToEnd

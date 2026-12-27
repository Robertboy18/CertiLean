/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.FilledCells
public import CertiLean.Tactic.Certify.Route.Closures

/-!
# The claims of modules with closures at a memory with its once cells filled

A module that builds or applies closures runs after the initializers of its once cells as one
without closures does (`EndToEnd/Closing/FilledCells.lean`), when no initializer makes a closure
object. The initializers run at `noCode`, where the heap has no closure, so the tie holds after them
at every code map, and the function starts there at the code maps with the pointers of the program
(`CodePointers`).

* `AfterCells.built`: what holds after the initializers, for a module that builds closures and
  applies none; `RouteBuiltModuleCallRefines.fromTie`: its claim gives it;
* `AfterCells.closures`: the same for a module that applies closures, under the premise of its claim
  on the closures of other functions at each nesting depth (`RouteForeignClosuresAt`);
  `RouteClosuresModuleCallRefines.fromTie`: its claim gives it.

`AfterCells.FromTie.filledCellRuns` turns each into the claim from the initial memory
(`FilledCellRuns`), and `FilledCellRuns.evaluated` into the one without a hypothesis on the
initializers. All results are for every program and module (compiler IR → C refinement).
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A reader indexed by its closure code map. A heap that already contains closures
must use the same map during initialization and in the later call. -/
abbrev ReaderAtCodes := (Name → Value) → AfterCells

/-- Run a reader that makes no closure calls at the given code pointers. -/
def ReaderAtCodes.plain (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (globals : GlobalInfo)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs : Source.Model.Externs) (smallTags scalars : Bool) : ReaderAtCodes :=
  fun codes value reserved world state memory =>
    RunsAfterAt scalars codes globals base
      ((Source.Model.routePrims externs smallTags).withWarmCells
        (Closing.tablesStored pointers cells value))
      (Closing.TablesWarm members program.input pointers cells value) program projectionIds P
      function declaration code reserved world state memory

/-- Run a reader at the given code pointers with the foreign call premise at every nesting depth. -/
def ReaderAtCodes.applications (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (globals : GlobalInfo)
    (built : List Name) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (externs : Source.Model.Externs) (smallTags scalars : Bool) : ReaderAtCodes :=
  fun codes value reserved world state memory =>
    ∀ warm : (Block → Prop) → BlockAllocation → Memory.State → Prop,
      WarmTransport warm → WarmMono warm →
        (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
          Closing.TablesWarm members program.input pointers cells value reserved allocation
            memory) →
          ∀ (calls : Nat → SourceCalls) (depth : Nat),
            (∀ below ≤ depth,
              RouteForeignClosuresAt need base program projectionIds codes built warm
                (calls below) below) →
              RunsAfterAt scalars codes globals (nestedRouteBase program base (depth + 1))
                (((Source.Model.routePrims externs smallTags).withWarmCells
                  (Closing.tablesStored pointers cells value)).withApplyClosure
                    (MatchedApplyClosure
                      (gradedCalls
                        ((Source.Model.routePrims externs smallTags).withWarmCells
                          (Closing.tablesStored pointers cells value))
                        globals P built calls depth)))
                warm program projectionIds P function declaration code reserved world state
                memory

/-- **The function of a module that builds closures and applies none runs after the initializers**:
at every code map with the pointers of the program (`CodePointers`), where `context` is the function
table of the module, from every memory reached from the one that the initializers leave where the
statics are placed and the cells filled (`RunsAfterAt`), with no premise on the arguments. `globals`
gives the arity of every function that the module partially applies. The rest is as in
`AfterCells.tables`. -/
def AfterCells.built (base : MpzGhost → Runtime.Interface) (program : CheckedProgram)
    (context : Direct.Context) (projectionIds : ProjectionHeaderClight.Identifiers)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (globals : GlobalInfo)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs : Source.Model.Externs) (smallTags scalars : Bool) : AfterCells :=
  fun value reserved world state memory =>
    (scalars = true → ScalarHeapReady world state memory) ∧
      ∀ codes : Name → Value, CodePointers program context codes →
        ReaderAtCodes.plain base program projectionIds members pointers cells globals
          P function declaration code externs smallTags scalars codes value reserved world state memory

/-- **The function of a module that applies closures runs after the initializers**, under the
premise of its claim (`RouteClosuresModuleCallRefines`) on the closures of functions other than
`built`, which the module partially applies itself. Take a code map with the pointers of the program
(`CodePointers`), a premise `warm` on the callers that passes to later worlds and to more reserved
blocks and gives the placed statics and the filled cells, the calls of these closures as one
relation `calls below` for each nesting depth, and a depth such that they meet
`RouteForeignClosuresAt` at every depth `below ≤ depth`. Then the function runs from every memory
reached from the one that the initializers leave where `warm` holds (`RunsAfterAt`), over the
applications of these closures at `depth` (`gradedCalls`). The rest is as in `AfterCells.built`. -/
def AfterCells.closures (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (context : Direct.Context)
    (projectionIds : ProjectionHeaderClight.Identifiers) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (globals : GlobalInfo)
    (built : List Name) (P : List (Decl .impure)) (function : Clight.Function)
    (declaration : Decl .impure) (code : Code .impure) (externs : Source.Model.Externs) (smallTags scalars : Bool) :
    AfterCells :=
  fun value reserved world state memory =>
    (scalars = true → ScalarHeapReady world state memory) ∧
      ∀ codes : Name → Value, CodePointers program context codes →
        ReaderAtCodes.applications need base program projectionIds members pointers cells globals
          built P function declaration code externs smallTags scalars codes value reserved world state memory

variable {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {context : Direct.Context} {projectionIds : ProjectionHeaderClight.Identifiers}
  {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {globals : GlobalInfo}
  {built : List Name} {P : List (Decl .impure)} {function : Clight.Function}
  {declaration : Decl .impure} {code : Code .impure} {externs : Source.Model.Externs} {smallTags scalars : Bool}

/-- **The claim of a module that builds closures and applies none holds after the initializers**:
`RouteBuiltModuleCallRefines` at every value of the cells of their types gives `AfterCells.built`
wherever the counted route can start, at the switch `scalars` of the need (`reads`), when the tie
has the closures of the heap (`closures`). For every need, base runtime, program, module, tables,
function and body. -/
theorem RouteBuiltModuleCallRefines.fromTie (reads : need.scalars = scalars)
    (closures : (need.drops || need.closures) = true)
    (refines : ∀ value : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
        RouteBuiltModuleCallRefines need base program context projectionIds members pointers cells
          value globals P function declaration code externs smallTags) :
    (AfterCells.built base program context projectionIds members pointers cells globals P function
      declaration code externs smallTags scalars).FromTie need program projectionIds cells :=
  fun _ _ _ _ _ _ typed held valid =>
    ⟨fun on => held.tied.scalarHeap (reads.trans on), fun codes codePointers =>
      (refines _ typed codes codePointers).runsAfter reads closures held valid⟩

/-- **The claim of a module that applies closures holds after the initializers**:
`RouteClosuresModuleCallRefines` at every value of the cells of their types gives
`AfterCells.closures`, under the same premise on the closures of other functions, wherever the
counted route can start, at the switch `scalars` of the need (`reads`), when the tie has the
closures of the heap (`closures`). For every need, base runtime, program, module, tables, function
and body. -/
theorem RouteClosuresModuleCallRefines.fromTie (reads : need.scalars = scalars)
    (closures : (need.drops || need.closures) = true)
    (refines : ∀ value : Name → SourceValue,
      (∀ cell ∈ cells, GeneratedValueType (value cell.1) cell.2.1) →
        RouteClosuresModuleCallRefines need base program context projectionIds members pointers
          cells value globals built P function declaration code externs smallTags) :
    (AfterCells.closures need base program context projectionIds members pointers cells globals
      built P function declaration code externs smallTags scalars).FromTie need program
        projectionIds cells :=
  fun _ _ _ _ _ _ typed held valid =>
    ⟨fun on => held.tied.scalarHeap (reads.trans on),
      fun codes codePointers warm transport mono placed calls depth foreign =>
        (refines _ typed codes codePointers warm transport mono placed calls depth
          foreign).runsAfter reads closures held valid⟩

end CertiLean.EndToEnd

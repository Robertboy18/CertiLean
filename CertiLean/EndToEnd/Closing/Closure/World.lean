/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.SameCalls

/-!
# Worlds of certified functions

The claim of the counted route for a module that applies closures has a premise on the closures that
the module does not build: at each nesting depth their calls are runs of C functions
(`RouteForeignClosuresAt`). This module proves it for the closures of certified functions of the
same program, by induction on the depth.

* `RouteFunction`: a function with the data of its claim; `RouteFunction.Refines` is the claim and
  `RouteFunction.Certified` the claim with a C function that `lean_apply_n` may call
  (`Closing.ClosureCode`) and with the check of the setters and the deletions of its module
  (`Runtime.declsInPlace`);
* `RouteFunction.renameLocals`: the function with other names for the parameters, local variables,
  temporaries and labels of its C function. The claim is the same for all choices of these names
  (`RouteFunction.Refines.renameLocals`), so a certified function may have other local names in the
  program than in its certificate, and it passes from the program with renamed functions to the
  program (`RouteFunction.Refines.of_renameLocals`);
* `World`: a set of certified functions of one program, all at the same tie `need`;
* `World.calls depth`: the source runs of the functions of the world (`worldCalls`). The closures
  that such a run applies are those that the module of the function builds itself or are calls of the
  world one depth below, so at depth 0 there is none. `World.callsWith foreign` has the calls
  `foreign` of functions outside the world beside them. `World.calls_succ` says what a call at
  `depth + 1` is;
* `World.closuresRun`: **the premise holds for the calls of every world, at every depth**.
  `World.closuresRunWith` leaves the premise on the calls `foreign` only;
* `World.refines`: the claim of a function over the closures of a world, with no premise on
  closures; `World.refines_member` is the case of a function of the world;
* `World.ofModule`: the functions of one module are a world when each has its claim, and
  `World.refines_ofModule` is the claim of these functions over it. `HeaderWorld` is a world at the
  inline-closure header, where `certilean` states its claims.

A world has one tie for all its functions, since a call has to keep what the caller needs. Every
member assumes that the closed terms of all functions of the world are in place at the entry
(`World.Tables`). The code map gives every function that a member may partially apply its C function
(`CodePointers`). All results are for every program and every set of functions (compiler IR → C refinement).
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

/-- A function with the data of its claim of the counted route (`RouteClosuresModuleCallRefines`):
the function table `context` of its module, the inputs `members` and the tables of closed terms
`pointers` and `cells` with their values `value`, the arities `globals`, the functions `built` that
the module partially applies, its declarations `P`, whether it calls the tables of standard externs
(`externs`), whether its `cases` read only tags below `2 ^ 32` (`smallTags`), the contracts for numbers that
the module asks of a base runtime (`contracts`, see `RouteRuntime`), and the C function, the declaration and
the body of the function itself. -/
structure RouteFunction where
  context : Direct.Context
  members : List Closing.Input
  pointers : List (Name × Clight.Ident)
  cells : List (Name × Expr × Clight.Ident × Clight.Ident)
  value : Name → SourceValue
  globals : GlobalInfo
  built : List Name
  P : List (Decl .impure)
  function : Clight.Function
  declaration : Decl .impure
  code : Code .impure
  externs : Source.Model.Externs := .none
  smallTags : Bool := false
  contracts : List Contract.Entry := []

namespace RouteFunction

/-- The source primitives of the claim: those of the source model, with the calls of the tables of
standard externs when `f.externs` has them, with a `cases` that reads only tags below `2 ^ 32` when
`f.smallTags` holds, and with the values of the closed terms. -/
def primitives (f : RouteFunction) : CertiLean.Runtime.Primitives :=
  (Source.Model.routePrims f.externs f.smallTags).withWarmCells
    (Closing.tablesStored f.pointers f.cells f.value)

/-- The function with the data of its source runs. -/
def source (f : RouteFunction) : SourceFunction :=
  { f with primitives := f.primitives }

/-- The closed terms of the module of the function are in place (`Closing.TablesWarm`). -/
def Tables (f : RouteFunction) (program : CheckedProgram) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) : Prop :=
  Closing.TablesWarm f.members program.input f.pointers f.cells f.value reserved allocation memory

/-- The claim of the counted route of the function (`RouteClosuresModuleCallRefines`). -/
def Refines (f : RouteFunction) (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers) : Prop :=
  RouteClosuresModuleCallRefines need base program f.context projectionIds f.members f.pointers
    f.cells f.value f.globals f.built f.P f.function f.declaration f.code f.externs f.smallTags

/-- The function with the parameters, local variables, temporaries and labels of its C function
renamed by `names`. The other data of its claim, among them its source runs, stay. -/
def renameLocals (names : Clight.Renaming) (f : RouteFunction) : RouteFunction :=
  { f with function := f.function.renameLocals names }

/-- The renaming that changes no name leaves the function as it is. -/
@[simp]
theorem renameLocals_refl (f : RouteFunction) : f.renameLocals .refl = f := by
  simp only [renameLocals, Clight.Function.renameLocals_refl]

/-- **The claim is the same for all names of the local variables**: a function with its claim has it
under other local names, which leave the names of the definitions of the program alone. -/
theorem Refines.renameLocals {f : RouteFunction} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (refines : f.Refines need base program projectionIds) {names : Clight.Renaming}
    (fixed : names.Fixes program.input) :
    (f.renameLocals names).Refines need base program projectionIds :=
  RouteClosuresModuleCallRefines.move (.refl program) (.rename fixed f.function) refines

/-- **The claim passes from the program with renamed functions to the program**, for the function
under all names of its local variables. -/
theorem Refines.of_renameLocals {f : RouteFunction} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {renamings : Clight.Ident → Clight.Renaming}
    (fixes : ∀ name, (renamings name).Fixes program.input)
    (refines : f.Refines need base (program.renameLocals renamings) projectionIds)
    {names : Clight.Renaming} (fixed : names.Fixes program.input) :
    (f.renameLocals names).Refines need base program projectionIds :=
  RouteClosuresModuleCallRefines.move (SameCalls.renameLocals fixes).symm
    (.of_renameLocals fixes fixed f.function) refines

/-- The function has its claim, its body is that of a declaration of its module, the setters and the
deletions of this module act on objects with one reference (`inPlace`, a check that every
certificate of the route makes), and at every code map with the pointers of the program
`lean_apply_n` may call its C function for its closures. The program may have this C function under
other names of its local variables, which does not change its calls (`Refines.renameLocals`). -/
structure Certified (f : RouteFunction) (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers) : Prop where
  refines : f.Refines need base program projectionIds
  declared : f.declaration ∈ f.P
  isCode : f.declaration.value = .code f.code
  inPlace : CertiLean.Runtime.declsInPlace f.P = true
  closureCode :
    ∀ codes, CodePointers program f.context codes →
      ∃ names : Clight.Renaming, names.Fixes program.input ∧
        Closing.ClosureCode program Runtime.Interface.empty codes f.declaration
          (f.function.renameLocals names)

/-- The code of a certified function is a pointer at every code map with the pointers of the
program, as the block of a closure of this function asks. -/
theorem Certified.pointer {f : RouteFunction} {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (certified : f.Certified need base program projectionIds) {codes : Name → Value}
    (pointers : CodePointers program f.context codes) :
    ∃ block offset, codes f.declaration.name = .pointer block offset :=
  have ⟨_, _, code⟩ := certified.closureCode codes pointers
  code.pointer

end RouteFunction

/-- **A world**: a set `functions` of certified functions of `program`, all at the tie `need` and
over the base runtime `base`. The tie has the closures of the heap (`tied`) and the base runtime has
one trace (`silent`). -/
structure World (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers) where
  functions : RouteFunction → Prop
  certified : ∀ ⦃f⦄, functions f → f.Certified need base program projectionIds
  tied : (need.drops || need.closures) = true
  silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace

namespace World

variable {need : RouteConfig} {base : MpzGhost → Runtime.Interface} {program : CheckedProgram}
  {projectionIds : ProjectionHeaderClight.Identifiers}

/-- **The calls of closures at each nesting depth, over a world and calls `foreign` of other
functions**: `worldCalls` at the functions of the world. -/
def callsWith (w : World need base program projectionIds) (foreign : Nat → SourceCalls) :
    Nat → SourceCalls :=
  worldCalls (fun source => ∃ f, w.functions f ∧ f.source = source) foreign

/-- **The source runs of the functions of the world at each nesting depth**, whose applied closures
are those that a module of the world builds itself or closures of functions of the world. -/
def calls (w : World need base program projectionIds) : Nat → SourceCalls :=
  w.callsWith fun _ _ _ _ _ _ => False

/-- At depth 0 a world has no call. -/
theorem not_calls_zero (w : World need base program projectionIds) {name : Name}
    {arguments : List SourceValue} {state finalState : CertiLean.Runtime.State}
    {result : SourceValue} : ¬ w.calls 0 name arguments state finalState result := by
  simp [calls, callsWith, worldCalls]

/-- **A call of a world at `depth + 1`** runs the body of a function of the world, with an object
result, where the applied closures are those of the functions that its module builds or calls of the
world at the depths up to `depth`. -/
theorem calls_succ (w : World need base program projectionIds) {depth : Nat} {name : Name}
    {arguments : List SourceValue} {state finalState : CertiLean.Runtime.State}
    {result : SourceValue} :
    w.calls (depth + 1) name arguments state finalState result ↔
      ∃ f, w.functions f ∧ f.declaration.name = name ∧ result.IsObject ∧
        BodyCall f.primitives f.globals f.P f.declaration f.code
          (gradedCalls f.primitives f.globals f.P f.built w.calls depth) arguments state finalState
          result := by
  unfold calls callsWith
  rw [worldCalls_succ]
  constructor
  · rintro (called | ⟨_, ⟨f, member, rfl⟩, named, run⟩)
    · exact called.elim
    · exact ⟨f, member, named, run⟩
  · rintro ⟨f, member, named, run⟩
    exact .inr ⟨_, ⟨f, member, rfl⟩, named, run⟩

/-- The closed terms of all functions of the world are in place. -/
def Tables (w : World need base program projectionIds) (reserved : Block → Prop)
    (allocation : BlockAllocation) (memory : Memory.State) : Prop :=
  ∀ ⦃f⦄, w.functions f → f.Tables program reserved allocation memory

theorem tables_transport (w : World need base program projectionIds) : WarmTransport w.Tables :=
  fun _ _ _ _ _ held extension preserved _ member =>
    Closing.tablesWarm_transport _ _ _ _ _ _ _ _ _ _ (held member) extension preserved

theorem tables_mono (w : World need base program projectionIds) : WarmMono w.Tables :=
  fun _ _ _ _ larger held _ member => Closing.tablesWarm_mono _ _ _ _ _ larger (held member)

/-- The code map has the pointers of the program for the function tables of all functions of the
world. -/
def Named (w : World need base program projectionIds) (codes : Name → Value) : Prop :=
  ∀ ⦃f⦄, w.functions f → CodePointers program f.context codes

/-- **The premise on the closures of a world and of other functions holds at every depth when it
holds for those of the other functions**, from the callers where `warm` holds, which gives the
closed terms of the world (`tables`). By induction on the depth (`worldCalls_induction`): a call of
a function of the world at `depth + 1` is a run of its C function by its claim at `depth`, whose
premise is the statement at the depths up to `depth`. -/
theorem closuresRunWith (w : World need base program projectionIds) {codes : Name → Value}
    (named : w.Named codes) {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (tables :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        w.Tables reserved allocation memory)
    {foreign : Nat → SourceCalls}
    (others :
      ∀ depth,
        RouteForeignClosuresAt need base program projectionIds codes [] warm (foreign depth) depth)
    (depth : Nat) :
    RouteForeignClosuresAt need base program projectionIds codes [] warm (w.callsWith foreign depth)
      depth := by
  have primitives := fun f : RouteFunction =>
    (Source.Model.routePrims_keepsInPlace f.externs f.smallTags).withWarmCells
      (Closing.tablesStored f.pointers f.cells f.value)
  have keeps := keepInPlace_worldCalls (foreign := foreign)
    (functions := fun source => ∃ f, w.functions f ∧ f.source = source)
    (fun _ ⟨f, _, same⟩ => same ▸ primitives f)
    (fun _ ⟨_, member, same⟩ =>
      same ▸ ⟨(w.certified member).declared, (w.certified member).isCode⟩)
    fun depth => (others depth).keeps
  have objects := worldCalls_results (foreign := foreign)
    (functions := fun source => ∃ f, w.functions f ∧ f.source = source)
    fun depth _ _ _ _ _ => (others depth).objects
  have runs := worldCalls_induction (foreign := foreign)
    (functions := fun source => ∃ f, w.functions f ∧ f.source = source)
    (holds := fun depth name arguments state finalState result =>
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        Closing.CalleeRunWithin program
          (nestedRouteBase program base depth (MpzGhost.withMalloc entry entryHeap).headed)
          projectionIds codes
          (RouteTie need codes (RouteStrings program) (MpzGhost.withMalloc entry entryHeap).headed
            entry)
          warm name arguments state finalState result)
    (fun depth _ _ _ _ _ called entry entryHeap =>
      (others depth).runs entry entryHeap ⟨List.not_mem_nil, called⟩)
    (by
      rintro depth before _ ⟨f, member, rfl⟩ arguments state finalState result
        ⟨-, typed, entryState, bodyState, bound, execution, rfl⟩ entry entryHeap
      have certified := w.certified member
      have pointers : CodePointers program f.context codes := named member
      have own : ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
          f.Tables program reserved allocation memory := fun _ _ _ held => tables held member
      obtain ⟨names, fixed, code⟩ := certified.closureCode codes pointers
      exact code.calleeRun transport mono typed
        (certified.refines.renameLocals fixed codes pointers warm transport mono own
          (w.callsWith foreign) depth
          (fun below le => ⟨keeps below, fun called => objects below called,
            fun entry entryHeap _ _ _ _ _ called => before below le called.2 entry entryHeap⟩)
          entry entryHeap arguments state entryState result bodyState typed bound execution)
        (fun _ _ _ held => held.closureHeap w.tied)
        (nestedRouteBase_silent w.silent (depth + 1) _))
  exact ⟨keeps depth, fun called => objects depth called,
    fun entry entryHeap _ _ _ _ _ called => runs depth called.2 entry entryHeap⟩

/-- **The premise on the closures of a world is a theorem.** For every world and every nesting
depth, the calls of its functions at that depth (`World.calls`) meet `RouteForeignClosuresAt`, from
the callers where `warm` holds, which gives the closed terms of the world. -/
theorem closuresRun (w : World need base program projectionIds) {codes : Name → Value}
    (named : w.Named codes) {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (tables :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        w.Tables reserved allocation memory)
    (depth : Nat) :
    RouteForeignClosuresAt need base program projectionIds codes [] warm (w.calls depth) depth :=
  w.closuresRunWith named transport mono tables (fun depth => .none depth) depth

/-- **The claim of a function over the closures of a world**, with no premise on closures. Let
`warm` be a premise on the callers that passes to later worlds and to more reserved blocks and gives
the closed terms of the function (`own`) and of the world (`tables`). At every nesting depth every
terminating run of the body, whose applied closures are those that the module of the function builds
itself or calls of functions of the world, is a run of its C function under the counts and the
tie. -/
theorem refines (w : World need base program projectionIds) {codes : Name → Value}
    (named : w.Named codes) {f : RouteFunction} (claim : f.Refines need base program projectionIds)
    (codePointers : CodePointers program f.context codes)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (own :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        f.Tables program reserved allocation memory)
    (tables :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        w.Tables reserved allocation memory)
    (depth : Nat) :
    RouteWarmModuleCallRefinesAt codes f.globals need (nestedRouteBase program base (depth + 1))
      (f.primitives.withApplyClosure
        (MatchedApplyClosure
          (gradedCalls f.primitives f.globals f.P f.built w.calls depth)))
      warm program projectionIds f.P f.function f.declaration f.code :=
  claim codes codePointers warm transport mono own w.calls depth fun below _ =>
    (w.closuresRun named transport mono tables below).except (List.nil_subset _)

/-- **Every function of a world refines over the closures of the world**, at every nesting depth,
from the callers with the closed terms of the world in place: `World.refines` at a function of the
world. -/
theorem refines_member (w : World need base program projectionIds) {codes : Name → Value}
    (named : w.Named codes) {f : RouteFunction} (member : w.functions f) (depth : Nat) :
    RouteWarmModuleCallRefinesAt codes f.globals need (nestedRouteBase program base (depth + 1))
      (f.primitives.withApplyClosure
        (MatchedApplyClosure
          (gradedCalls f.primitives f.globals f.P f.built w.calls depth)))
      w.Tables program projectionIds f.P f.function f.declaration f.code :=
  w.refines named (w.certified member).refines (named member) w.tables_transport w.tables_mono
    (fun _ _ _ held => held member) (fun _ _ _ held => held) depth

/-- **The functions of one module are a world when each has its claim** (`claims`, what
`CalleeEntryReady.routeClosuresModuleCallRefines_linked` gives for every declaration of the module)
and the module passes the check of its setters and deletions (`inPlace`): the functions `names`,
those of the module that `lean_apply_n` may call for their closures (`closureCode`). -/
def ofModule (tied : (need.drops || need.closures) = true)
    (silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace)
    {context : Direct.Context} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {globals : GlobalInfo} {built : List Name} {P : List (Decl .impure)}
    {externs : Source.Model.Externs} {smallTags : Bool}
    {functions : Name → Option Clight.Function}
    (inPlace : CertiLean.Runtime.declsInPlace P = true)
    (claims :
      ∀ declaration ∈ P, ∀ {code : Code .impure}, declaration.value = .code code →
        ∀ {function : Clight.Function}, functions declaration.name = some function →
          RouteClosuresModuleCallRefines need base program context projectionIds members pointers
            cells value globals built P function declaration code externs smallTags)
    (names : List Name)
    (closureCode :
      ∀ codes, CodePointers program context codes →
        Closing.BuiltCode program Runtime.Interface.empty functions P codes names) :
    World need base program projectionIds where
  functions f :=
    ∃ declaration ∈ P, declaration.name ∈ names ∧
      ∃ code, declaration.value = .code code ∧
        ∃ function, functions declaration.name = some function ∧
          f = { context, members, pointers, cells, value, globals, built, P, function, declaration,
                code, externs, smallTags }
  certified := by
    rintro _ ⟨declaration, declared, named, code, isCode, function, mapped, rfl⟩
    refine ⟨claims declaration declared isCode mapped, declared, isCode, inPlace,
      fun codes pointers => ?_⟩
    obtain ⟨other, found, target⟩ := closureCode codes pointers declaration declared named
    refine ⟨.refl, .refl _, ?_⟩
    rw [Clight.Function.renameLocals_refl]
    exact Option.some.inj (found.symm.trans mapped) ▸ target
  tied := tied
  silent := silent

/-- Discharge the callback hypothesis of a caller certificate at the program's resolved
symbols. Calls already justified by partial applications remain the caller's responsibility.
The same evidence works for every placement satisfying the module tables. -/
theorem moduleCallbacks (tied : (need.drops || need.closures) = true)
    (silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace)
    {context : Direct.Context} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {globals : GlobalInfo} {built : List Name} {P : List (Decl .impure)}
    {externs : Source.Model.Externs} {smallTags : Bool}
    {functions : Name → Option Clight.Function}
    (inPlace : CertiLean.Runtime.declsInPlace P = true)
    (claims :
      ∀ declaration ∈ P, ∀ {code : Code .impure}, declaration.value = .code code →
        ∀ {function : Clight.Function}, functions declaration.name = some function →
          RouteClosuresModuleCallRefines need base program context projectionIds members pointers
            cells value globals built P function declaration code externs smallTags)
    (names : List Name)
    (closureCode :
      ∀ codes, CodePointers program context codes →
        Closing.BuiltCode program Runtime.Interface.empty functions P codes names)
    (other : Name → Value) (depth : Nat) :
    ∀ below ≤ depth, RouteForeignClosuresAt need base program projectionIds
      (codePointerMap program context other) built
      (Closing.TablesWarm members program.input pointers cells value)
      ((ofModule tied silent inPlace claims names closureCode).calls below) below := by
  intro below _
  refine RouteForeignClosuresAt.except ?_ (List.nil_subset _)
  refine (ofModule tied silent inPlace claims names closureCode).closuresRun ?_
    (Closing.tablesWarm_transport _ _ _ _ _) (Closing.tablesWarm_mono _ _ _ _ _) ?_ below
  · rintro _ ⟨_, _, _, _, _, _, _, rfl⟩
    exact codePointers_codePointerMap program context other
  · rintro _ _ _ held _ ⟨_, _, _, _, _, _, _, rfl⟩
    exact held

/-- **The functions of a module refine over the closures of their own module**
(`World.ofModule`), with no premise on closures: at every code map with the pointers of the program
and every nesting depth, from the callers with the closed terms of the module in place, every
terminating run of the body of a declaration of the module, whose applied closures are those of the
functions `built` and `names`, is a run of its C function under the counts and the tie. It is
`World.refines` at the world of the module. -/
theorem refines_ofModule (tied : (need.drops || need.closures) = true)
    (silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace)
    {context : Direct.Context} {members : List Closing.Input}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {globals : GlobalInfo} {built : List Name} {P : List (Decl .impure)}
    {externs : Source.Model.Externs} {smallTags : Bool}
    {functions : Name → Option Clight.Function}
    (inPlace : CertiLean.Runtime.declsInPlace P = true)
    (claims :
      ∀ declaration ∈ P, ∀ {code : Code .impure}, declaration.value = .code code →
        ∀ {function : Clight.Function}, functions declaration.name = some function →
          RouteClosuresModuleCallRefines need base program context projectionIds members pointers
            cells value globals built P function declaration code externs smallTags)
    (names : List Name)
    (closureCode :
      ∀ codes, CodePointers program context codes →
        Closing.BuiltCode program Runtime.Interface.empty functions P codes names)
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (claim :
      RouteClosuresModuleCallRefines need base program context projectionIds members pointers cells
        value globals built P function declaration code externs smallTags) :
    ∀ codes, CodePointers program context codes → ∀ depth,
      RouteWarmModuleCallRefinesAt codes globals need (nestedRouteBase program base (depth + 1))
        (((Source.Model.routePrims externs smallTags).withWarmCells
          (Closing.tablesStored pointers cells value)).withApplyClosure
            (MatchedApplyClosure
              (gradedCalls
                ((Source.Model.routePrims externs smallTags).withWarmCells
                  (Closing.tablesStored pointers cells value))
                globals P built (ofModule tied silent inPlace claims names closureCode).calls depth)))
        (Closing.TablesWarm members program.input pointers cells value) program projectionIds P
        function declaration code := by
  intro codes codePointers depth
  refine (ofModule tied silent inPlace claims names closureCode).refines (codes := codes) ?_
    (f := { context, members, pointers, cells, value, globals, built, P, function, declaration,
            code, externs, smallTags }) claim codePointers
    (Closing.tablesWarm_transport members program.input pointers cells value)
    (Closing.tablesWarm_mono members program.input pointers cells value) (fun _ _ _ held => held) ?_
    depth
  · rintro _ ⟨_, _, _, _, _, _, _, rfl⟩
    exact codePointers
  · rintro _ _ _ held _ ⟨_, _, _, _, _, _, _, rfl⟩
    exact held

end World

/-- A world at the inline-closure header: over the base runtimes `base` and the generated-main projection
identifiers, as the claims `HeaderRouteClosuresModuleCallRefines`, which hold at every `base` with the contracts of
their module (`RouteRuntime`). -/
abbrev HeaderWorld (need : RouteConfig) (program : CheckedProgram) (base : MpzGhost → Runtime.Interface) :=
  World need base program Program.GeneratedMainInlineHeader.identifiers.projection

/-- Specialize a module proof at the code pointers resolved from its own program. The
fallback is arbitrary for names without a resolved symbol. Complete placements supply
the scalar fields, so only the original warm tables are needed at those memories. -/
theorem RouteWarmModuleCallRefinesAt.programRuns
    {program : CheckedProgram} {context : Direct.Context} {globals : GlobalInfo}
    {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines : ∀ codes, CodePointers program context codes →
      RouteWarmModuleCallRefinesAt codes globals need base primitives warm program projectionIds P
        function declaration code) (other : Name → Value) :
    CountedStaticReachedRunsAt (codePointerMap program context other) program
      (fun entry heap => base (MpzGhost.withMalloc entry heap).headed)
      projectionIds (primitives.closeCallsAt globals P) (nonvoidEntries declaration.params.toList)
      (AtComplete program (codePointerMap program context other) warm) function declaration code :=
  (refines _ (codePointers_codePointerMap program context other)).reachedRuns .complete

end CertiLean.EndToEnd

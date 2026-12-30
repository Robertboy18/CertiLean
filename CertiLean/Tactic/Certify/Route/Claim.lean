/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Route.Check
public import CertiLean.Contract.Rows.ObjectTagDrops
public import CertiLean.EndToEnd.Closing.CompleteReached
public import CertiLean.EndToEnd.Closing.Counted.ContractReached
public import CertiLean.EndToEnd.Closing.Counted.StaticReached
public import CertiLean.EndToEnd.Closing.Route.Callee
public import CertiLean.EndToEnd.Closing.Scalar.Shaped
public import CertiLean.EndToEnd.Closing.Warm.Tables
public import CertiLean.EndToEnd.Closing.Words
public import CertiLean.Simulation.Concrete.Body.Exclusive
public import CertiLean.Tactic.Certify.Route.Functions
public import CertiLean.Tactic.Certify.Route.Module
public import CertiLean.Tactic.Certify.Route.OwnedTables
public import CertiLean.Tactic.Certify.Route.Reached

/-!
# The claim of the counted route

* `RouteModuleCallRefinesOver need base`: every terminating run of a declaration of the module is a
  run of its C function under the counts and the tie `RouteTie need`.
* `RouteWarmModuleCallRefinesAt codes globals need base`: the claim at one code map of the closures
  and one table of the arities of the partial applications, over any primitives and any premise on
  the callers. A body that builds or applies closures has it at the code pointers of its program
  (`CertiLean.Tactic.Certify.Route.Closures`).
* `RouteTablesModuleCallRefinesOver need base`: the same for a module whose bodies read closed terms,
  from the callers whose memory has the statics placed and the once cells filled
  (`Closing.TablesWarm`).
* `RouteWarmModuleCallRefinesAt.runFrom`: from the claim to the memories reached from any starts where
  the caller conditions and the tie hold, such as a memory whose once cells are filled.
* `CountedReachedRuns.of_route`, `CountedStaticReachedRuns.of_route`: from the claims to the
  memories reached from the initial memory, where every part of the tie is proved and only the
  premise of the once cells is left, for bodies that read no scalar field.
* `RouteWarmModuleCallRefinesAt.reachedRuns`: the same at one code map and one table of arities,
  under a caller premise that gives what the bodies ask (`ReachedPremise`);
  `RouteWarmModuleCallRefinesOver.reachedRuns`: at every code map, for a module without closures.
  With reads of scalar fields the premise says that the scalar area of every constructor object is
  filled (`ScalarsFilled`), since `lean_alloc_ctor` leaves it undefined, or that the memory is a
  complete one (`AtComplete`, over other starts `AtCompleteFrom`), where each constructor object is
  placed with all its scalar fields.

All results are for every program and module. Every claim has two switches
(`Source.Model.routePrims`), and a module that needs neither has its claim at `false` and `false`,
over `Source.Model.prims`. At `externs = .tables gives` the source model has the calls of the tables of
standard externs (`Primitives.withTables`), and the runtime has their contracts (`externBase`). At
`smallTags = true` a `cases` of the source model reads only tags below `2 ^ 32`
(`Primitives.smallTags`), so that a default arm may be taken: the C code reads the tag of an object
with `lean_obj_tag`, which has 32 bits, and a boxed scalar can hold 63.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost

/-- The abstract allocation model. Entry objects are read from the source heap.
A later object is read from the extent of its allocation, including the eight-byte
size prefix. This model makes no claim about digit pointers. -/
noncomputable def abstractHeap (a : BlockAllocation) (heap : CertiLean.Runtime.Heap) :
    MpzGhost where
  mpzOf m b :=
    open Classical in
    if ∃ address, address < a.sourceNext ∧ a.embedding address = b then
      (ofHeap a heap).mpzOf m b
    else extentOf fun offset => m.maximumPermission b (offset - 8)

/-- Every mapped integer is an entry object, independently of its concrete digits. -/
theorem abstractHeap_ties (a : BlockAllocation) (heap : CertiLean.Runtime.Heap)
    (m : Memory.State) : (abstractHeap a heap).Ties a heap m := by
  intro address object value below found payload
  have mapped : ∃ other, other < a.sourceNext ∧ a.embedding other = a.embedding address :=
    ⟨address, below, rfl⟩
  simpa only [abstractHeap, ite_eq_left mapped] using ofHeap_ties a heap m below found payload

end CertiLean.CompCert.V318.Concrete.Runtime.MpzGhost

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header
open CertiLean.Tactic.Certify.ArrayCall (arrayEntries)

/-- **The claim of the counted route** over the runtime `base` of a ghost: for every code map of the
closures, entry world and entry heap, every terminating run of `code`, the body of `declaration` in
the module `P`, from typed arguments, in the source model whose calls of a declaration of `P` run
its body, is a `ClightCallRunAt` of `function` under the counts and the tie `RouteTie need` at the
headed ghost of `MpzGhost.withMalloc entry entryHeap`, from the arguments of the parameters that are
not void. The entry world has a table of digits, which says for which number a pointer to digits stands
(`BlockAllocation.digits`), so the claim holds for every such table. The arguments have no premise but their
types; what the bodies read of the memory is in the tie, one part for each kind of node in `need`. At `externs = .tables gives` the source model also has the
calls of the tables of standard externs. At `smallTags = true` a `cases` of it reads only tags below
`2 ^ 32`: the claim then says nothing about a run that takes a `cases` on a larger one. -/
def RouteModuleCallRefinesOver (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs : Source.Model.Externs := .none) (smallTags : Bool := false) : Prop :=
  ∀ (codes : Name → Value) (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments
    state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model ((Source.Model.routePrims externs smallTags).closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model ((Source.Model.routePrims externs smallTags).closeCalls P)) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAt
      (WithCounts 0
        (RouteTie need codes (RouteStrings program) (MpzGhost.withMalloc entry entryHeap).headed
          entry))
      program
      (base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- One warm call with the same reader for the caller tie and runtime.
The reader is fixed before quantifying over the target memory. -/
def RouteWarmCallRefinesWith
    (reader : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (codes : Name → Value) (globals : GlobalInfo) (need : RouteConfig)
    (base : MpzGhost → Runtime.Interface) (primitives : CertiLean.Runtime.Primitives)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (strings : Prop) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) (arguments : List SourceValue)
    (state entryState : CertiLean.Runtime.State) (result : SourceValue)
    (bodyState : CertiLean.Runtime.State) : Prop :=
  ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (primitives.closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCallsAt globals P)) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAtWarm
      (WithCounts 0
        (RouteTie need codes strings (reader entry entryHeap).headed
          entry))
      warm program
      (base (reader entry entryHeap).headed)
      projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- A warm module claim for a specified entry reader, at one code map. -/
def RouteWarmModuleCallRefinesWith
    (reader : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (codes : Name → Value) (globals : GlobalInfo) (need : RouteConfig)
    (base : MpzGhost → Runtime.Interface) (primitives : CertiLean.Runtime.Primitives)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (strings : Prop := RouteStrings program) : Prop :=
  ∀ entry entryHeap arguments state entryState result bodyState,
    RouteWarmCallRefinesWith reader codes globals need base primitives warm program projectionIds P function
      declaration code strings entry entryHeap arguments state entryState result bodyState

/-- **One call under the claim of the counted route from warm callers**: when the arguments are typed
and bound and the body `code` of `declaration` terminates from `entryState`, the C function
`function` has the run in every memory that meets `warm` (`ClightCallRunAtWarm`), under the counts
and the tie at the headed ghost of `MpzGhost.withMalloc entry entryHeap`. The claims say this for all
calls (`RouteWarmModuleCallRefinesAt`) or for those of some callers
(`RouteWarmModuleCallRefinesFrom`). -/
def RouteWarmCallRefines (codes : Name → Value) (globals : GlobalInfo) (need : RouteConfig)
    (base : MpzGhost → Runtime.Interface) (primitives : CertiLean.Runtime.Primitives)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (strings : Prop) (entry : BlockAllocation)
    (entryHeap : CertiLean.Runtime.Heap) (arguments : List SourceValue)
    (state entryState : CertiLean.Runtime.State) (result : SourceValue)
    (bodyState : CertiLean.Runtime.State) : Prop :=
  RouteWarmCallRefinesWith MpzGhost.withMalloc codes globals need base primitives warm program
    projectionIds P function declaration code strings entry entryHeap arguments state entryState
    result bodyState

/-- **The claim of the counted route from warm callers, at one code map** `codes` of the closures
and the arities `globals` of the partial applications, over the source primitives `primitives` and
the premise `warm` on the reserved blocks, the world and the memory of a caller: as
`RouteModuleCallRefinesOver`, with the source runs over `primitives`, where `pap g ys` allocates a
closure of `g` at the arity that `globals` gives (`closeCallsAt`), and with a Clight run from every
memory that meets `warm` (`ClightCallRunAtWarm`). A body that builds or applies closures has the
claim at the code pointers of its program (`CodePointers`). The predicate `strings` says when
the caller must provide string and thunk representations. The default includes runtime tables.
`RouteWarmCallRefines` is what it says of one call. -/
def RouteWarmModuleCallRefinesAt (codes : Name → Value) (globals : GlobalInfo) (need : RouteConfig)
    (base : MpzGhost → Runtime.Interface) (primitives : CertiLean.Runtime.Primitives)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (strings : Prop := RouteStrings program) : Prop :=
  ∀ entry entryHeap arguments state entryState result bodyState,
    RouteWarmCallRefines codes globals need base primitives warm program projectionIds P function
      declaration code strings entry entryHeap arguments state entryState result bodyState

/-- **The claim of the counted route from warm callers**: `RouteWarmModuleCallRefinesAt` at every
code map of the closures, with the arities of the declarations of the module. -/
def RouteWarmModuleCallRefinesOver (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ codes : Name → Value,
    RouteWarmModuleCallRefinesAt codes (GlobalInfo.ofDecls P) need base primitives warm program
      projectionIds P function declaration code

/-- **The claim of the counted route with closed terms**: `RouteWarmModuleCallRefinesOver` over the
source primitives whose calls of the names of the table of statics `pointers` and of the table of once
cells `cells` return their values `value`, from the callers whose memory has the statics placed at
the direct context of every input of `members` and the cells filled with these values
(`Closing.TablesWarm`). At `externs = .tables gives` the source primitives also have the calls of the tables
of standard externs, and at `smallTags = true` a `cases` reads only tags below `2 ^ 32`. -/
def RouteTablesModuleCallRefinesOver (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs : Source.Model.Externs := .none) (smallTags : Bool := false) : Prop :=
  RouteWarmModuleCallRefinesOver need base
    ((Source.Model.routePrims externs smallTags).withWarmCells
      (Closing.tablesStored pointers cells value))
    (Closing.TablesWarm members program.input pointers cells value) program projectionIds P function
    declaration code

/-- The base runtime of the claims at the inline-closure header, at the ghost `ghost`: the data runtime
layers over `dispatcherBase` at the generated-main projection identifiers with the contracts of the
`Int` arithmetic. The contracts of the registry, of the Nat arithmetic and of the tables of arrays,
strings and thunks come on top of it (`headerRouteBase`). -/
noncomputable def routeBase (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  IntArithRun.extend
    (DataRuntime dispatcherBase program Program.GeneratedMainInlineHeader.identifiers.projection)
    ghost

/-- The base runtime has the contracts of the `Int` arithmetic, at every ghost. -/
theorem routeBase_intArith (program : CheckedProgram) (ghost : MpzGhost) :
    ContractLayer.IncludesOf Contract.IntArith.family.entries (routeBase program ghost) ghost :=
  ContractLayer.includesOf_union _ _ _

/-- The base runtime has the data layers at the generated-main projection identifiers, with and without
the contracts of the tables. -/
theorem externBase_data (externs : Source.Model.Externs) (program : CheckedProgram) (ghost : MpzGhost) :
    DataRuntimeIncludes (externBase externs (routeBase program) ghost) program
      Program.GeneratedMainInlineHeader.identifiers.projection :=
  externBase_of_lift
    (holds := fun _ runtime =>
      DataRuntimeIncludes runtime program Program.GeneratedMainInlineHeader.identifiers.projection)
    (fun added includes => includes.lift added)
    (fun _ => (DataRuntimeIncludes.dataRuntime _ _ _).lift _) ghost

/-- The base runtime has the contracts of the `Int` arithmetic, with and without those of the
tables. -/
theorem externBase_intArith (externs : Source.Model.Externs) (program : CheckedProgram) (ghost : MpzGhost) :
    ContractLayer.IncludesOf Contract.IntArith.family.entries
      (externBase externs (routeBase program) ghost) ghost :=
  externBase_of_lift
    (holds := fun ghost runtime =>
      ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (fun added includes => includes.lift added) (routeBase_intArith program) ghost

/-- Every runtime with the contracts of the registry, of the `Nat` arithmetic and of the tables of
arrays, strings and thunks added has those that the calls of the tables use. -/
theorem contractArrayRuntimeOver_arrays (base : Runtime.Interface) (ghost : MpzGhost) :
    ContractLayer.IncludesOf tableRunEntries (contractArrayRuntimeOver base ghost) ghost :=
  (ContractLayer.includesOf_union
    (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries) base ghost).mono
    fun _ found => List.mem_append_left _ (match List.mem_append.mp found with
      | .inl registered =>
        List.mem_append_left _ (Contract.mem_layerRegistry_of_mem_registry registered)
      | .inr array => List.mem_append_right _ array)

/-- **The runtime with every outcome of all contracts**, at the ghost `ghost`: the base runtime
`routeBase`, at `externs = .tables gives` with the contracts of the tables of standard externs
(`externBase`), and with those of the registry, of the `Nat` arithmetic and of the tables of arrays,
strings and thunks (`contractArrayRuntimeOver`). The claims are about every base runtime with the contracts of their own
module (`RouteRuntime`), and this is one of them for every function map (`RouteRuntime.base`). -/
noncomputable abbrev headerRouteBase (externs : Source.Model.Externs) (program : CheckedProgram)
    (ghost : MpzGhost) : Runtime.Interface :=
  contractArrayRuntimeOver (externBase externs (routeBase program) ghost) ghost

/-- The contracts of the runtime `headerRouteBaseAt`: `asked` and, with the tables of standard externs, those that the
calls of the tables use. -/
def askedEntries (externs : Source.Model.Externs) (asked : List Contract.Entry) : List Contract.Entry :=
  match externs with
  | .none => asked
  | .tables _ => tableRunEntries ++ asked

/-- **The runtime with the contracts that a claim asks for and no other ones**, at the ghost `ghost`, with every
outcome that they admit: over the data layers the contracts `asked` and, at `externs = .tables gives`, those of the
tables of standard externs (`RouteRuntime.least`). At `asked = []` and without the tables it is the runtime of the
data layers alone. -/
noncomputable def headerRouteBaseAt (asked : List Contract.Entry) (externs : Source.Model.Externs)
    (program : CheckedProgram) (ghost : MpzGhost) : Runtime.Interface :=
  externalUnion (externBase externs (fun _ => DataRuntime dispatcherBase program
      Program.GeneratedMainInlineHeader.identifiers.projection) ghost)
    (ContractLayer.Call (askedEntries externs asked) ghost _)

/-! ## The base runtimes of the claims -/

/-- **What the check of the counted route asks of a runtime** `runtime` at the ghost `ghost`, in a
program with the inline-closure header: the data layers at the projection identifiers of this header,
the layer of `lean_alloc_closure` and `lean_closure_set`, and with calls of the tables of standard
externs (`externs`) the contracts of the readers of boxed scalars. Nothing here is about the answers of
the foreign calls. -/
structure RouteLayers (program : CheckedProgram) (runtime : Runtime.Interface) (ghost : MpzGhost)
    (externs : Bool) : Prop where
  data :
    DataRuntimeIncludes runtime program Program.GeneratedMainInlineHeader.identifiers.projection
  closures : ClosureRuntimeLayer.Includes runtime
  unboxes : externs = true → ContractLayer.IncludesOf Contract.objectUnboxEntries runtime ghost

/-- **What the claims of the counted route ask of the base runtimes** `base` in a program with the
inline-closure header: at every ghost the layers of the check of the bodies (`RouteLayers`) and the
contracts `asked`, and one trace. The list `asked` belongs to the module of the claim and goes by family: for each family
of functions of `lean.h` with a member in the function map of the module it has all contracts of this family, which are
those of the runtime functions for big numbers (`Closing.selectedContracts`). A module without such functions asks for
none. With calls of the tables of standard externs it also asks for the contracts of these tables, where the foreign calls
have the answers of the switch `externs`, and for those that the calls of the tables use (`tableRunEntries`). The premise
asks for some outcome of each call that a contract admits, so a runtime with one result for each call meets it
(`RouteRuntime.chosen`). The runs of a claim are those of `base` itself, for a module that applies closures with the calls
of `lean_apply_n` added (`nestedRouteBase`). -/
structure RouteRuntime (program : CheckedProgram) (base : MpzGhost → Runtime.Interface)
    (externs : Source.Model.Externs) (asked : List Contract.Entry) : Prop where
  layers : ∀ ghost, RouteLayers program (base ghost) ghost externs.on
  tables :
    externs.on = true →
      ∀ ghost, ContractLayer.IncludesOf (routeTableEntries externs.gives) (base ghost) ghost
  arrays :
    externs.on = true → ∀ ghost, ContractLayer.IncludesOf tableRunEntries (base ghost) ghost
  contracts : ∀ ghost, ContractLayer.IncludesOf asked (base ghost) ghost
  silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace

section RouteRuntime

variable {program : CheckedProgram} {base : MpzGhost → Runtime.Interface} {externs : Source.Model.Externs}
  {asked : List Contract.Entry}

/-- The base runtimes have the data layers. -/
theorem RouteRuntime.data (runtime : RouteRuntime program base externs asked) (ghost : MpzGhost) :
    DataRuntimeIncludes (base ghost) program Program.GeneratedMainInlineHeader.identifiers.projection :=
  (runtime.layers ghost).data

/-- The base runtimes have the adapted `lean_is_scalar`. -/
theorem RouteRuntime.isScalar (runtime : RouteRuntime program base externs asked) (ghost : MpzGhost) :
    IsScalarRuntimeLayer.Includes (base ghost) :=
  (runtime.layers ghost).data.isScalar

/-- The base runtimes have the reference counts. -/
theorem RouteRuntime.refCount (runtime : RouteRuntime program base externs asked) (ghost : MpzGhost) :
    RefCountRuntimeLayer.Includes (base ghost) :=
  (runtime.layers ghost).data.refCount

/-- They have each part of the contracts. -/
theorem RouteRuntime.part {fewer : List Contract.Entry} (runtime : RouteRuntime program base externs asked)
    (sub : fewer ⊆ asked) (ghost : MpzGhost) : ContractLayer.IncludesOf fewer (base ghost) ghost :=
  (runtime.contracts ghost).mono fun _ found => sub found

/-- Base runtimes with the contracts of the tables serve a module without calls of them, and one whose
foreign calls have the same answers. Those with more contracts serve a claim that asks for fewer. -/
theorem RouteRuntime.any {provided : Source.Model.Externs} {fewer : List Contract.Entry}
    (runtime : RouteRuntime program base provided asked)
    (same : externs.on = true → provided = externs)
    (sub : ∀ ⦃entry⦄, entry ∈ fewer → entry ∈ asked) : RouteRuntime program base externs fewer :=
  { runtime with
    layers := fun ghost => { runtime.layers ghost with
      unboxes := fun on => (runtime.layers ghost).unboxes ((congrArg _ (same on)).trans on) }
    tables := fun on => by
      obtain rfl := same on
      exact runtime.tables on
    arrays := fun on => runtime.arrays ((congrArg _ (same on)).trans on)
    contracts := fun ghost => (runtime.contracts ghost).mono sub }

/-- **The runtime with the contracts that a claim asks for and no other ones** (`headerRouteBaseAt`) meets the
premise, for all contracts and with or without calls of the tables. So no list of contracts makes a claim empty, and a
fact that follows from a claim and does not name the runtime holds. -/
theorem RouteRuntime.least (asked : List Contract.Entry) (externs : Source.Model.Externs)
    (program : CheckedProgram) :
    RouteRuntime program (headerRouteBaseAt asked externs program) externs asked where
  layers ghost :=
    { data := (externBase_of_lift
        (holds := fun _ runtime =>
          DataRuntimeIncludes runtime program Program.GeneratedMainInlineHeader.identifiers.projection)
        (fun added includes => includes.lift added) (fun _ => DataRuntimeIncludes.dataRuntime _ _ _) ghost).lift _
      closures := (externBase_of_lift (holds := fun _ => ClosureRuntimeLayer.Includes)
        (fun added includes => includes.lift added)
        (fun _ => ClosureRuntimeLayer.includes_generatedRuntime Runtime.Interface.empty program
          Program.GeneratedMainInlineHeader.identifiers.projection) ghost).lift _
      unboxes := fun on => (externBase_unboxes on _ ghost).lift _ }
  tables on ghost := by
    cases externs with
    | none => exact absurd on Bool.false_ne_true
    | tables gives => exact (externBase_contracts gives _ ghost).lift _
  arrays on ghost := by
    cases externs with
    | none => exact absurd on Bool.false_ne_true
    | tables _ =>
      exact (ContractLayer.includesOf_union _ _ ghost).mono fun _ => List.mem_append_left _
  contracts ghost := by
    cases externs with
    | none => exact ContractLayer.includesOf_union _ _ ghost
    | tables _ => exact (ContractLayer.includesOf_union _ _ ghost).mono fun _ => List.mem_append_right _
  silent := externBase_silent (fun _ _ => rfl)

/-- **One interface at one table suffices.** Complete the family away from the given
table using the least model. The supplied interface itself only has to meet the
contracts at the ghost of this table. Every world whose digits are those of this
table selects exactly that interface, including the next world of a built call. -/
theorem RouteRuntime.single (digits : DigitTable) (runtime : Runtime.Interface)
    (layers : RouteLayers program runtime digits.ghost externs.on)
    (tables : externs.on = true →
      ContractLayer.IncludesOf (routeTableEntries externs.gives) runtime digits.ghost)
    (arrays : externs.on = true → ContractLayer.IncludesOf tableRunEntries runtime digits.ghost)
    (contracts : ContractLayer.IncludesOf asked runtime digits.ghost)
    (silent : ∀ trace : runtime.Trace, trace = runtime.emptyTrace) :
    ∃ family : MpzGhost → Runtime.Interface, RouteRuntime program family externs asked ∧
      family digits.ghost = runtime ∧
      ∀ (world : BlockAllocation) (heap : CertiLean.Runtime.Heap), world.digits = digits →
        family (MpzGhost.withMalloc world heap).headed = runtime := by
  classical
  let other := headerRouteBaseAt asked externs program
  have least : RouteRuntime program other externs asked := .least _ _ _
  let family := fun g : MpzGhost => if g = digits.ghost then runtime else other g
  have selected : family digits.ghost = runtime := ite_eq_left rfl
  have atEach (law : MpzGhost → Runtime.Interface → Prop)
      (here : law digits.ghost runtime) (there : ∀ g, law g (other g)) :
      ∀ g, law g (family g) := by
    intro g
    by_cases h : g = digits.ghost
    · subst g
      rw [selected]
      exact here
    · rw [show family g = other g from ite_eq_right h]
      exact there g
  refine ⟨family, ?_, selected, ?_⟩
  · exact {
      layers := atEach (fun g r => RouteLayers program r g externs.on) layers least.layers
      tables := fun on => atEach
        (fun g r => ContractLayer.IncludesOf (routeTableEntries externs.gives) r g)
        (tables on) (least.tables on)
      arrays := fun on => atEach (fun g r => ContractLayer.IncludesOf tableRunEntries r g)
        (arrays on) (least.arrays on)
      contracts := atEach (fun g r => ContractLayer.IncludesOf asked r g) contracts least.contracts
      silent := atEach (fun _ r => ∀ trace : r.Trace, trace = r.emptyTrace) silent least.silent }
  · intro world heap same
    change family world.digits.ghost = runtime
    rw [same, selected]

end RouteRuntime

/-- `RouteModuleCallRefinesOver` at every base runtime with the contracts `asked` (`RouteRuntime`) and at the
generated-main projection identifiers: the claim at the inline-closure header. At `externs = .tables gives` the
premise on the runtime also has the contracts of the tables of standard externs. -/
def HeaderRouteModuleCallRefines (need : RouteConfig) (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs : Source.Model.Externs := .none) (smallTags : Bool := false)
    (asked : List Contract.Entry := []) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    RouteModuleCallRefinesOver need base program
      Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code externs
      smallTags

/-- `RouteTablesModuleCallRefinesOver` at every base runtime with the contracts `asked` (`RouteRuntime`) and at
the generated-main projection identifiers: the claim with closed terms at the inline-closure header. At
`externs = .tables gives` the premise on the runtime also has the contracts of the tables of standard externs. -/
def HeaderRouteTablesModuleCallRefines (need : RouteConfig) (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs : Source.Model.Externs := .none) (smallTags : Bool := false)
    (asked : List Contract.Entry := []) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    RouteTablesModuleCallRefinesOver need base program
      Program.GeneratedMainInlineHeader.identifiers.projection members pointers cells value P function
      declaration code externs smallTags

mutual

/-- Whether a body declares a join point. -/
def declaresJoin : Code .impure → Bool
  | .jp _ _ => true
  | .let _ next | .inc _ _ _ _ next | .dec _ _ _ _ _ next | .oset _ _ _ next
  | .uset _ _ _ next | .sset _ _ _ _ _ next | .setTag _ _ next | .del _ next => declaresJoin next
  | .cases (.mk _ _ _ ⟨alternatives⟩) => declaresJoinList alternatives
  | _ => false

/-- Whether an arm of a list declares a join point. -/
def declaresJoinList : List (Alt .impure) → Bool
  | [] => false
  | alternative :: alternatives => declaresJoinAlt alternative || declaresJoinList alternatives

/-- Whether an arm declares a join point. -/
def declaresJoinAlt : Alt .impure → Bool
  | .alt _ _ code _ | .ctorAlt _ code _ | .default code => declaresJoin code

end

/-- Whether the body of a declaration declares a join point. -/
def joinsOf (declaration : Decl .impure) : Bool :=
  match declaration.value with
  | .code code => declaresJoin code
  | .extern _ => false

/-- A direct entry takes individual arguments, regardless of arity. A boxed
entry does so only up to the fixed arity limit. -/
def directEntry (limit : Nat) (d : Decl .impure) : Bool :=
  decide (d.params.size ≤ limit) || !Resolve.endsInBoxed d.name

/-- Any accepted entry exceeding the limit has an ordinary function name. -/
theorem directEntry_wide {limit : Nat} {d : Decl .impure}
    (ok : directEntry limit d = true) (wide : limit < d.params.size) :
    Resolve.endsInBoxed d.name = false := by
  simpa [directEntry, Nat.not_le.mpr wide] using ok

/-- Declarations with join points must take individual arguments. -/
def joinEntries (maxArgs : Nat) (P : List (Decl .impure)) : Bool :=
  P.all fun declaration => !joinsOf declaration || directEntry maxArgs declaration

/-- Every module accepted by the arity-only check still passes. -/
theorem joinEntries_of_small {limit : Nat} {P : List (Decl .impure)}
    (small : ∀ d ∈ P, joinsOf d = true → d.params.size ≤ limit) :
    joinEntries limit P = true := by
  refine List.all_eq_true.mpr fun d mem => ?_
  by_cases has : joinsOf d = true
  · simp [directEntry, small d mem has]
  · simp [Bool.eq_false_iff.mpr has]

/-- Extract the two facts the module rule needs about any body with a
join point. Its declaration occurs in the recording and the C entry
passes arguments individually. -/
theorem joinEntries.ready {members : List Closing.Input} {limit : Nat}
    {decls : List (Decl .impure)}
    (entries : joinEntries limit (members.map Closing.Input.declaration) = true)
    (recorded : ∀ member ∈ members, member.declaration ∈ decls) :
    ∀ d ∈ members.map Closing.Input.declaration, joinsOf d = true →
      d ∈ decls ∧ directEntry limit d = true := by
  intro d found on
  obtain ⟨other, memberFound, rfl⟩ := List.mem_map.mp found
  have passed := List.all_eq_true.mp entries _ found
  rw [on, Bool.not_true, Bool.false_or] at passed
  exact ⟨recorded other memberFound, passed⟩

/-- The profile of the members of a module on the counted route at a runtime that includes the data
layers at the generated-main projection identifiers (`data`): `BodyProfile.headerDropsOver`, with
the exclusiveness chain of the inline-closure header (`ExclusiveChain.of_inlineBuild`) and its
declaration of `lean_ctor_set_tag`, so that its bodies may test, reuse and retag an object. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.headerRouteAt
    (input : Closing.Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    {runtime : Runtime.Interface}
    (data :
      DataRuntimeIncludes runtime input.program
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      input.header (Source.Model.prims.withPartialApply globals) :=
  have chain : ExclusiveChain input.program
      Program.GeneratedMainInlineHeader.identifiers.projection input.header :=
    ExclusiveChain.of_inlineBuild (input.inlineHeader_build_eq inline)
      (by rw [input.program_eq_headerProgram inline]; rfl) definitionNamesNodup
  { BodyProfile.headerDropsOver input inline globals data with
    exclusive := some ⟨Classical.choose chain, ⟨Classical.choose_spec chain⟩⟩
    setTagHeader :=
      some ⟨GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
        (SetTagHeaderClight.spec _)
        (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index) (by decide))
        (input.inlineHeader_build_eq inline)⟩ }

/-- The profile of the check of the counted route at a runtime that includes the data layers at the
generated-main projection identifiers (`data`): `BodyProfile.headerRouteAt` with the object-tag
layer of the program, the declaration of `lean_del_object` of the inline-closure header and its
scalar getters, so that its bodies may also take a `cases` on objects, delete the block of an object
and read a scalar field. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.headerAt
    (input : Closing.Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    {runtime : Runtime.Interface}
    (data :
      DataRuntimeIncludes runtime input.program
        Program.GeneratedMainInlineHeader.identifiers.projection)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup) :
    RouteProfile input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
      input.header (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.headerRouteAt input inline globals data definitionNamesNodup with
    objectTags := some (input.objectTagLayer inline data.isScalar)
    deleteHeader :=
      some ⟨GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
        (DeleteHeaderClight.spec _)
        (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index) (by decide))
        (input.inlineHeader_build_eq inline)⟩
    getters :=
      some ⟨input.program_eq_headerProgram inline ▸
        GetterMembers.ofProgram input.programCertificate [] (input.inlineHeader_build_eq inline)⟩ }

/-- The four heap unboxes survive the removal of internal helpers from the inline header. -/
theorem Closing.Input.unboxMembers (input : Closing.Input) (inline : input.inlineClosure = true) :
    UnboxMembers input.program := by
  apply UnboxMembers.ofHeaderBoundary input.programCertificate
    (by rw [input.program_eq_headerProgram inline]; rfl)
  intro type object
  apply GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _ _
    _ (input.inlineHeader_build_eq inline)
  cases type <;> first | contradiction | exact
    GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index) (by decide)

/-- Enable heap reads only when the runtime provides the external tables. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.withUnboxes
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives} {ghost : MpzGhost}
    (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (members : UnboxMembers program) (externs : Bool)
    (contracts : externs = true →
      ContractLayer.IncludesOf Contract.objectUnboxEntries runtime ghost) :
    RouteProfile program runtime projectionIds runtimeHeader primitives :=
  if on : externs then { profile with objectUnboxes := some ⟨members, ghost, contracts on⟩ }
  else profile

/-- The definitions of the C file of an input as a listing of its program: the validator looks up the
C names of the tables of standard externs in the file, also when the program is a larger one. -/
noncomputable def Closing.Input.listing (input : Closing.Input) : Listing input.program :=
  ⟨input.file.definitions, fun _ listed _ member => input.contains.mem member (.table listed rfl),
    input.contains.nodup⟩

/-- The profile with the calls of the tables of standard externs when `externs = true`: those of the
`Array` table, of the exported `Nat` functions, of the exact quotients and of every runtime table,
their C names looked up in `listing`. The refinement of these calls asks more of the program
(`TablesDefined`), which the profile does not check; in particular the C file declares no operation
without a refinement. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.withExterns
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives}
    (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (externs : Bool) (listing : Listing program) :
    RouteProfile program runtime projectionIds runtimeHeader primitives :=
  match externs with
  | true =>
    { profile with
      arrayCallees := some (.ofListing listing)
      natCalls := some listing
      exactCalls := some listing
      tableCalls := some (Source.Model.CallFamily.kinds, listing) }
  | false => profile

/-- The profile over the source primitives with the bound on the tags of a `cases` at `small = true`
(`RouteProfile.withSmallTags`), and the profile itself at `small = false`. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.atSmallTags
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {globals : GlobalInfo}
    (profile :
      RouteProfile program runtime projectionIds runtimeHeader
        (Source.Model.prims.withPartialApply globals)) :
    (small : Bool) →
      RouteProfile program runtime projectionIds runtimeHeader
        ((Source.Model.primsAt small).withPartialApply globals)
  | true => profile.withSmallTags true
  | false => profile

/-- The profile with the calls of `getObjTagNat`, the extern of `T.ctorIdx` for a type `T` with more
than one constructor, when it has the object-tag layer: in the program of an input whose lowered
unit defines the wrapper `lean_obj_tag_nat` (`wrapper`), whose program facts are
`objectTagDropsSlice`. The check takes such a call only in a body with releases
(`RouteNeeds.drops`). -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.withObjectTag
    (input : Closing.Input) (inline : input.inlineClosure = true)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (wrapper :
      input.evaluation.lowered.definitions.lookup
          (LP64ClightContext.sourceIdentifier "lean_obj_tag_nat") =
        some (.function (.internal
          (ObjectTagNatClight.objectTagNatFunction LP64ClightContext.sourceIdentifier))))
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {runtimeHeader : Program.HeaderBoundary} {globals : GlobalInfo} {smallTags : Bool}
    (profile :
      RouteProfile input.program runtime projectionIds runtimeHeader
        ((Source.Model.primsAt smallTags).withPartialApply globals)) :
    RouteProfile input.program runtime projectionIds runtimeHeader
      ((Source.Model.primsAt smallTags).withPartialApply globals) :=
  { profile with
    presentedPrimitive := profile.objectTags.map fun layer =>
      Contract.ObjectTagNat.target
        (objectTagDropsSlice input inline definitionNamesNodup wrapper) layer.includes
        LP64ClightContext.sourceIdentifier_injective rfl rfl rfl rfl definitionNamesNodup
        projectionIds ((Source.Model.primsAt smallTags).withPartialApply globals)
        (fun _ _ _ _ step => step) }

/-- The profile with the natural literals `n`, `2 ^ 32 ≤ n < 2 ^ 63`, in the program of an input
that has the function `lean_uint64_to_nat` of `lean.h`, which they call. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.withWords
    {input : Closing.Input} (words : input.DefinesWords) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives}
    (profile : RouteProfile input.program runtime projectionIds runtimeHeader primitives) :
    RouteProfile input.program runtime projectionIds runtimeHeader primitives :=
  { profile with words := some words.boundary }

/-- The profile of the check of the counted route at the members of `HeaderRouteModuleCallRefines`, in every
runtime with its layers (`RouteLayers`): `RouteProfile.headerAt` with the calls of the tables of standard externs
when `externs = true` and with the bound on the tags of a `cases` when `smallTags = true`. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.header
    (input : Closing.Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    {runtime : Runtime.Interface} {ghost : MpzGhost} {externs : Bool}
    (layers : RouteLayers input.program runtime ghost externs)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (smallTags : Bool := false) :
    RouteProfile input.program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      ((Source.Model.primsAt smallTags).withPartialApply globals) :=
  (((RouteProfile.headerAt input inline globals layers.data definitionNamesNodup).withExterns externs
      input.listing).withUnboxes (input.unboxMembers inline) externs layers.unboxes).atSmallTags smallTags

namespace Closing.Input

variable {fieldReads : CertiLean.Runtime.DeleteReads} {input : Input}

/-- A member of a module among the inputs `members` whose body is `RouteBodyReady` at the table of
statics `pointers` and the table of once cells `cells` gives the premise `callees` of
`routeTablesModuleCallRefinesOver` at its declaration: its callee
(`RouteCalleeReady.callee`), whose direct context is that of an input of `members` and calls no name
of the tables as a standard extern (`Closing.Input.staticTableCheck`,
`Closing.Input.onceCellsCheck`). -/
theorem RouteCalleeReady.tablesCallee (ready : input.RouteCalleeReady) {members : List Input}
    (mem : input ∈ members) {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    [SameInput program input.program] {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails joins drops tags scalars closures : Bool}
    {excluded : List Name} {checked : List (Decl .impure)}
    (lookup : functions input.declaration.name = some input.function)
    (staticChecked : input.staticTableCheck pointers = true)
    (cellsChecked : input.onceCellsCheck cells = true)
    (bodyReady :
      RouteBodyReady input.programCertificate program runtime projectionIds P primitives functions
        (ready.callee program runtime) pointers cells tails joins drops tags scalars closures
        excluded checked JoinEnv.empty (ready.callee program runtime).code) :
    ∃ callee : JoinedCallee program runtime, callee.declaration = input.declaration ∧
      callee.baseContext = input.resolved.context input.runtime ∧
      functions input.declaration.name = some callee.lowered.function ∧
      (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
      (∀ pointer ∈ pointers, ∀ info cName,
        Direct.requireFunction callee.directContext pointer.1 = .ok info →
          info.callMode ≠ .standardExtern cName) ∧
      (∀ cellEntry ∈ cells, ∀ info cName,
        Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
          info.callMode ≠ .standardExtern cName) ∧
      RouteBodyReady input.programCertificate program runtime projectionIds P primitives functions
        callee pointers cells tails joins drops tags scalars closures excluded checked JoinEnv.empty
        callee.code :=
  ⟨ready.callee program runtime, rfl, rfl, lookup, ⟨input, mem, rfl⟩,
    (of_staticTableCheck staticChecked).2, (of_onceCellsCheck cellsChecked).2, bodyReady⟩

/-- To use a different primitive relation, check the same domain separation as
the portable route and give the simulation of every mapped call. No change
to the body, closure or cell rules follows from changing that relation. -/
structure PrimitiveCalls (p : CertiLean.Runtime.Primitives) (valid : type_of% RouteFunctions) :
    Prop where
  named : ∀ ⦃f xs s t v⦄, p.call f xs s t v → f ∈ Source.primNames
  outside : ∀ {need externs program base ids P functions},
    valid need externs program base ids P functions →
      externs = true → ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, functions name = none
  runs : ∀ {need externs program base ids P functions},
    valid need externs program base ids P functions →
    (∀ d ∈ P, d.name ∉ Source.primNames) →
    ∀ (codes : Name → Value) (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
      CallsRefineAt (WithCounts 0 (RouteTie need codes (RouteStrings program)
        (MpzGhost.withMalloc entry heap).headed entry)) program
        (base (MpzGhost.withMalloc entry heap).headed) ids P functions p.call

/-- The usual map already certifies every ordinary primitive at each entry. -/
theorem PrimitiveCalls.portable : PrimitiveCalls Source.Model.prims RouteFunctions where
  named _ _ _ _ _ h := Source.Model.Prim.mem_primNames h
  outside m := m.outside
  runs m _ := m.refines

/--
**The members of a module on the counted route refine from warm callers, at one code map.** For
every code map `codes` of the closures, every base runtime `base` with the adapted `lean_is_scalar`
(`isScalar`), every module `members` of distinct names (`nodups`) that is recorded (`recorded`),
declares no modeled extern (`notExtern`), passes the checks of the setters and of the deletions
(`inPlace`) and whose members with join points take individual arguments (`joinEntries`), every
function map `functions` over which the calls of the modeled externs refine (`map`; the maps with
the arithmetic of `lean.h` and with `lean_nat_abs` are such maps, `CalleeEntryReady.routeFunctions`
and `CalleeEntryReady.routeFunctions_natAbs`), and every table of statics `pointers` and of once
cells `cells` whose names have their values `value` as stored values (`storedStatic`, `storedCell`),
are mapped to no function (`unmapped`) and are names of no member (`undeclared`): if the premise
`warm` passes to later worlds and to more reserved blocks (`transport`, `mono`) and gives the
statics and the cells their values (`callees`, `cellsWarm`, `valueTyped`), and at the headed ghost
of every entry world and entry heap every declaration of the module has a callee whose body is
`RouteBodyReady` over `functions` at the switches `drops`, `tags` and `scalars` of `need`
(`callees`), then the function of every declaration refines its body over the stored values and the
applications `applyClosure` of closures, which keep the facts of the setters (`keepsInPlace`), and
at the arities `globals` of the partial applications. With bodies that build or apply closures
(`closures = true`), the applications and the code pointers have to be those of the runtime in every
root frame of `warm` (`closureNodes`). It is `RouteBodyReady.moduleCallRunOn` with the calls of the
modeled externs of `map`. It holds for every program.
-/
theorem routeWarmModuleCallRefinesAtFromStores (stores : Bool)
    (p : CertiLean.Runtime.Primitives) (valid : type_of% RouteFunctions)
    (primary : PrimitiveCalls p valid) {codes : Name → Value} {globals : GlobalInfo}
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {externs : Source.Model.Externs} {smallTags : Bool}
    {excluded : List Name}
    (tables : externs.on = true → StoreTables stores externs.gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlaceWith fieldReads (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (map :
      valid need externs.on input.program base projectionIds (members.map Input.declaration)
        functions)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} (value : Name → SourceValue)
    {stored : Name → Option SourceValue}
    (storedStatic : ∀ entry ∈ pointers, stored entry.1 = some (value entry.1))
    (storedCell : ∀ entry ∈ cells, stored entry.1 = some (value entry.1))
    (unmapped : ∀ name, (stored name).isSome = true → functions name = none)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (transport : WarmTransport warm)
    (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
          input.program.input reserved allocation memory)
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (keepsInPlace :
      ((((p.withSmallTags smallTags).withTablesIf externs).withWarmCells stored).withApplyClosure
        applyClosure).KeepsInPlace)
    {closures : Bool} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
              (StaticValues.mk pointers value).PlacedAt callee.directContext input.program.input
                reserved allocation memory) ∧
            RouteBodyReady input.programCertificate input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              ((((p.withSmallTags smallTags).withWarmCells stored).withApplyClosure
                applyClosure).withPartialApply globals)
              functions callee pointers cells true (joinsOf d) need.drops need.tags
              need.scalars closures excluded checked JoinEnv.empty callee.code)
    (closureNodes :
      closures = true → ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ callee : JoinedCallee input.program
            (base (MpzGhost.withMalloc entry entryHeap).headed),
          callee.declaration ∈ members.map Input.declaration →
          callee.baseContext = input.resolved.context input.runtime →
          ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
            (targetLocals :
              ClightSemantics.LocalEnvironment
                (clightModel input.program
                  (base (MpzGhost.withMalloc entry entryHeap).headed)))
            (rootAllocation : BlockAllocation),
            ClosureNodes input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds callee.directContext codes applyClosure 0
              (RouteTie need codes (RouteStrings input.program)
                (MpzGhost.withMalloc entry entryHeap).headed entry)
              (RootFrame.WarmWithin warm reserved rootMemory callee.declaration.type targetLocals
                rootAllocation))
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteWarmModuleCallRefinesAt codes globals need base
      ((((p.withSmallTags smallTags).withTablesIf externs).withWarmCells stored).withApplyClosure
        applyClosure) warm input.program projectionIds (members.map Input.declaration) function
      declaration code := by
  intro entry entryHeap arguments state entryState result bodyState typed bound execution
  have framed := MpzGhost.withMalloc_framed entry entryHeap
  have declarationsNotExtern :
      ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := fun _ found => by
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp found
    exact notExtern other otherMem
  have names : ((members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact nodups
  -- A call of a name with a function is a call of the source primitives.
  have other : ∀ {name : Name} {function : Clight.Function}, functions name = some function →
      stored name = none := fun {name _} found => by
    cases read : stored name with
    | none => rfl
    | some _ => exact absurd (found.symm.trans (unmapped name (by rw [read]; rfl))) nofun
  have prims : ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
      functions name = some function →
        (((p.withSmallTags smallTags).withTablesIf externs).withWarmCells stored).call name arguments state
            finalState result →
          p.call name arguments state finalState result := by
    intro name arguments state finalState result function found call
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (other found)] at call
    cases externs with
    | none => exact call
    | tables =>
      exact CertiLean.Runtime.Primitives.call_of_notMem_tableNames
        (fun listed => nomatch found.symm.trans (primary.outside map rfl _ listed)) call
  refine RouteBodyReady.moduleCallRunFrom p.call primary.named (fun n d => directEntry n d = true)
    (@directEntry_wide) (gives := externs.gives)
    (certified := input.programCertificate)
    (RouteTie.step (projectionIds := projectionIds) framed.headed)
    (fun on _ _ _ held => held.releasedTie on) (fun _ _ _ _ held => held.mpzHeaders)
    (fun on _ _ _ held => held.others on) (fun on _ _ _ held => held.scalarHeap on) rfl
    (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
    (primitives :=
      ((p.withSmallTags smallTags).withWarmCells stored).withApplyClosure applyClosure)
    value transport mono valueTyped cellsWarm (joins := joinsOf) (callees entry entryHeap)
    (fun on => closureNodes on entry entryHeap)
    (joinEntries.ready entries recorded)
    inPlace declarationsNotExtern undeclared
    (calls := (((p.withSmallTags smallTags).withTablesIf externs).withWarmCells stored).call)
    (fun _ _ _ _ _ call => withTables_of_withWarmCells call)
    (keepsInPlace.withPartialApply _) prims
    (fun name _ _ _ _ _ found call =>
      (CertiLean.Runtime.Primitives.withWarmCells_call_other
        (primitives := p.withSmallTags smallTags) (other found)).symm ▸ prims found call)
    (primary.runs map declarationsNotExtern codes entry entryHeap)
    (fun R closedR directContext caller sameTable => by
      cases externs with
      | none => exact TablesRefineAt.of_closedCall (fun _ _ _ _ _ call => call) closedR
      | tables gives =>
        cases stores with
        | false =>
          have unit : ExternsUnit gives need base input members excluded := tables rfl
          exact RouteTie.tablesRefineAt framed (sameTable ▸ unit.defined) (isScalar _)
            ((unit.arrays _).mono fun _ found => List.mem_append_left _ found)
            ((unit.arrays _).mono fun _ found => List.mem_append_right _ found)
            (unit.contracts _)
            (fun _ _ _ _ _ call => withTables_of_withWarmCells
              (externs := .tables gives) (primitives := p.withSmallTags smallTags) (stored := stored) call) closedR
        | true =>
          obtain ⟨unit, enabled, extra⟩ := tables rfl
          refine ownedTables framed enabled (sameTable ▸ unit.defined) (isScalar _)
            (unit.arrays _) (unit.contracts _) (extra _) ?_
          intro name args state finalState result step relation primitive body
          exact closedR name args state finalState result step relation
            (fun _ _ _ _ _ call => primitive _ _ _ _ _ (withTables_of_withWarmCells
              (externs := .tables gives) (primitives := p.withSmallTags smallTags) (stored := stored) call)) body)
    (fun entry found _ _ _ _ call =>
      CertiLean.Runtime.Primitives.withWarmCells_call_eq (storedStatic entry found) call)
    (fun entry found _ _ _ _ call =>
      CertiLean.Runtime.Primitives.withWarmCells_call_eq (storedCell entry found) call)
    member isCode mapped arguments state entryState result bodyState typed bound execution

@[inherit_doc routeWarmModuleCallRefinesAtFromStores]
theorem routeWarmModuleCallRefinesAtFrom :
    type_of% (@routeWarmModuleCallRefinesAtFromStores fieldReads input false) :=
  @routeWarmModuleCallRefinesAtFromStores fieldReads input false

/-- Share the two parameterized proofs, keeping the public names for
the ordinary primitive families in their specializations. The kernel
checks that the folded type accepts the unchanged proof. -/
local elab "portable_type% " t:term : term => do
  let ty ← Lean.Elab.Term.elabType t
  return ty.replace fun e =>
    match e with
    | .app (.app (.const ``CertiLean.Runtime.Primitives.withTablesIf _) externs)
        (.app (.app (.const ``CertiLean.Runtime.Primitives.withSmallTags _)
          (.const ``Source.Model.prims _)) small) =>
        some (mkApp2 (mkConst ``Source.Model.routePrims) externs small)
    | .app (.app (.const ``CertiLean.Runtime.Primitives.withSmallTags _)
        (.const ``Source.Model.prims _)) small =>
        some (mkApp (mkConst ``Source.Model.primsAt) small)
    | _ => none

/-- The warm caller theorem with the standard Lean primitives. -/
theorem routeWarmModuleCallRefinesAtWith :
    portable_type% type_of% (@routeWarmModuleCallRefinesAtFrom fieldReads input Source.Model.prims RouteFunctions PrimitiveCalls.portable) :=
  @routeWarmModuleCallRefinesAtFrom fieldReads input Source.Model.prims RouteFunctions PrimitiveCalls.portable

/--
**The members of a module on the counted route refine from warm callers.** It is
`routeWarmModuleCallRefinesAt` at every code map, for bodies that neither
build nor apply closures: the premises are the same, without those on the applications.
-/
theorem routeWarmModuleCallRefinesOverWith
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {externs : Source.Model.Externs} {smallTags : Bool}
    {excluded : List Name}
    (tables : externs.on = true → ExternsUnit externs.gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlaceWith fieldReads (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (map :
      RouteFunctions need externs.on input.program base projectionIds (members.map Input.declaration)
        functions)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} (value : Name → SourceValue)
    {stored : Name → Option SourceValue}
    (storedStatic : ∀ entry ∈ pointers, stored entry.1 = some (value entry.1))
    (storedCell : ∀ entry ∈ cells, stored entry.1 = some (value entry.1))
    (unmapped : ∀ name, (stored name).isSome = true → functions name = none)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (transport : WarmTransport warm)
    (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
          input.program.input reserved allocation memory)
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
              (StaticValues.mk pointers value).PlacedAt callee.directContext input.program.input
                reserved allocation memory) ∧
            RouteBodyReady input.programCertificate input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              (((Source.Model.primsAt smallTags).withWarmCells stored).withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              functions callee pointers cells true (joinsOf d) need.drops need.tags
              need.scalars false excluded checked JoinEnv.empty callee.code)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteWarmModuleCallRefinesOver need base
      ((Source.Model.routePrims externs smallTags).withWarmCells stored) warm input.program
      projectionIds (members.map Input.declaration) function declaration code :=
  fun _ =>
    routeWarmModuleCallRefinesAtWith (smallTags := smallTags) isScalar tables notExtern
      nodups recorded entries inPlace map value
      storedStatic storedCell unmapped transport mono valueTyped cellsWarm undeclared
      (applyClosure := ((Source.Model.primsAt smallTags).withWarmCells stored).applyClosure)
      ((Source.Model.routePrims_keepsInPlace externs smallTags).withWarmCells stored) callees
      (fun on => absurd on Bool.false_ne_true) member isCode mapped

/--
**The members of a module on the counted route refine.** The premises are those of
`routeWarmModuleCallRefinesOverWith` without closed terms: every declaration of the module has a
callee whose body is `RouteBodyReady` over the function map (`callees`). Then the function that the
map gives the name of a declaration refines its body (`RouteModuleCallRefinesOver need`). It holds
for every program.
-/
theorem routeModuleCallRefinesOverWith
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {externs : Source.Model.Externs} {smallTags : Bool}
    {excluded : List Name}
    (tables : externs.on = true → ExternsUnit externs.gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlaceWith fieldReads (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (map :
      RouteFunctions need externs.on input.program base projectionIds (members.map Input.declaration)
        functions)
    {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            RouteBodyReady input.programCertificate input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              ((Source.Model.primsAt smallTags).withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              functions callee [] [] true (joinsOf d) need.drops need.tags need.scalars false
              excluded checked JoinEnv.empty callee.code)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteModuleCallRefinesOver need base input.program projectionIds
      (members.map Input.declaration) function declaration code externs smallTags := by
  intro codes entry entryHeap arguments state entryState result bodyState typed bound execution
    reserved allocation memory argumentValues caller callerLocals callerTemps continuation temporary
    relation holds reservedValid related casted
  exact routeWarmModuleCallRefinesOverWith (smallTags := smallTags) isScalar tables notExtern
    nodups recorded entries inPlace map
    (pointers := []) (cells := [])
    (fun _ => .tagged 0) (stored := fun _ => none) nofun nofun nofun
    (warm := fun _ _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) nofun
    (fun _ _ _ _ => nofun) (fun _ _ => ⟨nofun, nofun⟩)
    (fun entry entryHeap d found =>
      have ⟨callee, same, baseContext_eq, lookup, bodyReady⟩ := callees entry entryHeap d found
      ⟨callee, same, baseContext_eq, lookup, fun _ _ _ _ => nofun, bodyReady⟩)
    member value mapped codes entry entryHeap arguments state entryState result bodyState typed bound
    execution reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid trivial related casted

/--
**The members of a module on the counted route refine over their closed terms, at one code map.**
The premises are those of `routeWarmModuleCallRefinesAt` at a table of statics `pointers` and a
table of once cells `cells`, over a function map that maps none of their names (`unmapped`): every
declaration has a callee whose direct context is that of an input of `members` and calls no name of
the tables as a standard extern, with a body that is `RouteBodyReady` over that map (`callees`,
which `RouteCalleeReady.tablesCallee` gives). Then for every value `value` of the generated type of
each cell the function of every declaration refines its body from the callers with the statics
placed and the cells filled, over the applications `applyClosure` of closures and at the arities
`globals` of the partial applications. It holds for every program.
-/
theorem routeTablesModuleCallRefinesAtFromStores (stores : Bool)
    (p : CertiLean.Runtime.Primitives) (valid : type_of% RouteFunctions)
    (primary : PrimitiveCalls p valid) {codes : Name → Value} {globals : GlobalInfo}
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {externs : Source.Model.Externs} {smallTags : Bool}
    {excluded : List Name}
    (tables : externs.on = true → StoreTables stores externs.gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlaceWith fieldReads (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (map :
      valid need externs.on input.program base projectionIds (members.map Input.declaration)
        functions)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (unmapped : tablesUnmapped functions pointers cells = true)
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (keepsInPlace :
      ((((p.withSmallTags smallTags).withTablesIf externs).withWarmCells
        (tablesStored pointers cells value)).withApplyClosure applyClosure).KeepsInPlace)
    {closures : Bool} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
            (∀ pointer ∈ pointers, ∀ info cName,
              Direct.requireFunction callee.directContext pointer.1 = .ok info →
                info.callMode ≠ .standardExtern cName) ∧
            (∀ cellEntry ∈ cells, ∀ info cName,
              Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                info.callMode ≠ .standardExtern cName) ∧
            RouteBodyReady input.programCertificate input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              ((p.withSmallTags smallTags).withPartialApply globals)
              functions callee pointers cells true (joinsOf d) need.drops need.tags need.scalars
              closures excluded checked JoinEnv.empty callee.code)
    (closureNodes :
      closures = true → ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ callee : JoinedCallee input.program
            (base (MpzGhost.withMalloc entry entryHeap).headed),
          callee.declaration ∈ members.map Input.declaration →
          callee.baseContext = input.resolved.context input.runtime →
          ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
            (targetLocals :
              ClightSemantics.LocalEnvironment
                (clightModel input.program
                  (base (MpzGhost.withMalloc entry entryHeap).headed)))
            (rootAllocation : BlockAllocation),
            ClosureNodes input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds callee.directContext codes applyClosure 0
              (RouteTie need codes (RouteStrings input.program)
                (MpzGhost.withMalloc entry entryHeap).headed entry)
              (RootFrame.WarmWithin (TablesWarm members input.program.input pointers cells value)
                reserved rootMemory callee.declaration.type targetLocals rootAllocation))
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteWarmModuleCallRefinesAt codes globals need base
      ((((p.withSmallTags smallTags).withTablesIf externs).withWarmCells
        (tablesStored pointers cells value)).withApplyClosure applyClosure)
      (TablesWarm members input.program.input pointers cells value) input.program projectionIds
      (members.map Input.declaration) function declaration code := by
  have unmapped :
      ∀ name, (tablesStored pointers cells value name).isSome = true → functions name = none :=
    fun _ found => have ⟨_, stored⟩ := Option.isSome_iff_exists.mp found
      of_tablesUnmapped unmapped stored
  exact routeWarmModuleCallRefinesAtFromStores stores p valid primary isScalar tables notExtern
    nodups recorded entries inPlace map
    value (fun _ found => tablesStored_of_static found) (fun _ found => tablesStored_of_cell found)
    unmapped (tablesWarm_transport members _ pointers cells value)
    (tablesWarm_mono members _ pointers cells value) valueTyped (fun _ _ _ holds => holds.2)
    undeclared keepsInPlace
    (fun entry entryHeap d found => by
      obtain ⟨callee, same, baseContext_eq, lookup, ⟨holder, holderMember, context_eq⟩,
        staticExterns, cellExterns, bodyReady⟩ := callees entry entryHeap d found
      refine ⟨callee, same, baseContext_eq, lookup, fun _ _ _ holds => ?_,
        bodyReady.map
          (fun _ node => (CalleeBodyReadyWith.withWarmCells
            (stored := tablesStored pointers cells value) (fun name info cName isStored required => ?_)
            unmapped node).withApplyClosure applyClosure)
          rfl⟩
      · rw [context_eq]
        exact holds.1 holder holderMember
      · rcases exists_mem_of_tablesStored isStored with
          ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
        · exact staticExterns pointer pointerMember info cName required
        · exact cellExterns cellEntry cellMember info cName required)
    closureNodes member isCode mapped

@[inherit_doc routeTablesModuleCallRefinesAtFromStores]
theorem routeTablesModuleCallRefinesAtFrom :
    type_of% (@routeTablesModuleCallRefinesAtFromStores fieldReads input false) :=
  @routeTablesModuleCallRefinesAtFromStores fieldReads input false

/-- The initialized tables theorem with the standard Lean primitives. -/
theorem routeTablesModuleCallRefinesAtWith :
    portable_type% type_of% (@routeTablesModuleCallRefinesAtFrom fieldReads input Source.Model.prims RouteFunctions PrimitiveCalls.portable) :=
  @routeTablesModuleCallRefinesAtFrom fieldReads input Source.Model.prims RouteFunctions PrimitiveCalls.portable

/--
**The members of a module on the counted route refine over their closed terms.** It is
`routeTablesModuleCallRefinesAt` at every code map, for bodies that neither
build nor apply closures (`RouteTablesModuleCallRefinesOver need`): the premises are the same,
without those on the applications.
-/
theorem routeTablesModuleCallRefinesOverWithStores (stores : Bool)
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {externs : Source.Model.Externs} {smallTags : Bool}
    {excluded : List Name}
    (tables : externs.on = true → StoreTables stores externs.gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlaceWith fieldReads (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (map :
      RouteFunctions need externs.on input.program base projectionIds (members.map Input.declaration)
        functions)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (unmapped : tablesUnmapped functions pointers cells = true)
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
            (∀ pointer ∈ pointers, ∀ info cName,
              Direct.requireFunction callee.directContext pointer.1 = .ok info →
                info.callMode ≠ .standardExtern cName) ∧
            (∀ cellEntry ∈ cells, ∀ info cName,
              Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                info.callMode ≠ .standardExtern cName) ∧
            RouteBodyReady input.programCertificate input.program
              (base (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              ((Source.Model.primsAt smallTags).withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              functions callee pointers cells true (joinsOf d) need.drops need.tags need.scalars
              false excluded checked JoinEnv.empty callee.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteTablesModuleCallRefinesOver need base input.program projectionIds members pointers cells
      value (members.map Input.declaration) function declaration code externs smallTags :=
  fun _ =>
    routeTablesModuleCallRefinesAtFromStores stores Source.Model.prims RouteFunctions
      PrimitiveCalls.portable (smallTags := smallTags) isScalar tables notExtern
      nodups recorded entries inPlace map
      unmapped undeclared value valueTyped
      (applyClosure :=
        ((Source.Model.primsAt smallTags).withWarmCells
          (tablesStored pointers cells value)).applyClosure)
      ((Source.Model.routePrims_keepsInPlace externs smallTags).withWarmCells _) callees
      (fun on => absurd on Bool.false_ne_true) member isCode mapped

@[inherit_doc routeTablesModuleCallRefinesOverWithStores]
theorem routeTablesModuleCallRefinesOverWith :
    type_of% (@routeTablesModuleCallRefinesOverWithStores fieldReads input false) :=
  @routeTablesModuleCallRefinesOverWithStores fieldReads input false

/-- The initialized tables theorem with the checked store contract. -/
theorem routeCheckedTablesModuleCallRefinesOverWith :
    type_of% (@routeTablesModuleCallRefinesOverWithStores fieldReads input true) :=
  @routeTablesModuleCallRefinesOverWithStores fieldReads input true

open scoped CertiLean.Runtime.InPlaceAt

@[inherit_doc routeWarmModuleCallRefinesAtWith]
theorem routeWarmModuleCallRefinesAt : in_place_type% routeWarmModuleCallRefinesAtWith :=
  @routeWarmModuleCallRefinesAtWith false

@[inherit_doc routeModuleCallRefinesOverWith]
theorem routeModuleCallRefinesOver : in_place_type% routeModuleCallRefinesOverWith :=
  @routeModuleCallRefinesOverWith false

@[inherit_doc routeTablesModuleCallRefinesAtWith]
theorem routeTablesModuleCallRefinesAt : in_place_type% routeTablesModuleCallRefinesAtWith :=
  @routeTablesModuleCallRefinesAtWith false

/-- The in-place caller theorem for warm cells used at each closure
depth. The ordinary branch is exactly `routeWarmModuleCallRefinesAt`.
The checked branch additionally uses the store contract. -/
theorem routeWarmModuleCallRefinesAtStores (stores : Bool) :
    type_of% (@routeWarmModuleCallRefinesAtFromStores false input stores
      Source.Model.prims RouteFunctions PrimitiveCalls.portable) := by
  cases stores
  · exact @routeWarmModuleCallRefinesAt input
  · exact @routeWarmModuleCallRefinesAtFromStores false input true
      Source.Model.prims RouteFunctions PrimitiveCalls.portable

/-- The in-place caller theorem for the initialized tables used at each closure
depth. The ordinary branch is exactly `routeTablesModuleCallRefinesAt`.
The checked branch additionally uses the store contract. -/
theorem routeTablesModuleCallRefinesAtStores (stores : Bool) :
    type_of% (@routeTablesModuleCallRefinesAtFromStores false input stores
      Source.Model.prims RouteFunctions PrimitiveCalls.portable) := by
  cases stores
  · exact @routeTablesModuleCallRefinesAt input
  · exact @routeTablesModuleCallRefinesAtFromStores false input true
      Source.Model.prims RouteFunctions PrimitiveCalls.portable

@[inherit_doc routeTablesModuleCallRefinesOverWith]
theorem routeTablesModuleCallRefinesOver : in_place_type% routeTablesModuleCallRefinesOverWith :=
  @routeTablesModuleCallRefinesOverWith false

/-- The counted route without tables, using successful scalar and machine-word projections
as evidence that their objects are constructors. -/
theorem routeModuleCallRefinesOverFields : type_of% (@routeModuleCallRefinesOverWith true) :=
  @routeModuleCallRefinesOverWith true

/-- The counted route with tables, using successful scalar and machine-word projections
as evidence that their objects are constructors. -/
theorem routeTablesModuleCallRefinesOverFields : type_of% (@routeTablesModuleCallRefinesOverWith true) :=
  @routeTablesModuleCallRefinesOverWith true

/-- The ordinary in-place check with both initialized tables and checked stores. -/
theorem routeCheckedTablesModuleCallRefinesOver :
    in_place_type% routeCheckedTablesModuleCallRefinesOverWith :=
  @routeCheckedTablesModuleCallRefinesOverWith false

/-- The field-read variant with both initialized tables and checked stores. -/
theorem routeCheckedTablesModuleCallRefinesOverFields :
    type_of% (@routeCheckedTablesModuleCallRefinesOverWith true) :=
  @routeCheckedTablesModuleCallRefinesOverWith true

end Closing.Input

/-! ## The claim at the reached memories -/

/-- **The claims of the counted route at reached memories.** `RouteModuleCallRefinesOver need base`
gives `CountedReachedRuns` at the runtime `base ghost` of the
headed ghost of `MpzGhost.withMalloc`, in the model `Source.Model.prims.closeCalls P`, at
`externs = .tables gives` with the calls of the tables of standard externs, from the arguments of the
parameters that are not void, with no premise on them, and from every reached memory, where every
part of the tie is derived (`CountedReachedRun.of_routeTie`). For every base runtime, program,
projection identifiers, module, function and body. -/
theorem CountedReachedRuns.of_route {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {externs : Source.Model.Externs} {smallTags : Bool} (noScalars : need.scalars = false)
    (refines : RouteModuleCallRefinesOver need base program projectionIds P function declaration
      code externs smallTags) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds ((Source.Model.routePrims externs smallTags).closeCalls P)
      (nonvoidEntries declaration.params.toList) function declaration code :=
  fun arguments state entryState result bodyState typed _ bound execution =>
    .of_routeTie (fun entry entryHeap => (MpzGhost.withMalloc entry entryHeap).headed) noScalars
      fun codes entry =>
        refines codes entry state.heap arguments state entryState result bodyState typed bound
          execution

/-- The caller premise `warm` at a memory whose scalar areas are filled: the area of every
constructor object holds the `size_t` fields and the scalar bytes of the source object. -/
def ScalarsFilled (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (state : CertiLean.Runtime.State) (reserved : Block → Prop) (allocation : BlockAllocation)
    (memory : Memory.State) : Prop :=
  warm reserved allocation memory ∧ ScalarHeapReady allocation state memory

/-- `ReachedPremise need warm held`: the caller premise `held` of a claim at the reached memories
gives what the bodies ask of such a memory, the caller premise `warm` of the claim at any memory
and, with reads of scalar fields, the one part of the tie that a reached memory may lack. -/
structure ReachedPremise (need : RouteConfig)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (held :
      CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop) :
    Prop where
  /-- The caller premise of the claim at any memory. -/
  warmed : ∀ {state : CertiLean.Runtime.State} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State},
    held state reserved allocation memory → warm reserved allocation memory
  /-- The scalar areas are filled when a body reads one. -/
  filled : need.scalars = true → ∀ {state : CertiLean.Runtime.State} {reserved : Block → Prop}
    {allocation : BlockAllocation} {memory : Memory.State},
    held state reserved allocation memory → ScalarHeapReady allocation state memory

/-- Without reads of scalar fields the caller premise of the claim at any memory is enough. -/
theorem ReachedPremise.of_noScalars {need : RouteConfig}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (noScalars : need.scalars = false) : ReachedPremise need warm fun _ => warm where
  warmed := id
  filled on := absurd (noScalars.symm.trans on) Bool.false_ne_true

/-- For every body the caller premise and filled scalar areas are enough. -/
theorem ReachedPremise.scalarsFilled {need : RouteConfig}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} :
    ReachedPremise need warm (ScalarsFilled warm) where
  warmed := And.left
  filled _ := And.right

/-- The caller premise `warm` at a complete memory of `program` over the starts `start`: one reached
from a start by steps that place each constructor object with all its scalar fields
(`CompleteFrom`). -/
def AtCompleteFrom
    (start : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (codes : Name → Value)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (state : CertiLean.Runtime.State) (reserved : Block → Prop) (allocation : BlockAllocation)
    (memory : Memory.State) : Prop :=
  warm reserved allocation memory ∧
    CompleteFrom program.composites (start reserved) codes reserved allocation state memory

/-- The caller premise `warm` at a complete memory of `program`: `AtCompleteFrom` over the initial
worlds with statics. -/
def AtComplete (program : CheckedProgram) (codes : Name → Value)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (state : CertiLean.Runtime.State) (reserved : Block → Prop) (allocation : BlockAllocation)
    (memory : Memory.State) : Prop :=
  AtCompleteFrom (StaticStart program) program codes warm state reserved allocation memory

/-- **At the complete memories the caller premise is enough for every body**: the scalar areas are
filled there (`CompleteFrom.scalarHeapReady`), when every start meets the caller conditions
(`ready`). -/
theorem ReachedPremise.completeFrom
    {start : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {codes : Name → Value} {need : RouteConfig}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (ready : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ClosureCallerReady projectionIds codes allocation state memory reserved ∧
        ∀ block, reserved block → memory.validBlock block) :
    ReachedPremise need warm (AtCompleteFrom start program codes warm) where
  warmed := And.left
  filled _ := fun held => held.2.scalarHeapReady ready

/-- `ReachedPremise.completeFrom` over the initial worlds with statics. -/
theorem ReachedPremise.complete {program : CheckedProgram} {codes : Name → Value}
    {need : RouteConfig} {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} :
    ReachedPremise need warm (AtComplete program codes warm) :=
  .completeFrom (start := StaticStart program) fun started =>
    started.ready Program.GeneratedMainInlineHeader.identifiers.projection

section

variable {codes : Name → Value} {globals : GlobalInfo}
    {strings : Prop}
    {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {held :
      CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    {start : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {reader : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}

/-- An entry reader can be used at reached memories when it preserves the
readings of the allowed initial ghosts on all mapped integers. -/
def ReadsFrom (reader : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (allowed : DigitTable → MpzGhost → Prop) : Prop :=
  ∀ ⦃a : BlockAllocation⦄ ⦃heap : CertiLean.Runtime.Heap⦄ ⦃m : Memory.State⦄ ⦃r : MpzGhost⦄,
    allowed a.digits r → r.Ties a heap m → (reader a heap).headed.Ties a heap m

/-- A source-heap reader supplies the values and the original headed reader
supplies the headers. Both statements concern the same mapped objects. -/
theorem ReadsFrom.heap
    (reads : ∀ a heap m, (reader a heap).Ties a heap m) :
    ReadsFrom reader (fun _ r => ∃ g : MpzGhost, r = g.headed) := by
  rintro a heap m _ ⟨g, rfl⟩ tied address object value below found payload
  simp only [MpzGhost.headed, tied.mpzHeader below found payload, ↓reduceIte,
    reads a heap m below found payload]

/-- A table reader is unchanged when a call reenters the reached world. -/
theorem ReadsFrom.digits :
    ReadsFrom MpzGhost.withMalloc (fun table r => table.ghost = r) :=
  by rintro _ _ _ _ rfl tied; exact tied

/-- Share the reached-memory proof between the concrete and abstract readers.
In particular the runtime is the one selected by the refinement premise. -/
theorem RouteWarmModuleCallRefinesWith.runFromWith
    {allowed : DigitTable → MpzGhost → Prop}
    (refines : RouteWarmModuleCallRefinesWith reader codes globals need base primitives warm program
      projectionIds P function declaration code strings)
    (reads : ReadsFrom reader allowed)
    (ready : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ClosureCallerReady projectionIds codes allocation state memory reserved ∧
        ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ∃ (r : MpzGhost) (entry : BlockAllocation), allowed allocation.digits r ∧ r.Framed ∧
        RouteTie { need with scalars := false } codes strings r entry allocation state memory)
    (premise : ReachedPremise need warm held)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (primitives.closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model (primitives.closeCallsAt globals P)) .empty entryState code
        (.returned result bodyState)) :
    CountedRunFrom start program codes
      (fun entry entryHeap =>
        base (reader entry entryHeap).headed)
      projectionIds (held state) function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  refine .of_warm (tie := fun entry =>
    RouteTie need codes strings (reader entry state.heap).headed entry)
    ready premise.warmed ?_ fun entry =>
      refines entry state.heap arguments state entryState result bodyState typed bound execution
  intro reserved allocation memory reached holds
  obtain ⟨_, accepted, _, tie⟩ := reached.routeTieWith allowed (fun on => premise.filled on holds)
    ready tied
  exact { tie with mpz := ⟨.refl _, reads accepted tie.mpz.2⟩ }

/-- From any framed starting ghost, use a module certificate for a reader
of the abstract source heap. For example, `MpzGhost.abstractHeap_ties`
supplies the reading law for the model based on allocation extents. -/
theorem RouteWarmModuleCallRefinesWith.runFromHeap
    (refines : RouteWarmModuleCallRefinesWith reader codes globals need base primitives warm program
      projectionIds P function declaration code strings)
    (reads : ∀ a heap m, (reader a heap).Ties a heap m)
    (ready : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ClosureCallerReady projectionIds codes allocation state memory reserved ∧
        ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ∃ (framed : MpzGhost) (entry : BlockAllocation), framed.Framed ∧
        RouteTie { need with scalars := false } codes strings framed.headed entry allocation state memory)
    (premise : ReachedPremise need warm held)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (primitives.closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model (primitives.closeCallsAt globals P)) .empty entryState code
        (.returned result bodyState)) :
    CountedRunFrom start program codes
      (fun entry entryHeap =>
        base (reader entry entryHeap).headed)
      projectionIds (held state) function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  refines.runFromWith (ReadsFrom.heap reads) ready (fun start =>
    let ⟨g, e, framed, tie⟩ := tied start
    ⟨g.headed, e, ⟨g, rfl⟩, framed.headed, tie⟩) premise typed bound execution

end

/-- **The claim of the counted route at one code map, at memories reached from given worlds.** Let
every start meet the caller conditions (`ready`) and the tie, but for the scalar areas, at the
ghost of its table of digits and some entry world (`tied`). Then
`RouteWarmModuleCallRefinesAt codes globals need base primitives warm` gives, for every terminating
run of the body in the model `primitives.closeCallsAt globals P`, the Clight call from every memory
reached at `codes` from a start that meets `held` (`CountedRunFrom`), at the runtime
`base ghost` of the headed ghost of `MpzGhost.withMalloc`, from the
arguments of the parameters that are not void: the tie holds at every reached world as its own entry
world (`ReachedFrom.routeTie`). Both the claim and the initial tie use the same predicate
`strings` for reading strings and thunks. The caller premise `held` gives `warm` and, when a body reads a
scalar field, the filled scalar areas (`ReachedPremise`). For every start, table of arities, base
runtime, source primitives, program, projection identifiers, module, function and body. -/
theorem RouteWarmModuleCallRefinesAt.runFrom {codes : Name → Value} {globals : GlobalInfo}
    {strings : Prop}
    {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {held :
      CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure}
    {start : (Block → Prop) → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refines : RouteWarmModuleCallRefinesAt codes globals need base primitives warm program
      projectionIds P function declaration code strings)
    (ready : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ClosureCallerReady projectionIds codes allocation state memory reserved ∧
        ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {reserved allocation state memory}, start reserved allocation state memory →
      ∃ entry : BlockAllocation, RouteTie { need with scalars := false } codes strings
        allocation.digits.ghost entry allocation state memory)
    (premise : ReachedPremise need warm held)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model (primitives.closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState)
    (execution :
      Exec (CertiLean.Runtime.model (primitives.closeCallsAt globals P)) .empty entryState code
        (.returned result bodyState)) :
    CountedRunFrom start program codes
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds (held state) function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  RouteWarmModuleCallRefinesWith.runFromWith refines ReadsFrom.digits ready (fun start =>
    let ⟨e, tie⟩ := tied start
    ⟨_, e, rfl, DigitTable.ghost_framed _, tie⟩) premise typed bound execution

section

variable
    {start : (Name → Value) → (Block → Prop) → BlockAllocation → CertiLean.Runtime.State →
      Memory.State → Prop}
    {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {externs : Source.Model.Externs} {smallTags : Bool}
    {reader : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}

/-- Use the same reader in all code maps. The initial tie may be given by
any allowed framed reader, including one chosen separately for each start. -/
theorem CountedRunsFrom.of_routeWith {allowed : DigitTable → MpzGhost → Prop}
    (reads : ReadsFrom reader allowed)
    (noScalars : need.scalars = false)
    (ready : ∀ {codeMap reserved allocation state memory},
      start codeMap reserved allocation state memory →
        ClosureCallerReady projectionIds codeMap allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {codeMap reserved allocation state memory},
      start codeMap reserved allocation state memory →
        ∃ (r : MpzGhost) (entry : BlockAllocation), allowed allocation.digits r ∧ r.Framed ∧
          RouteTie need codeMap (RouteStrings program) r entry allocation state memory)
    (refines : ∀ codes, RouteWarmModuleCallRefinesWith reader codes (GlobalInfo.ofDecls P) need base
      ((Source.Model.routePrims externs smallTags).withWarmCells
        (Closing.tablesStored pointers cells value))
      (Closing.TablesWarm members program.input pointers cells value) program projectionIds P
      function declaration code) :
    CountedRunsFrom start program
      (fun entry entryHeap =>
        base (reader entry entryHeap).headed)
      projectionIds
      (((Source.Model.routePrims externs smallTags).withWarmCells
        (Closing.tablesStored pointers cells value)).closeCalls P)
      (nonvoidEntries declaration.params.toList)
      (Closing.TablesWarm members program.input pointers cells value) function declaration code
      fun _ _ => True :=
  fun _ _ _ _ _ typed _ bound execution codes =>
    (refines codes).runFromWith reads ready (fun start =>
      let ⟨r, e, ok, framed, tie⟩ := tied start
      ⟨r, e, ok, framed, tie.withoutScalars⟩) (.of_noScalars noScalars) typed bound execution

/-- For an abstract heap-reader certificate, any framed headed starting ghost suffices.
Use `MpzGhost.abstractHeap_ties` and the array extension of the base to recover
the source-heap model of table calls. -/
theorem CountedRunsFrom.of_routeHeap
    (reads : ∀ a heap m, (reader a heap).Ties a heap m)
    (noScalars : need.scalars = false)
    (ready : ∀ {codeMap reserved allocation state memory},
      start codeMap reserved allocation state memory →
        ClosureCallerReady projectionIds codeMap allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {codeMap reserved allocation state memory},
      start codeMap reserved allocation state memory →
        ∃ (framed : MpzGhost) (entry : BlockAllocation), framed.Framed ∧
          RouteTie need codeMap (RouteStrings program) framed.headed entry allocation state memory)
    (refines : ∀ codes, RouteWarmModuleCallRefinesWith reader codes (GlobalInfo.ofDecls P) need base
      ((Source.Model.routePrims externs smallTags).withWarmCells
        (Closing.tablesStored pointers cells value))
      (Closing.TablesWarm members program.input pointers cells value) program projectionIds P
      function declaration code) :
    CountedRunsFrom start program
      (fun entry entryHeap =>
        base (reader entry entryHeap).headed)
      projectionIds
      (((Source.Model.routePrims externs smallTags).withWarmCells
        (Closing.tablesStored pointers cells value)).closeCalls P)
      (nonvoidEntries declaration.params.toList)
      (Closing.TablesWarm members program.input pointers cells value) function declaration code
      fun _ _ => True :=
  .of_routeWith (ReadsFrom.heap reads) noScalars ready (fun start =>
    let ⟨g, e, framed, tie⟩ := tied start
    ⟨g.headed, e, ⟨g, rfl⟩, framed.headed, tie⟩) refines

end

/-- **The claims of the counted route with closed terms at memories reached from given worlds.**
`RouteTablesModuleCallRefinesOver need base` gives `CountedRunsFrom` at the starts `start` and the
runtime `base ghost` of the headed ghost of
`MpzGhost.withMalloc`, from the arguments of the parameters that are not void, with no premise on
them, and from every reached memory with the statics placed and the cells filled
(`Closing.TablesWarm`), when every start meets the caller conditions (`ready`) and the tie at the
ghost of its table of digits and some entry world (`tied`):
`RouteWarmModuleCallRefinesAt.runFrom` at every code map, for bodies that read no scalar field. For
every start, base runtime, program, projection identifiers, module, tables, values, function and
body. -/
theorem CountedRunsFrom.of_route
    {start : (Name → Value) → (Block → Prop) → BlockAllocation → CertiLean.Runtime.State →
      Memory.State → Prop}
    {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {externs : Source.Model.Externs} {smallTags : Bool} (noScalars : need.scalars = false)
    (ready : ∀ {codeMap reserved allocation state memory},
      start codeMap reserved allocation state memory →
        ClosureCallerReady projectionIds codeMap allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {codeMap reserved allocation state memory},
      start codeMap reserved allocation state memory →
        ∃ entry : BlockAllocation, RouteTie need codeMap (RouteStrings program)
          allocation.digits.ghost entry allocation state memory)
    (refines : RouteTablesModuleCallRefinesOver need base program projectionIds members pointers
      cells value P function declaration code externs smallTags) :
    CountedRunsFrom start program
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds
      (((Source.Model.routePrims externs smallTags).withWarmCells
        (Closing.tablesStored pointers cells value)).closeCalls P)
      (nonvoidEntries declaration.params.toList)
      (Closing.TablesWarm members program.input pointers cells value) function declaration code
      fun _ _ => True :=
  .of_routeWith ReadsFrom.digits noScalars ready (fun start =>
    let ⟨e, tie⟩ := tied start
    ⟨_, e, rfl, DigitTable.ghost_framed _, tie⟩) refines

/-- **The claim of the counted route at one code map, at reached memories.**
`RouteWarmModuleCallRefinesAt codes globals need base primitives warm` gives
`CountedStaticReachedRunsAt` at `codes`: `RouteWarmModuleCallRefinesAt.runFrom` from the initial
memories with statics, where the caller conditions and the tie hold (`ClosureStaticReached.ready`,
`StaticStart.routeTie`), from the arguments of the parameters that are not void, with no premise on
them, and from every reached memory that meets `held` (`ReachedPremise`). For every table of
arities, base runtime, source primitives, program, projection identifiers, module, function and
body. -/
theorem RouteWarmModuleCallRefinesAt.reachedRuns {codes : Name → Value} {globals : GlobalInfo}
    {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {held :
      CertiLean.Runtime.State → (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} (premise : ReachedPremise need warm held)
    (refines : RouteWarmModuleCallRefinesAt codes globals need base primitives warm program
      projectionIds P function declaration code) :
    CountedStaticReachedRunsAt codes program
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds (primitives.closeCallsAt globals P) (nonvoidEntries declaration.params.toList)
      held function declaration code :=
  fun _ _ _ _ _ typed bound execution =>
    refines.runFrom (fun start => start.ready projectionIds)
      (fun start => ⟨_, start.routeTie⟩) premise typed bound execution

/-- The claim of the counted route is the one from warm callers at the caller premise that every
memory meets. -/
theorem RouteModuleCallRefinesOver.warm {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {externs : Source.Model.Externs} {smallTags : Bool}
    (refines : RouteModuleCallRefinesOver need base program projectionIds P function declaration
      code externs smallTags) :
    RouteWarmModuleCallRefinesOver need base (Source.Model.routePrims externs smallTags)
      (fun _ _ _ => True) program projectionIds P function declaration code :=
  fun codes entry entryHeap arguments state entryState result bodyState typed bound execution
      reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds valid _ =>
    refines codes entry entryHeap arguments state entryState result bodyState typed bound execution
      reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds valid

/-- **The claim of a module without closures at the reached memories, at every code map**:
`RouteWarmModuleCallRefinesAt.reachedRuns` at the arities of the module, from every reached memory
that meets the caller premise `held codes`, which gives what the bodies ask (`ReachedPremise`): that
the scalar areas are filled (`ReachedPremise.scalarsFilled`), or that the memory is complete, where
they are (`ReachedPremise.complete`). -/
theorem RouteWarmModuleCallRefinesOver.reachedRuns {need : RouteConfig}
    {base : MpzGhost → Runtime.Interface} {primitives : CertiLean.Runtime.Primitives}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {held : (Name → Value) → CertiLean.Runtime.State → (Block → Prop) → BlockAllocation →
      Memory.State → Prop}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} (premise : ∀ codes, ReachedPremise need warm (held codes))
    (refines : RouteWarmModuleCallRefinesOver need base primitives warm program projectionIds P
      function declaration code) (codes : Name → Value) :
    CountedStaticReachedRunsAt codes program
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds (primitives.closeCalls P) (nonvoidEntries declaration.params.toList)
      (held codes) function declaration code :=
  (refines codes).reachedRuns (premise codes)

/-- **The claims of the counted route with closed terms at reached memories.**
`RouteTablesModuleCallRefinesOver need base` gives `CountedStaticReachedRuns` at the runtime
`base ghost` of the headed ghost of `MpzGhost.withMalloc`, from the
arguments of the parameters that are not void, with no premise on them, and from every reached
memory with the statics placed and the cells filled (`Closing.TablesWarm`):
`CountedRunsFrom.of_route` from the initial memories with statics (`StaticStart.routeTie`), for
bodies that read no scalar field. For every base runtime, program, projection identifiers, module,
tables, values, function and body. -/
theorem CountedStaticReachedRuns.of_route {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {externs : Source.Model.Externs} {smallTags : Bool} (noScalars : need.scalars = false)
    (refines : RouteTablesModuleCallRefinesOver need base program projectionIds members pointers
      cells value P function declaration code externs smallTags) :
    CountedStaticReachedRuns program
      (fun entry entryHeap =>
        base (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds
      (((Source.Model.routePrims externs smallTags).withWarmCells
        (Closing.tablesStored pointers cells value)).closeCalls P)
      (nonvoidEntries declaration.params.toList)
      (Closing.TablesWarm members program.input pointers cells value) function declaration code
      fun _ _ => True :=
  CountedRunsFrom.of_route noScalars
    (fun start => ClosureStaticReached.ready (.start start) projectionIds)
    (fun start => ⟨_, start.routeTie⟩)
    refines

end CertiLean.EndToEnd

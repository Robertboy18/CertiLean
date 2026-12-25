/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Route.Callee
import CertiLean.Simulation.Concrete.Body.Exclusive
import CertiLean.EndToEnd.Closing.Counted.ContractReached
import CertiLean.EndToEnd.Closing.CompleteReached
import CertiLean.EndToEnd.Closing.Counted.StaticReached
import CertiLean.EndToEnd.Closing.Scalar.Shaped
import CertiLean.EndToEnd.Closing.Warm.Tables
import CertiLean.Contract.Route.Check
import CertiLean.Tactic.Certify.Route.Functions
import CertiLean.Tactic.Certify.Route.Module
import CertiLean.Tactic.Certify.Route.Reached
import CertiLean.Contract.Rows.ObjectTagDrops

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
* `routeWarmModuleCallRefinesOver`: the claim holds for every module whose bodies are
  `RouteBodyReady`, with calls of the functions of any map of the route (`RouteFunctions`), and with
  reads of closed terms whose values a premise on the memory of the caller gives.
  `routeModuleCallRefinesOver` and `routeTablesModuleCallRefinesOver` are the two claims.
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
over `Source.Model.prims`. At `externs = true` the source model has the calls of the tables of
standard externs (`Primitives.withTables`), and the runtime has their contracts (`externBase`). At
`smallTags = true` a `cases` of the source model reads only tags below `2 ^ 32`
(`Primitives.smallTags`), so that a default arm may be taken: the C code reads the tag of an object
with `lean_obj_tag`, which has 32 bits, and a boxed scalar can hold 63.
-/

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

/-- **The claim of the counted route** over the base runtime `base` of a ghost: for every code map of the
closures, entry world and entry heap, every terminating run of `code`, the body of `declaration` in
the module `P`, from typed arguments, in the source model whose calls of a declaration of `P` run
its body, is a `ClightCallRunAt` of `function` under the counts and the tie `RouteTie need` at the
headed ghost of `MpzGhost.withMalloc entry entryHeap`, from the arguments of the parameters that are
not void. The arguments have no premise but their types; what the bodies read of the memory is in
the tie, one part for each kind of node in `need`. At `externs = true` the source model also has the
calls of the tables of standard externs. At `smallTags = true` a `cases` of it reads only tags below
`2 ^ 32`: the claim then says nothing about a run that takes a `cases` on a larger one. -/
def RouteModuleCallRefinesOver (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs smallTags : Bool := false) : Prop :=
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
      (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
        (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- **The claim of the counted route from warm callers, at one code map** `codes` of the closures
and the arities `globals` of the partial applications, over the source primitives `primitives` and
the premise `warm` on the reserved blocks, the world and the memory of a caller: as
`RouteModuleCallRefinesOver`, with the source runs over `primitives`, where `pap g ys` allocates a
closure of `g` at the arity that `globals` gives (`closeCallsAt`), and with a Clight run from every
memory that meets `warm` (`ClightCallRunAtWarm`). A body that builds or applies closures has the
claim at the code pointers of its program (`CodePointers`). The predicate `strings` says when
the caller must provide string and thunk representations. The default includes runtime tables. -/
def RouteWarmModuleCallRefinesAt (codes : Name → Value) (globals : GlobalInfo) (need : RouteConfig)
    (base : MpzGhost → Runtime.Interface) (primitives : CertiLean.Runtime.Primitives)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (strings : Prop := RouteStrings program) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState result
    bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (primitives.closeCallsAt globals P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCallsAt globals P)) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAtWarm
      (WithCounts 0
        (RouteTie need codes strings (MpzGhost.withMalloc entry entryHeap).headed
          entry))
      warm program
      (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
        (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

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
(`Closing.TablesWarm`). At `externs = true` the source primitives also have the calls of the tables
of standard externs, and at `smallTags = true` a `cases` reads only tags below `2 ^ 32`. -/
def RouteTablesModuleCallRefinesOver (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs smallTags : Bool := false) : Prop :=
  RouteWarmModuleCallRefinesOver need base
    ((Source.Model.routePrims externs smallTags).withWarmCells
      (Closing.tablesStored pointers cells value))
    (Closing.TablesWarm members program.input pointers cells value) program projectionIds P function
    declaration code

/-- The base runtime of the claims at the inline-closure header, at the ghost `ghost`: the data runtime
layers over `dispatcherBase` at the generated-main projection identifiers with the contracts of the
`Int` arithmetic. The contracts of the registry, of the Nat arithmetic and of the tables of arrays,
strings and thunks come on top of it (`contractArrayRuntimeOver`). -/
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
theorem externBase_data (externs : Bool) (program : CheckedProgram) (ghost : MpzGhost) :
    DataRuntimeIncludes (externBase externs (routeBase program) ghost) program
      Program.GeneratedMainInlineHeader.identifiers.projection :=
  externBase_of_lift
    (holds := fun _ runtime =>
      DataRuntimeIncludes runtime program Program.GeneratedMainInlineHeader.identifiers.projection)
    (fun added includes => includes.lift added)
    (fun _ => (DataRuntimeIncludes.dataRuntime _ _ _).lift _) ghost

/-- The base runtime has the adapted `lean_is_scalar`, with and without the contracts of the tables. -/
theorem externBase_isScalar (externs : Bool) (program : CheckedProgram) (ghost : MpzGhost) :
    IsScalarRuntimeLayer.Includes (externBase externs (routeBase program) ghost) :=
  (externBase_data externs program ghost).isScalar

/-- The base runtime has the reference counts, with and without the contracts of the tables. -/
theorem externBase_refCount (externs : Bool) (program : CheckedProgram) (ghost : MpzGhost) :
    RefCountRuntimeLayer.Includes (externBase externs (routeBase program) ghost) :=
  (externBase_data externs program ghost).refCount

/-- The base runtime has the contracts of the `Int` arithmetic, with and without those of the
tables. -/
theorem externBase_intArith (externs : Bool) (program : CheckedProgram) (ghost : MpzGhost) :
    ContractLayer.IncludesOf Contract.IntArith.family.entries
      (externBase externs (routeBase program) ghost) ghost :=
  externBase_of_lift
    (holds := fun ghost runtime =>
      ContractLayer.IncludesOf Contract.IntArith.family.entries runtime ghost)
    (fun added includes => includes.lift added) (routeBase_intArith program) ghost

/-- `RouteModuleCallRefinesOver` at the base runtime `routeBase` and the generated-main projection
identifiers: the claim at the inline-closure header. At `externs = true` the runtime also has the
contracts of the tables of standard externs (`externBase`). -/
def HeaderRouteModuleCallRefines (need : RouteConfig) (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs smallTags : Bool := false) : Prop :=
  RouteModuleCallRefinesOver need (externBase externs (routeBase program)) program
    Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code externs
    smallTags

/-- `RouteTablesModuleCallRefinesOver` at the base runtime `routeBase` and the generated-main projection
identifiers: the claim with closed terms at the inline-closure header. At `externs = true` the
runtime also has the contracts of the tables of standard externs (`externBase`). -/
def HeaderRouteTablesModuleCallRefines (need : RouteConfig) (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs smallTags : Bool := false) : Prop :=
  RouteTablesModuleCallRefinesOver need (externBase externs (routeBase program)) program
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

/-- Whether every declaration of a module with a join point has at most `maxArgs` parameters. -/
def joinEntries (maxArgs : Nat) (P : List (Decl .impure)) : Bool :=
  P.all fun declaration => !joinsOf declaration || decide (declaration.params.size ≤ maxArgs)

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
    (contracts : externs = true → ContractLayer.IncludesOf routeTableEntries runtime ghost) :
    RouteProfile program runtime projectionIds runtimeHeader primitives :=
  if on : externs then
    { profile with objectUnboxes := some ⟨members, ghost, (contracts on).mono fun _ found =>
        objectUnbox_mem_routeTableEntries found⟩ }
  else profile

/-- The profile with the calls of the tables of standard externs when `externs = true`: those of the
`Array` table, of the exported `Nat` functions, of the exact quotients and of every runtime table. The
refinement of these calls asks more of the program (`TablesDefined`), which the profile does not
check; in particular the program defines no operation without a refinement. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.withExterns
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives}
    (profile : RouteProfile program runtime projectionIds runtimeHeader primitives)
    (externs : Bool) (definitionNamesNodup : (program.input.definitions.map Prod.fst).Nodup) :
    RouteProfile program runtime projectionIds runtimeHeader primitives :=
  match externs with
  | true =>
    { profile with
      arrayCallees := some (ArrayCallees.ofNodup program definitionNamesNodup)
      natCalls := some ⟨definitionNamesNodup⟩
      exactCalls := some ⟨definitionNamesNodup⟩
      tableCalls := some (Source.Model.CallFamily.kinds, ⟨definitionNamesNodup⟩) }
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

/-- The profile of the check of the counted route at the members of `HeaderRouteModuleCallRefines`:
`RouteProfile.headerAt` at their runtime, with the calls of the tables when `externs = true` and
with the bound on the tags of a `cases` when `smallTags = true`. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.header
    (input : Closing.Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    (ghost : MpzGhost)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup)
    (externs smallTags : Bool := false) :
    RouteProfile input.program
      (contractArrayRuntimeOver (externBase externs (routeBase input.program) ghost) ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      ((Source.Model.primsAt smallTags).withPartialApply globals) :=
  (((RouteProfile.headerAt input inline globals
    ((externBase_data externs input.program ghost).lift _) definitionNamesNodup).withExterns externs
      definitionNamesNodup).withUnboxes (ghost := ghost) (input.unboxMembers inline) externs
        (by intro on; subst externs; exact (externBase_contracts _ _).lift _)).atSmallTags smallTags

namespace Closing.Input

variable {fieldReads : Bool} {input : Input}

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

/--
**The members of a module on the counted route refine from warm callers, at one code map.** For
every code map `codes` of the closures, every base runtime `base` with the adapted `lean_is_scalar`
(`isScalar`), every module `members` of distinct names (`nodups`) that is recorded (`recorded`),
declares no modeled extern (`notExtern`), passes the checks of the setters and of the deletions
(`inPlace`) and whose members with join points have few enough parameters (`joinEntries`), every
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
theorem routeWarmModuleCallRefinesAtWith {codes : Name → Value} {globals : GlobalInfo}
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {externs smallTags : Bool}
    {excluded : List Name}
    (tables : externs = true → ExternsReady need input.program base (input :: members) excluded)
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
      RouteFunctions need externs input.program base projectionIds (members.map Input.declaration)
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
      (((Source.Model.routePrims externs smallTags).withWarmCells stored).withApplyClosure
        applyClosure).KeepsInPlace)
    {closures : Bool} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
              (StaticValues.mk pointers value).PlacedAt callee.directContext input.program.input
                reserved allocation memory) ∧
            RouteBodyReady input.programCertificate input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              ((((Source.Model.primsAt smallTags).withWarmCells stored).withApplyClosure
                applyClosure).withPartialApply globals)
              functions callee pointers cells true (joinsOf d) need.drops need.tags
              need.scalars closures excluded checked JoinEnv.empty callee.code)
    (closureNodes :
      closures = true → ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ callee : JoinedCallee input.program
            (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
              (MpzGhost.withMalloc entry entryHeap).headed),
          callee.declaration ∈ members.map Input.declaration →
          callee.baseContext = input.resolved.context input.runtime →
          ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
            (targetLocals :
              ClightSemantics.LocalEnvironment
                (clightModel input.program
                  (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                    (MpzGhost.withMalloc entry entryHeap).headed)))
            (rootAllocation : BlockAllocation),
            ClosureNodes input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds callee.directContext codes applyClosure 0
              (RouteTie need codes (RouteStrings input.program)
                (MpzGhost.withMalloc entry entryHeap).headed entry)
              (RootFrame.WarmWithin warm reserved rootMemory callee.declaration.type targetLocals
                rootAllocation))
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteWarmModuleCallRefinesAt codes globals need base
      (((Source.Model.routePrims externs smallTags).withWarmCells stored).withApplyClosure
        applyClosure) warm input.program projectionIds (members.map Input.declaration) function
      declaration code := by
  intro entry entryHeap arguments state entryState result bodyState typed bound execution
  have framed := MpzGhost.withMalloc_framed entry entryHeap
  have union := ContractLayer.includesOf_union
    (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries)
    (base (MpzGhost.withMalloc entry entryHeap).headed) (MpzGhost.withMalloc entry entryHeap).headed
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
        ((Source.Model.routePrims externs smallTags).withWarmCells stored).call name arguments state
            finalState result →
          Source.Model.prims.call name arguments state finalState result := by
    intro name arguments state finalState result function found call
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (other found)] at call
    cases externs with
    | false => exact call
    | true =>
      exact CertiLean.Runtime.Primitives.call_of_notMem_tableNames
        (fun listed => nomatch found.symm.trans (map.outside rfl _ listed)) call
  refine RouteBodyReady.moduleCallRunOnWith (certified := input.programCertificate)
    (RouteTie.step (projectionIds := projectionIds) framed.headed)
    (fun on _ _ _ held => held.releasedTie on) (fun _ _ _ _ held => held.mpzHeaders)
    (fun on _ _ _ held => held.others on) (fun on _ _ _ held => held.scalarHeap on) rfl
    (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
    (primitives :=
      ((Source.Model.primsAt smallTags).withWarmCells stored).withApplyClosure applyClosure)
    value transport mono valueTyped cellsWarm (joins := joinsOf) (callees entry entryHeap)
    (fun on => closureNodes on entry entryHeap)
    (fun d found on => by
      obtain ⟨other, memberFound, rfl⟩ := List.mem_map.mp found
      have passed := List.all_eq_true.mp entries _ found
      rw [on, Bool.not_true, Bool.false_or, decide_eq_true_eq] at passed
      exact ⟨recorded other memberFound, passed⟩)
    inPlace declarationsNotExtern undeclared
    (calls := ((Source.Model.routePrims externs smallTags).withWarmCells stored).call)
    (fun _ _ _ _ _ call => withTables_of_withWarmCells call)
    (keepsInPlace.withPartialApply _) prims
    (fun name _ _ _ _ _ found call =>
      (CertiLean.Runtime.Primitives.withWarmCells_call_other
        (primitives := Source.Model.primsAt smallTags) (other found)).symm ▸ prims found call)
    (map.refines codes entry entryHeap)
    (fun R closedR directContext caller => by
      cases externs with
      | false => exact TablesRefineAt.of_closedCall (fun _ _ _ _ _ call => call) closedR
      | true =>
        exact RouteTie.tablesRefineAt framed (tables rfl).defined ((isScalar _).lift _)
          (union.mono fun _ found => List.mem_append_left _ (List.mem_append_left _
            (Contract.mem_layerRegistry_of_mem_registry found)))
          (union.mono fun _ found => List.mem_append_left _ (List.mem_append_right _ found))
          (((tables rfl).contracts _).lift _)
          (fun _ _ _ _ _ call => withTables_of_withWarmCells call) closedR)
    (fun entry found _ _ _ _ call =>
      CertiLean.Runtime.Primitives.withWarmCells_call_eq (storedStatic entry found) call)
    (fun entry found _ _ _ _ call =>
      CertiLean.Runtime.Primitives.withWarmCells_call_eq (storedCell entry found) call)
    member isCode mapped arguments state entryState result bodyState typed bound execution

/--
**The members of a module on the counted route refine from warm callers.** It is
`routeWarmModuleCallRefinesAt` at every code map, for bodies that neither
build nor apply closures: the premises are the same, without those on the applications.
-/
theorem routeWarmModuleCallRefinesOverWith
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {externs smallTags : Bool}
    {excluded : List Name}
    (tables : externs = true → ExternsReady need input.program base (input :: members) excluded)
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
      RouteFunctions need externs input.program base projectionIds (members.map Input.declaration)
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
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
              (StaticValues.mk pointers value).PlacedAt callee.directContext input.program.input
                reserved allocation memory) ∧
            RouteBodyReady input.programCertificate input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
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
`routeWarmModuleCallRefinesOver` without closed terms: every declaration of the module has a callee
whose body is `RouteBodyReady` over the function map (`callees`). Then the function that the map
gives the name of a declaration refines its body (`RouteModuleCallRefinesOver need`). It holds for
every program.
-/
theorem routeModuleCallRefinesOverWith
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {externs smallTags : Bool}
    {excluded : List Name}
    (tables : externs = true → ExternsReady need input.program base (input :: members) excluded)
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
      RouteFunctions need externs input.program base projectionIds (members.map Input.declaration)
        functions)
    {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            functions d.name = some callee.lowered.function ∧
            RouteBodyReady input.programCertificate input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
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
theorem routeTablesModuleCallRefinesAtWith {codes : Name → Value} {globals : GlobalInfo}
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {externs smallTags : Bool}
    {excluded : List Name}
    (tables : externs = true → ExternsReady need input.program base (input :: members) excluded)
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
      RouteFunctions need externs input.program base projectionIds (members.map Input.declaration)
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
      (((Source.Model.routePrims externs smallTags).withWarmCells
        (tablesStored pointers cells value)).withApplyClosure applyClosure).KeepsInPlace)
    {closures : Bool} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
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
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              ((Source.Model.primsAt smallTags).withPartialApply globals)
              functions callee pointers cells true (joinsOf d) need.drops need.tags need.scalars
              closures excluded checked JoinEnv.empty callee.code)
    (closureNodes :
      closures = true → ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ callee : JoinedCallee input.program
            (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
              (MpzGhost.withMalloc entry entryHeap).headed),
          callee.declaration ∈ members.map Input.declaration →
          callee.baseContext = input.resolved.context input.runtime →
          ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
            (targetLocals :
              ClightSemantics.LocalEnvironment
                (clightModel input.program
                  (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                    (MpzGhost.withMalloc entry entryHeap).headed)))
            (rootAllocation : BlockAllocation),
            ClosureNodes input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds callee.directContext codes applyClosure 0
              (RouteTie need codes (RouteStrings input.program)
                (MpzGhost.withMalloc entry entryHeap).headed entry)
              (RootFrame.WarmWithin (TablesWarm members input.program.input pointers cells value)
                reserved rootMemory callee.declaration.type targetLocals rootAllocation))
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteWarmModuleCallRefinesAt codes globals need base
      (((Source.Model.routePrims externs smallTags).withWarmCells
        (tablesStored pointers cells value)).withApplyClosure applyClosure)
      (TablesWarm members input.program.input pointers cells value) input.program projectionIds
      (members.map Input.declaration) function declaration code := by
  have unmapped :
      ∀ name, (tablesStored pointers cells value name).isSome = true → functions name = none :=
    fun _ found => have ⟨_, stored⟩ := Option.isSome_iff_exists.mp found
      of_tablesUnmapped unmapped stored
  exact routeWarmModuleCallRefinesAtWith isScalar tables notExtern nodups recorded entries inPlace map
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

/--
**The members of a module on the counted route refine over their closed terms.** It is
`routeTablesModuleCallRefinesAt` at every code map, for bodies that neither
build nor apply closures (`RouteTablesModuleCallRefinesOver need`): the premises are the same,
without those on the applications.
-/
theorem routeTablesModuleCallRefinesOverWith
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {externs smallTags : Bool}
    {excluded : List Name}
    (tables : externs = true → ExternsReady need input.program base (input :: members) excluded)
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
      RouteFunctions need externs input.program base projectionIds (members.map Input.declaration)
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
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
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
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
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
    routeTablesModuleCallRefinesAtWith (smallTags := smallTags) isScalar tables notExtern
      nodups recorded entries inPlace map
      unmapped undeclared value valueTyped
      (applyClosure :=
        ((Source.Model.primsAt smallTags).withWarmCells
          (tablesStored pointers cells value)).applyClosure)
      ((Source.Model.routePrims_keepsInPlace externs smallTags).withWarmCells _) callees
      (fun on => absurd on Bool.false_ne_true) member isCode mapped

open scoped CertiLean.Runtime.InPlaceAt

@[inherit_doc routeWarmModuleCallRefinesAtWith]
theorem routeWarmModuleCallRefinesAt : in_place_type% routeWarmModuleCallRefinesAtWith :=
  @routeWarmModuleCallRefinesAtWith false

@[inherit_doc routeWarmModuleCallRefinesOverWith]
theorem routeWarmModuleCallRefinesOver : in_place_type% routeWarmModuleCallRefinesOverWith :=
  @routeWarmModuleCallRefinesOverWith false

@[inherit_doc routeModuleCallRefinesOverWith]
theorem routeModuleCallRefinesOver : in_place_type% routeModuleCallRefinesOverWith :=
  @routeModuleCallRefinesOverWith false

@[inherit_doc routeTablesModuleCallRefinesAtWith]
theorem routeTablesModuleCallRefinesAt : in_place_type% routeTablesModuleCallRefinesAtWith :=
  @routeTablesModuleCallRefinesAtWith false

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

/-- `routeTablesModuleCallRefinesAt` over the function map of the module with the comparisons of the
registry, the conversions and the Nat and the `Int` arithmetic of `lean.h`
(`CalleeEntryReady.routeFunctions`), which the claims about closures use. -/
theorem CalleeEntryReady.routeTablesModuleCallRefinesAt_linked {codes : Name → Value}
    {globals : GlobalInfo} (ready : input.CalleeEntryReady) {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (intContracts :
      ∀ ghost, ContractLayer.IncludesOf Contract.IntArith.family.entries (base ghost) ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    {need : RouteConfig} {externs smallTags : Bool}
    {excluded : List Name}
    (tables : externs = true → ExternsReady need input.program base (input :: members) excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlace (members.map Input.declaration) = true)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {applyClosure :
      CertiLean.Runtime.Value → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (keepsInPlace :
      (((Source.Model.routePrims externs smallTags).withWarmCells
        (tablesStored pointers cells value)).withApplyClosure applyClosure).KeepsInPlace)
    {closures : Bool} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : JoinedCallee input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
                natSelected arithSelected pointers cells d.name = some callee.lowered.function ∧
            (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
            (∀ pointer ∈ pointers, ∀ info cName,
              Direct.requireFunction callee.directContext pointer.1 = .ok info →
                info.callMode ≠ .standardExtern cName) ∧
            (∀ cellEntry ∈ cells, ∀ info cName,
              Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                info.callMode ≠ .standardExtern cName) ∧
            RouteBodyReady input.programCertificate input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              ((Source.Model.primsAt smallTags).withPartialApply globals)
              (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
                natSelected arithSelected pointers cells)
              callee pointers cells true (joinsOf d) need.drops need.tags need.scalars
              closures excluded checked JoinEnv.empty callee.code)
    (closureNodes :
      closures = true → ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ callee : JoinedCallee input.program
            (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
              (MpzGhost.withMalloc entry entryHeap).headed),
          callee.declaration ∈ members.map Input.declaration →
          callee.baseContext = input.resolved.context input.runtime →
          ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
            (targetLocals :
              ClightSemantics.LocalEnvironment
                (clightModel input.program
                  (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                    (MpzGhost.withMalloc entry entryHeap).headed)))
            (rootAllocation : BlockAllocation),
            ClosureNodes input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds callee.directContext codes applyClosure 0
              (RouteTie need codes (RouteStrings input.program)
                (MpzGhost.withMalloc entry entryHeap).headed entry)
              (RootFrame.WarmWithin (TablesWarm members input.program.input pointers cells value)
                reserved rootMemory callee.declaration.type targetLocals rootAllocation))
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctionsNatInt members links selection intSelected intIds natSelected
        arithSelected pointers cells declaration.name = some function) :
    RouteWarmModuleCallRefinesAt codes globals need base
      (((Source.Model.routePrims externs smallTags).withWarmCells
        (tablesStored pointers cells value)).withApplyClosure applyClosure)
      (TablesWarm members input.program.input pointers cells value) input.program projectionIds
      (members.map Input.declaration) function declaration code :=
  routeTablesModuleCallRefinesAt isScalar tables notExtern nodups recorded entries inPlace
    (ready.routeFunctions links linked isScalar intContracts sliced intSliced natSliced arithSliced
      tables notExtern pointers cells)
    (contractModuleTableFunctionsNatInt_unmapped _ _ _ _ _ _ _ _ _) undeclared value valueTyped
    keepsInPlace callees closureNodes member isCode mapped

end Closing.Input

/-! ## The claim at the reached memories -/

/-- **The claims of the counted route at reached memories.** `RouteModuleCallRefinesOver need base`
gives `CountedReachedRuns` at the runtime map `contractArrayRuntimeOver (base ghost) ghost` of the
headed ghost of `MpzGhost.withMalloc`, in the model `Source.Model.prims.closeCalls P`, at
`externs = true` with the calls of the tables of standard externs, from the arguments of the
parameters that are not void, with no premise on them, and from every reached memory, where every
part of the tie is derived (`CountedReachedRun.of_routeTie`). For every base runtime, program,
projection identifiers, module, function and body. -/
theorem CountedReachedRuns.of_route {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {externs smallTags : Bool} (noScalars : need.scalars = false)
    (refines : RouteModuleCallRefinesOver need base program projectionIds P function declaration
      code externs smallTags) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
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

/-- **The claim of the counted route at one code map, at memories reached from given worlds.** Let
every start meet the caller conditions (`ready`) and the tie, but for the scalar areas, at some
headed ghost with the frame law and some entry world (`tied`). Then
`RouteWarmModuleCallRefinesAt codes globals need base primitives warm` gives, for every terminating
run of the body in the model `primitives.closeCallsAt globals P`, the Clight call from every memory
reached at `codes` from a start that meets `held` (`CountedRunFrom`), at the runtime map
`contractArrayRuntimeOver (base ghost) ghost` of the headed ghost of `MpzGhost.withMalloc`, from the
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
      ∃ (framed : MpzGhost) (entry : BlockAllocation), framed.Framed ∧
        RouteTie { need with scalars := false } codes strings framed.headed entry
          allocation state memory)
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
        contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds (held state) function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  .of_warm
    (tie := fun entry =>
      RouteTie need codes strings
        (MpzGhost.withMalloc entry state.heap).headed entry)
    ready premise.warmed
    (fun reached holds => reached.routeTie (fun on => premise.filled on holds) ready tied)
    fun entry =>
      refines entry state.heap arguments state entryState result bodyState typed bound execution

/-- **The claims of the counted route with closed terms at memories reached from given worlds.**
`RouteTablesModuleCallRefinesOver need base` gives `CountedRunsFrom` at the starts `start` and the
runtime map `contractArrayRuntimeOver (base ghost) ghost` of the headed ghost of
`MpzGhost.withMalloc`, from the arguments of the parameters that are not void, with no premise on
them, and from every reached memory with the statics placed and the cells filled
(`Closing.TablesWarm`), when every start meets the caller conditions (`ready`) and the tie at some
headed ghost with the frame law and some entry world (`tied`):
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
    {code : Code .impure} {externs smallTags : Bool} (noScalars : need.scalars = false)
    (ready : ∀ {codeMap reserved allocation state memory},
      start codeMap reserved allocation state memory →
        ClosureCallerReady projectionIds codeMap allocation state memory reserved ∧
          ∀ block, reserved block → memory.validBlock block)
    (tied : ∀ {codeMap reserved allocation state memory},
      start codeMap reserved allocation state memory →
        ∃ (framed : MpzGhost) (entry : BlockAllocation), framed.Framed ∧
          RouteTie need codeMap (RouteStrings program) framed.headed entry allocation state
            memory)
    (refines : RouteTablesModuleCallRefinesOver need base program projectionIds members pointers
      cells value P function declaration code externs smallTags) :
    CountedRunsFrom start program
      (fun entry entryHeap =>
        contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds
      (((Source.Model.routePrims externs smallTags).withWarmCells
        (Closing.tablesStored pointers cells value)).closeCalls P)
      (nonvoidEntries declaration.params.toList)
      (Closing.TablesWarm members program.input pointers cells value) function declaration code
      fun _ _ => True :=
  fun _ _ _ _ _ typed _ bound execution codes =>
    (refines codes).runFrom ready
      (fun start =>
        let ⟨framed, entry, frame, tie⟩ := tied start
        ⟨framed, entry, frame, tie.withoutScalars⟩)
      (.of_noScalars noScalars) typed bound execution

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
        contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds (primitives.closeCallsAt globals P) (nonvoidEntries declaration.params.toList)
      held function declaration code :=
  fun _ _ _ _ _ typed bound execution =>
    refines.runFrom (fun start => start.ready projectionIds)
      StaticStart.routeTie premise typed bound execution

/-- The claim of the counted route is the one from warm callers at the caller premise that every
memory meets. -/
theorem RouteModuleCallRefinesOver.warm {need : RouteConfig} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} {externs smallTags : Bool}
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
        contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds (primitives.closeCalls P) (nonvoidEntries declaration.params.toList)
      (held codes) function declaration code :=
  (refines codes).reachedRuns (premise codes)

/-- **The claims of the counted route with closed terms at reached memories.**
`RouteTablesModuleCallRefinesOver need base` gives `CountedStaticReachedRuns` at the runtime map
`contractArrayRuntimeOver (base ghost) ghost` of the headed ghost of `MpzGhost.withMalloc`, from the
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
    {code : Code .impure} {externs smallTags : Bool} (noScalars : need.scalars = false)
    (refines : RouteTablesModuleCallRefinesOver need base program projectionIds members pointers
      cells value P function declaration code externs smallTags) :
    CountedStaticReachedRuns program
      (fun entry entryHeap =>
        contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds
      (((Source.Model.routePrims externs smallTags).withWarmCells
        (Closing.tablesStored pointers cells value)).closeCalls P)
      (nonvoidEntries declaration.params.toList)
      (Closing.TablesWarm members program.input pointers cells value) function declaration code
      fun _ _ => True :=
  CountedRunsFrom.of_route noScalars
    (fun start => ClosureStaticReached.ready (.start start) projectionIds) StaticStart.routeTie
    refines

end CertiLean.EndToEnd

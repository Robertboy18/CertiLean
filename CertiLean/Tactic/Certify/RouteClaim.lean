/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.RouteCallee
import CertiLean.Simulation.Concrete.Body.Exclusive
import CertiLean.EndToEnd.Closing.CountedContractReached
import CertiLean.EndToEnd.Closing.CountedStaticReached
import CertiLean.EndToEnd.Closing.WarmTables
import CertiLean.Runtime.Contract.RouteCheck
import CertiLean.Tactic.Certify.RouteIntArith
import CertiLean.Tactic.Certify.RouteModule
import CertiLean.Tactic.Certify.RouteReached

/-!
# The claim of the counted route

* `RouteModuleCallRefinesOver need base`: every terminating run of a declaration of the module is a
  run of its C function under the counts and the tie `RouteTie need`.
* `RouteTablesModuleCallRefinesOver need base`: the same for a module whose bodies read closed terms,
  from the callers whose memory has the statics placed and the once cells filled
  (`Closing.TablesWarm`).
* `CalleeEntryReady.routeWarmModuleCallRefinesOver_linked`: the claim holds for every module whose
  bodies are `RouteBodyReady`, with calls of the module, of linked functions, of the comparisons of
  the registry and of the Nat and the `Int` arithmetic of `lean.h`, and with reads of closed terms
  whose values a premise on the memory of the caller gives. `CalleeEntryReady.routeModuleCallRefinesOver_linked`
  and `CalleeEntryReady.routeTablesModuleCallRefinesOver_linked` are the two claims.
* `CountedReachedRuns.of_route`, `CountedStaticReachedRuns.of_route`: from the claims to the
  memories reached from the initial memory, where every part of the tie is proved and only the
  premise of the once cells is left.

All results are for every program and module. The tie of scalar fields is not in the claim yet
(`need.scalars` is false), and the source model has no calls of the tables of arrays.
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
open CertiLean.Tactic.Certify.ArrayCall (StringsDefined arrayEntries)

/-- **The claim of the counted route** over the base runtime `base` of a ghost: for every code map of the
closures, entry world and entry heap, every terminating run of `code`, the body of `declaration` in
the module `P`, from typed arguments, in the source model whose calls of a declaration of `P` run
its body, is a `ClightCallRunAt` of `function` under the counts and the tie `RouteTie need` at the
headed ghost of `MpzGhost.withMalloc entry entryHeap`, from the arguments of the parameters that are
not void. The arguments have no premise but their types; what the bodies read of the memory is in
the tie, one part for each kind of node in `need`. -/
def RouteModuleCallRefinesOver (need : RouteNeeds) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (codes : Name → Value) (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments
    state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAt
      (WithCounts 0
        (RouteTie need codes (StringsDefined program) (MpzGhost.withMalloc entry entryHeap).headed
          entry))
      program
      (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
        (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- **The claim of the counted route from warm callers**, over the source primitives `primitives` and
the premise `warm` on the reserved blocks, the world and the memory of a caller: as
`RouteModuleCallRefinesOver`, with the source runs over `primitives`, and with a Clight run from every
memory that meets `warm` (`ClightCallRunAtWarm`). -/
def RouteWarmModuleCallRefinesOver (need : RouteNeeds) (base : MpzGhost → Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (codes : Name → Value) (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments
    state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (primitives.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty
        entryState code (.returned result bodyState) →
    ClightCallRunAtWarm
      (WithCounts 0
        (RouteTie need codes (StringsDefined program) (MpzGhost.withMalloc entry entryHeap).headed
          entry))
      warm program
      (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
        (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result

/-- **The claim of the counted route with closed terms**: `RouteWarmModuleCallRefinesOver` over the
source primitives whose calls of the names of the table of statics `pointers` and of the table of once
cells `cells` return their values `value`, from the callers whose memory has the statics placed at
the direct context of every input of `members` and the cells filled with these values
(`Closing.TablesWarm`). -/
def RouteTablesModuleCallRefinesOver (need : RouteNeeds) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  RouteWarmModuleCallRefinesOver need base
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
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

/-- The base runtime has the adapted `lean_is_scalar`, at every ghost. -/
theorem routeBase_isScalar (program : CheckedProgram) (ghost : MpzGhost) :
    IsScalarRuntimeLayer.Includes (routeBase program ghost) :=
  (DataRuntimeIncludes.dataRuntime _ _ _).isScalar.lift _

/-- The base runtime has the contracts of the `Int` arithmetic, at every ghost. -/
theorem routeBase_intArith (program : CheckedProgram) (ghost : MpzGhost) :
    ContractLayer.IncludesOf Contract.IntArith.family.entries (routeBase program ghost) ghost :=
  ContractLayer.includesOf_union _ _ _

/-- `RouteModuleCallRefinesOver` at the base runtime `routeBase` and the generated-main projection
identifiers: the claim at the inline-closure header. -/
def HeaderRouteModuleCallRefines (need : RouteNeeds) (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  RouteModuleCallRefinesOver need (routeBase program) program
    Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code

/-- `RouteTablesModuleCallRefinesOver` at the base runtime `routeBase` and the generated-main projection
identifiers: the claim with closed terms at the inline-closure header. -/
def HeaderRouteTablesModuleCallRefines (need : RouteNeeds) (program : CheckedProgram)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  RouteTablesModuleCallRefinesOver need (routeBase program) program
    Program.GeneratedMainInlineHeader.identifiers.projection members pointers cells value P function
    declaration code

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

/-- Whether every declaration of a module with a join point has at most `maxArgs` parameters, none
of them void. -/
def joinEntries (maxArgs : Nat) (P : List (Decl .impure)) : Bool :=
  P.all fun declaration => !joinsOf declaration ||
    (decide (declaration.params.size ≤ maxArgs) &&
      declaration.params.toList.all fun parameter => !parameter.type.isVoid)

namespace Closing.Input

/-- `objectTagLayer` over the runtime of `HeaderRouteModuleCallRefines` at the ghost `ghost`. -/
noncomputable def routeTagLayer (input : Input) (inline : input.inlineClosure = true)
    (ghost : MpzGhost) :
    ObjectTagLayer input.program (contractArrayRuntimeOver (routeBase input.program ghost) ghost) :=
  input.objectTagLayer inline ((routeBase_isScalar _ _).lift _)

end Closing.Input

/-- The profile of the members of `HeaderRouteModuleCallRefines`: `BodyProfile.headerDropsOver` over
their runtime, with the exclusiveness chain of the inline-closure header
(`ExclusiveChain.of_inlineBuild`) and its declaration of `lean_ctor_set_tag`, so that its bodies may
test, reuse and retag an object. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.headerRoute
    (input : Closing.Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    (ghost : MpzGhost)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile input.program (contractArrayRuntimeOver (routeBase input.program ghost) ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  have chain : ExclusiveChain input.program
      Program.GeneratedMainInlineHeader.identifiers.projection input.header :=
    ExclusiveChain.of_inlineBuild (input.inlineHeader_build_eq inline)
      (by rw [input.program_eq_headerProgram inline]; rfl) definitionNamesNodup
  { BodyProfile.headerDropsOver input inline globals
      (((DataRuntimeIncludes.dataRuntime _ _ _).lift _).lift _) with
    exclusive := some ⟨Classical.choose chain, ⟨Classical.choose_spec chain⟩⟩
    setTagHeader :=
      some ⟨GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
        (SetTagHeaderClight.spec _)
        (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index) (by decide))
        (input.inlineHeader_build_eq inline)⟩ }

/-- The profile of the check of the counted route at the members of `HeaderRouteModuleCallRefines`:
`BodyProfile.headerRoute` with the object-tag layer of the program and the declaration of
`lean_del_object` of the inline-closure header, so that its bodies may also take a `cases` on
objects and delete the block of an object. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.RouteProfile.header
    (input : Closing.Input) (inline : input.inlineClosure = true) (globals : GlobalInfo)
    (ghost : MpzGhost)
    (definitionNamesNodup : (input.program.input.definitions.map Prod.fst).Nodup) :
    RouteProfile input.program (contractArrayRuntimeOver (routeBase input.program ghost) ghost)
      Program.GeneratedMainInlineHeader.identifiers.projection input.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.headerRoute input inline globals ghost definitionNamesNodup with
    objectTags := some (input.routeTagLayer inline ghost)
    deleteHeader :=
      some ⟨GeneratedMain.InlineRuntimeHeaderClight.externalBoundaryCertificate_of_build _ _ _
        (DeleteHeaderClight.spec _)
        (GeneratedMain.InlineRuntimeHeaderClight.mem_externalSpecs (by mem_by_index) (by decide))
        (input.inlineHeader_build_eq inline)⟩ }

namespace Closing.Input

variable {input : Input}

/-- A member of a module among the inputs `members` whose body is `RouteBodyReady` at the table of
statics `pointers` and the table of once cells `cells` gives the premise `callees` of
`CalleeEntryReady.routeTablesModuleCallRefinesOver_linked` at its declaration: its generated callee
(`RouteCalleeReady.callee`), whose direct context is that of an input of `members` and calls no name
of the tables as a standard extern (`Closing.Input.staticTableCheck`,
`Closing.Input.onceCellsCheck`). -/
theorem RouteCalleeReady.tablesCallee (ready : input.RouteCalleeReady) {members : List Input}
    (mem : input ∈ members) {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    [SameInput program input.program] {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {tails joins drops tags : Bool}
    {excluded : List Name} {checked : List (Decl .impure)}
    (lookup : functions input.declaration.name = some input.function)
    (staticChecked : input.staticTableCheck pointers = true)
    (cellsChecked : input.onceCellsCheck cells = true)
    (bodyReady :
      RouteBodyReady input.programCertificate program runtime projectionIds P primitives functions
        (ready.callee program runtime) pointers cells tails joins drops tags excluded checked
        JoinEnv.empty (ready.callee program runtime).code) :
    ∃ callee : GeneratedCallee program runtime, callee.declaration = input.declaration ∧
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
        callee pointers cells tails joins drops tags excluded checked JoinEnv.empty callee.code :=
  ⟨ready.callee program runtime, rfl, rfl, lookup, ⟨input, mem, rfl⟩,
    (of_staticTableCheck staticChecked).2, (of_onceCellsCheck cellsChecked).2, bodyReady⟩

/--
**The members of a module on the counted route refine from warm callers.** For every base runtime
`base` with the adapted `lean_is_scalar` (`isScalar`) and the contracts of the `Int` arithmetic
(`intContracts`), every selection of contracts and lists `natSelected` and `arithSelected` of kinds of
the Nat and the `Int` arithmetic whose slices are in `input.program` (`sliced`, `natSliced`,
`arithSliced`), every module `members` of distinct names and parameters of distinct names (`nodups`)
that is recorded (`recorded`), declares no modeled extern (`notExtern`), passes the checks of the
setters and of the deletions (`inPlace`) and whose members with join points have no void parameter
and few enough parameters
(`joinEntries`), every function map `functions` with only entries of the map of the module
(`restricts`), and every table of statics `pointers` and of once cells `cells` whose names have their
values `value` as stored values (`storedStatic`, `storedCell`), are mapped to no function (`unmapped`)
and are names of no member (`undeclared`): if the premise `warm` passes to later worlds and to more
reserved blocks (`transport`, `mono`) and gives the statics and the cells their values (`callees`,
`cellsWarm`, `valueTyped`), and at the headed ghost of every entry world and entry heap every
declaration of the module has a generated callee whose body is `RouteBodyReady` over `functions` at the
switches `drops` and `tags` of `need` (`callees`), then the function of every declaration refines its
body over the stored values (`RouteWarmModuleCallRefinesOver need`). It is
`RouteBodyReady.moduleCallRunOn` with the calls of the modeled externs
`CalleeEntryReady.natIntArithPrimitivesRefineAtTable` under the tie of the route
(`RouteTie.tableKeeps`), without the tie of scalar fields. It holds for every program.
-/
theorem CalleeEntryReady.routeWarmModuleCallRefinesOver_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (intContracts :
      ∀ ghost, ContractLayer.IncludesOf Contract.IntArith.family.entries (base ghost) ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    {need : RouteNeeds} (noScalars : need.scalars = false)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups :
      (members.map fun member => member.declaration.name).Nodup ∧
        ∀ member ∈ members,
          (member.declaration.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlace (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (restricts :
      ∀ ⦃name : Name⦄ ⦃function : Clight.Function⦄, functions name = some function →
        input.contractModuleTableFunctionsNatInt members links selection false intIds natSelected
          arithSelected [] [] name = some function)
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
    {excluded : List Name} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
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
              ((Source.Model.prims.withWarmCells stored).withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              functions callee pointers cells (!joinsOf d) (joinsOf d) need.drops need.tags excluded
              checked JoinEnv.empty callee.code)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteWarmModuleCallRefinesOver need base (Source.Model.prims.withWarmCells stored) warm
      input.program projectionIds (members.map Input.declaration) function declaration code := by
  intro codes entry entryHeap arguments state entryState result bodyState typed bound execution
  have framed := MpzGhost.withMalloc_framed entry entryHeap
  have union := ContractLayer.includesOf_union
    (Contract.layerRegistry ++ arrayEntries ++ Contract.NatArith.family.entries)
    (base (MpzGhost.withMalloc entry entryHeap).headed) (MpzGhost.withMalloc entry entryHeap).headed
  have declarationsNotExtern :
      ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := fun _ found => by
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp found
    exact notExtern other otherMem
  have primitiveRuns := ready.natIntArithPrimitivesRefineAtTable links linked
    (projectionIds := projectionIds) ((isScalar _).lift _) sliced (intIds := intIds) natSliced
    arithSliced notExtern
    (union.mono fun _ found => List.mem_append_left _ (List.mem_append_left _ found))
    (union.mono fun _ found => List.mem_append_right _ found) ((intContracts _).lift _)
    (RouteTie.tableKeeps (need := need) (code := codes) (strings := StringsDefined input.program)
      (entry := entry) framed)
  have names : ((members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact nodups.1
  refine RouteBodyReady.moduleCallRunOn (certified := input.programCertificate)
    (RouteTie.keeps (projectionIds := projectionIds) framed.headed noScalars)
    (fun on _ _ _ held => held.releasedTie on) (fun _ _ _ _ held => held.mpzHeaders)
    (fun on _ _ _ held => held.others on) rfl
    (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
    (primitives := Source.Model.prims.withWarmCells stored) value transport mono valueTyped cellsWarm
    (joins := joinsOf) (callees entry entryHeap)
    (fun d found on => by
      obtain ⟨other, memberFound, rfl⟩ := List.mem_map.mp found
      have passed := List.all_eq_true.mp entries _ found
      rw [on, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at passed
      exact ⟨recorded other memberFound, passed.1, fun parameter parameterFound => by
        simpa using List.all_eq_true.mp passed.2 parameter parameterFound⟩)
    inPlace
    (fun _ found => by
      obtain ⟨other, memberFound, rfl⟩ := List.mem_map.mp found
      exact nodups.2 other memberFound)
    declarationsNotExtern undeclared (calls := (Source.Model.prims.withWarmCells stored).call)
    (fun _ _ _ _ _ call => Or.inl (Or.inl call))
    ((Source.Model.prims_keepsInPlace.withWarmCells stored).withPartialApply _)
    (fun name _ _ _ _ _ found call => by
      have other : stored name = none := by
        cases read : stored name with
        | none => rfl
        | some _ => exact absurd (found.symm.trans (unmapped name (by rw [read]; rfl))) nofun
      exact CertiLean.Runtime.Primitives.withWarmCells_call_other other ▸ call)
    (fun _ _ _ _ _ _ _ call => call)
    (fun name arguments state finalState result typed function found =>
      primitiveRuns name arguments state finalState result typed function (restricts found))
    (fun R closedR directContext caller =>
      ⟨TableCallsRefineAt.of_closedCall (T := Source.Model.ArrayOp.table)
          (fun _ _ _ _ _ call => call) closedR,
        TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
          (fun _ _ _ _ _ call => call) closedR⟩)
    (fun entry found _ _ _ _ call =>
      CertiLean.Runtime.Primitives.withWarmCells_call_eq (storedStatic entry found) call)
    (fun entry found _ _ _ _ call =>
      CertiLean.Runtime.Primitives.withWarmCells_call_eq (storedCell entry found) call)
    member isCode mapped arguments state entryState result bodyState typed bound execution

/--
**The members of a module on the counted route refine.** The premises are those of
`CalleeEntryReady.routeWarmModuleCallRefinesOver_linked` without closed terms, over the function map
of the module: every declaration of the module has a generated callee whose body is `RouteBodyReady`
over that map (`callees`). Then the function that the map gives the name of a declaration refines its
body (`RouteModuleCallRefinesOver need`). It holds for every program.
-/
theorem CalleeEntryReady.routeModuleCallRefinesOver_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (intContracts :
      ∀ ghost, ContractLayer.IncludesOf Contract.IntArith.family.entries (base ghost) ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    {need : RouteNeeds} (noScalars : need.scalars = false)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups :
      (members.map fun member => member.declaration.name).Nodup ∧
        ∀ member ∈ members,
          (member.declaration.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlace (members.map Input.declaration) = true)
    {excluded : List Name} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleTableFunctionsNatInt members links selection false intIds natSelected
                arithSelected [] [] d.name = some callee.lowered.function ∧
            RouteBodyReady input.programCertificate input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed)
              projectionIds (members.map Input.declaration)
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleTableFunctionsNatInt members links selection false intIds
                natSelected arithSelected [] [])
              callee [] [] (!joinsOf d) (joinsOf d) need.drops need.tags excluded checked
              JoinEnv.empty callee.code)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctionsNatInt members links selection false intIds natSelected
        arithSelected [] [] declaration.name = some function) :
    RouteModuleCallRefinesOver need base input.program projectionIds
      (members.map Input.declaration) function declaration code := by
  intro codes entry entryHeap arguments state entryState result bodyState typed bound execution
    reserved allocation memory argumentValues caller callerLocals callerTemps continuation temporary
    relation holds reservedValid related casted
  exact ready.routeWarmModuleCallRefinesOver_linked links linked isScalar intContracts sliced
    natSliced arithSliced noScalars notExtern nodups recorded entries inPlace
    (fun _ _ found => found) (pointers := []) (cells := [])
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
**The members of a module on the counted route refine over their closed terms.** The premises are
those of `CalleeEntryReady.routeWarmModuleCallRefinesOver_linked` at a table of statics `pointers` and a
table of once cells `cells`, over the function map of the module without their names
(`contractModuleTableFunctionsNatInt`): every declaration of the module has a generated callee whose
direct context is that of an input of `members` and calls no name of the tables as a standard extern,
with a body that is `RouteBodyReady` over that map (`callees`, which `RouteCalleeReady.tablesCallee`
gives). Then for every value `value` of the generated type of each cell the function of every
declaration refines its body from the callers with the statics placed and the cells filled
(`RouteTablesModuleCallRefinesOver need`). It holds for every program.
-/
theorem CalleeEntryReady.routeTablesModuleCallRefinesOver_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (intContracts :
      ∀ ghost, ContractLayer.IncludesOf Contract.IntArith.family.entries (base ghost) ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    {need : RouteNeeds} (noScalars : need.scalars = false)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups :
      (members.map fun member => member.declaration.name).Nodup ∧
        ∀ member ∈ members,
          (member.declaration.params.toList.map fun parameter => parameter.fvarId.name).Nodup)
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
    {excluded : List Name} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
            input.contractModuleTableFunctionsNatInt members links selection false intIds natSelected
                arithSelected pointers cells d.name = some callee.lowered.function ∧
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
              (Source.Model.prims.withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration)))
              (input.contractModuleTableFunctionsNatInt members links selection false intIds
                natSelected arithSelected pointers cells)
              callee pointers cells (!joinsOf d) (joinsOf d) need.drops need.tags excluded checked
              JoinEnv.empty callee.code)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctionsNatInt members links selection false intIds natSelected
        arithSelected pointers cells declaration.name = some function) :
    RouteTablesModuleCallRefinesOver need base input.program projectionIds members pointers cells
      value (members.map Input.declaration) function declaration code := by
  have restricts :
      ∀ ⦃name : Name⦄ ⦃function : Clight.Function⦄,
        input.contractModuleTableFunctionsNatInt members links selection false intIds natSelected
            arithSelected pointers cells name = some function →
          input.contractModuleTableFunctionsNatInt members links selection false intIds natSelected
            arithSelected [] [] name = some function := by
    intro name function found
    rw [contractModuleTableFunctionsNatInt_nil]
    unfold contractModuleTableFunctionsNatInt at found
    split at found
    · cases found
    · split at found
      · cases found
      · exact found
  have unmapped :
      ∀ name, (tablesStored pointers cells value name).isSome = true →
        input.contractModuleTableFunctionsNatInt members links selection false intIds natSelected
          arithSelected pointers cells name = none := by
    intro name found
    unfold contractModuleTableFunctionsNatInt
    rcases exists_mem_of_tablesStored found with
      ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
    · have named : (pointers.any fun other => other.1 == pointer.1) = true :=
        List.any_eq_true.mpr ⟨pointer, pointerMember, beq_self_eq_true pointer.1⟩
      simp only [named, ↓reduceIte]
    · have named : (cells.any fun other => other.1 == cellEntry.1) = true :=
        List.any_eq_true.mpr ⟨cellEntry, cellMember, beq_self_eq_true cellEntry.1⟩
      simp only [named, ↓reduceIte, ite_self]
  exact ready.routeWarmModuleCallRefinesOver_linked links linked isScalar intContracts sliced
    natSliced arithSliced noScalars notExtern nodups recorded entries inPlace restricts value
    (fun _ found => tablesStored_of_static found) (fun _ found => tablesStored_of_cell found)
    unmapped (tablesWarm_transport members _ pointers cells value)
    (tablesWarm_mono members _ pointers cells value) valueTyped (fun _ _ _ holds => holds.2)
    undeclared
    (fun entry entryHeap d found => by
      obtain ⟨callee, same, baseContext_eq, lookup, ⟨holder, holderMember, context_eq⟩,
        staticExterns, cellExterns, bodyReady⟩ := callees entry entryHeap d found
      refine ⟨callee, same, baseContext_eq, lookup, fun _ _ _ holds => ?_,
        bodyReady.map
          (fun _ node => CalleeBodyReadyWith.withWarmCells
            (stored := tablesStored pointers cells value) (fun name info cName isStored required => ?_)
            unmapped node)
          rfl⟩
      · rw [context_eq]
        exact holds.1 holder holderMember
      · rcases exists_mem_of_tablesStored isStored with
          ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
        · exact staticExterns pointer pointerMember info cName required
        · exact cellExterns cellEntry cellMember info cName required)
    member isCode mapped

end Closing.Input

/-! ## The claim at the reached memories -/

/-- **The claims of the counted route at reached memories.** `RouteModuleCallRefinesOver need base`
gives `CountedReachedRuns` at the runtime map `contractArrayRuntimeOver (base ghost) ghost` of the headed
ghost of `MpzGhost.withMalloc`, in the model `Source.Model.prims.closeCalls P`, from the arguments of the
parameters that are not void, with no premise on them, and from every reached memory, where every
part of the tie is derived (`CountedReachedRun.of_routeTie`). For every base runtime, program,
projection identifiers, module, function and body. -/
theorem CountedReachedRuns.of_route {need : RouteNeeds} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} (noScalars : need.scalars = false)
    (refines : RouteModuleCallRefinesOver need base program projectionIds P function declaration
      code) :
    CountedReachedRuns program
      (fun entry entryHeap =>
        contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds (Source.Model.prims.closeCalls P)
      (nonvoidEntries declaration.params.toList) function declaration code :=
  fun arguments state entryState result bodyState typed _ bound execution =>
    .of_routeTie (fun entry entryHeap => (MpzGhost.withMalloc entry entryHeap).headed)
      (fun on => absurd (noScalars.symm.trans on) Bool.false_ne_true) fun codes entry =>
        refines codes entry state.heap arguments state entryState result bodyState typed bound
          execution

/-- **The claims of the counted route with closed terms at reached memories.**
`RouteTablesModuleCallRefinesOver need base` gives `CountedStaticReachedRuns` at the runtime map
`contractArrayRuntimeOver (base ghost) ghost` of the headed ghost of `MpzGhost.withMalloc`, from the
arguments of the
parameters that are not void, with no premise on them, and from every reached memory with the statics
placed and the cells filled (`Closing.TablesWarm`): every part of the tie is derived
(`ClosureStaticReached.routeTie`). For every base runtime, program, projection identifiers, module,
tables, values, function and body. -/
theorem CountedStaticReachedRuns.of_route {need : RouteNeeds} {base : MpzGhost → Runtime.Interface}
    {program : CheckedProgram} {projectionIds : ProjectionHeaderClight.Identifiers}
    {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
    {code : Code .impure} (noScalars : need.scalars = false)
    (refines : RouteTablesModuleCallRefinesOver need base program projectionIds members pointers
      cells value P function declaration code) :
    CountedStaticReachedRuns program
      (fun entry entryHeap =>
        contractArrayRuntimeOver (base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed)
      projectionIds
      ((Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value)).closeCalls P)
      (nonvoidEntries declaration.params.toList)
      (Closing.TablesWarm members program.input pointers cells value) function declaration code
      fun _ _ => True :=
  .of_warm
    (tie := fun codes entry entryHeap =>
      RouteTie need codes (StringsDefined program) (MpzGhost.withMalloc entry entryHeap).headed entry)
    (fun _ reached => reached.routeTie fun on =>
      absurd (noScalars.symm.trans on) Bool.false_ne_true)
    fun codes entry entryHeap arguments state entryState result bodyState typed _ =>
      refines codes entry entryHeap arguments state entryState result bodyState typed

end CertiLean.EndToEnd

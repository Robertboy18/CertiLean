/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.HeaderCountedShaped
public import CertiLean.Contract.ShapedHeaders
public import CertiLean.Contract.WarmShaped
public import CertiLean.EndToEnd.Closing.Ground
public import CertiLean.EndToEnd.Closing.Once.Cold
public import CertiLean.EndToEnd.Closing.Warm.Tables
public import CertiLean.Simulation.Concrete.Body.Once.Stored

/-!
# The contract route of shaped bodies that read statics and once cells, at the inline-closure header

`GeneratedCallee.warmShapedCallRefinesAt` (`Contract/WarmShaped.lean`) is the warm claim
of a shaped body without self tail calls over primitives whose calls of the names of a table of
ground statics and a table of once cells return the stored values. This file closes it at the
inline-closure header, over the primitives of the source model that read the stored values of both
tables (`Primitives.withWarmCells` at `Closing.tablesStored`), for a body whose witness
passes the validator over a call table with both tables:

* `Heap.CallsShaped.withWarmCells`: the calls of `primitives.withWarmCells stored` are shaped when
  those of `primitives` are and the signature claims no result shape for a stored name;
* `CountedShapedReadyAt.withWarmCells`: a body certified over `primitives` is certified over
  `primitives.withWarmCells stored`, when the context of the callee calls no stored name as a
  standard extern and the function map maps none;
* `staticReads_withWarmCells`, `onceReads_withWarmCells`: those primitives meet the read premises
  of the warm claim at every pair of tables whose names differ from the declaration's;
* `EndToEnd.HeaderContractWarmShapedCallRefines good`: the warm claim at the data runtime layers
  over `EndToEnd.dispatcherBase` with the contracts of the slow paths, under the counts at headroom
  `0` and the predicate `good entry entryHeap`, at every entry world and entry heap;
* `Closing.Input.contractTableFunctions`: the function map of the contract route at the names
  other than the declaration's and those of both tables;
  `Closing.Input.closedCallsRefineAt_contractTableFunctions`: its closed calls over the primitives
  with the stored values refine where the primitive calls of the contract route refine;
* `Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_of`: the claim (claim level
  1 under the contract scope) of a body whose witness passes
  `BodyModule.validateCountedShapedAtWith objectCases false` with the leaf check
  `ContractLine.checkCounted` over a call table whose ground statics and once cells are the two
  tables, for every object check sound for a claim predicate and every predicate `good` with the
  laws of the counted simulation under which the primitive calls refine and the `lean_obj_tag`
  callee runs on every claimed discriminant;
* `Closing.Input.CalleeEntryReady.headerContractWarmShapedCallRefines_linked`: it at the constructor
  claims (`checkObjectCases`) and the tie of `MpzGhost.withWord entry entryHeap`;
  `Closing.Input.CalleeEntryReady.headerContractWarmShapedHeadersCallRefines_linked`: it at every
  claim other than `live` (`checkObjectCasesHeaders`) and the tie with the header tags of the
  objects other than constructors (`OtherHeaders`).

The arms of such a body may compare `Nat`s through the contracts of the registry, read object
fields, read the ground statics and once cells of the tables and make no self tail call. The claim
holds for every program, every pair of tables and every stored value of the types of the cells.
-/

@[expose] public section

open Lean
open Lean.Compiler.LCNF

namespace CertiLean.Simulation.Concrete.Heap

/-- The calls of `primitives.withWarmCells stored` are shaped when those of `primitives` are and
the signature claims no result shape for a name with a stored value (`results`): the call of such
a name keeps the state (`WarmCellRead`). -/
theorem CallsShaped.withWarmCells {P : List (Decl .impure)} {signature : ShapeSignature}
    {primitives : CertiLean.Runtime.Primitives}
    {stored : Name → Option CertiLean.Runtime.Value}
    (shaped : CallsShaped P signature primitives.call)
    (results : ∀ name, (stored name).isSome = true → signature.result name = none) :
    CallsShaped P signature (primitives.withWarmCells stored).call := by
  intro name arguments state state' result call argumentsShaped below
  unfold CertiLean.Runtime.Primitives.withWarmCells at call
  dsimp only at call
  split at call
  · rename_i found
    cases call
    exact ⟨ShapeStep.refl _, by rw [results name found]; exact Shaped.none _ _⟩
  · exact shaped name arguments state state' result call argumentsShaped below

end CertiLean.Simulation.Concrete.Heap

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

/-- A body certified by `CountedShapedReadyAt` over `primitives` is certified over the primitives
that read the stored values `stored` (`Primitives.withWarmCells`), when the context of the callee
calls no name with a stored value as a standard extern (`externs`) and `functions` maps none
(`unmapped`): `CalleeBodyReadyWith.withWarmCells` at every `body` node. -/
theorem CountedShapedReadyAt.withWarmCells {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved runtimeBoundary
        LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {claims : ObjectShape → Prop}
    {shapes : ShapeContext} {tails : Bool} {leaf : Code .impure → Prop} {code : Code .impure}
    {stored : Name → Option CertiLean.Runtime.Value}
    (externs :
      ∀ name info cName, (stored name).isSome = true →
        Direct.requireFunction callee.directContext name = .ok info →
          info.callMode ≠ .standardExtern cName)
    (unmapped : ∀ name, (stored name).isSome = true → functions name = none)
    (ready :
      CountedShapedReadyAt certified program runtime projectionIds P primitives functions callee
        pointers cells claims shapes tails leaf code) :
    CountedShapedReadyAt certified program runtime projectionIds P
      (primitives.withWarmCells stored) functions callee pointers cells claims shapes tails leaf
      code := by
  induction ready with
  | body ready lined => exact .body (ready.withWarmCells externs unmapped) lined
  | objectTag layer lookup objectType claim shape _ armsReady =>
      exact .objectTag layer lookup objectType claim shape armsReady
  | fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape _
      nextReady =>
      exact .fieldProjection projectionIds_eq certificate composites_eq valueShape objectType shape
        nextReady

/-- The primitives with the stored values of both tables meet the premise `staticReads` of
`GeneratedCallee.warmShapedCallRefinesAt` at every table of statics whose names are not the
declaration's (`fresh`): the call of such a name keeps the state and returns its value
(`Primitives.withWarmCells_call_eq`, `Closing.tablesStored_of_static`). -/
theorem staticReads_withWarmCells {base : CertiLean.Runtime.Primitives}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue} {declaration : Decl .impure}
    (fresh : ∀ entry ∈ pointers, entry.1 ≠ declaration.name) :
    ∀ entry ∈ (StaticValues.mk pointers value).pointers, entry.1 ≠ declaration.name ∧
      ∀ {arguments state finalState result},
        (base.withWarmCells (CertiLean.EndToEnd.Closing.tablesStored pointers cells value)).call
          entry.1 arguments state finalState result →
        finalState = state ∧ result = (StaticValues.mk pointers value).value entry.1 :=
  fun entry member => ⟨fresh entry member, fun call =>
    CertiLean.Runtime.Primitives.withWarmCells_call_eq
      (CertiLean.EndToEnd.Closing.tablesStored_of_static member) call⟩

/-- The primitives with the stored values of both tables meet the premise `onceReads` of
`GeneratedCallee.warmShapedCallRefinesAt` at every table of once cells whose names are not the
declaration's (`fresh`): the call of such a name keeps the state and returns its value
(`Primitives.withWarmCells_call_eq`, `Closing.tablesStored_of_cell`). -/
theorem onceReads_withWarmCells {base : CertiLean.Runtime.Primitives}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {value : Name → SourceValue} {declaration : Decl .impure}
    (fresh : ∀ entry ∈ cells, entry.1 ≠ declaration.name) :
    ∀ entry ∈ cells, entry.1 ≠ declaration.name ∧
      ∀ {arguments state finalState result},
        (base.withWarmCells (CertiLean.EndToEnd.Closing.tablesStored pointers cells value)).call
          entry.1 arguments state finalState result →
        finalState = state ∧ result = value entry.1 :=
  fun entry member => ⟨fresh entry member, fun call =>
    CertiLean.Runtime.Primitives.withWarmCells_call_eq
      (CertiLean.EndToEnd.Closing.tablesStored_of_cell member) call⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
  (ShapeContext ShapeSignature ParametersShaped CallsShaped ObjectShape ShapeImplies HeapInvariant
    checkModule checkModule_sound)

/-- The warm claim of a shaped body at the inline-closure header under the predicate `good`: at
every entry world `entry` and entry heap `entryHeap`, every terminating run of `code` from typed
arguments with the parameter shapes of `shapes`, in a heap below its allocation frontier, in the
model of the closed calls of `declaration` over the source primitives that read the stored values
of the tables `pointers` and `cells` with the values `value` (`Closing.tablesStored`), is a
`ClightCallRunAtWarm` of `function` in `clightModel program (headerContractRuntime program entry
entryHeap)` under the counts at headroom `0` and `good entry entryHeap`, from every caller world
where the statics are placed at the emitter context `context` (`StaticValues.PlacedAt`) and the
cells hold their values (`OnceStatics.Warm`). -/
def HeaderContractWarmShapedCallRefines
    (good : BlockAllocation → CertiLean.Runtime.Heap → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (shapes : ShapeContext) (context : Direct.Context)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    (arguments : List CertiLean.Runtime.Value)
    (state entryState bodyState : CertiLean.Runtime.State) (result : CertiLean.Runtime.Value),
    ParametersTyped declaration.params.toList arguments →
    ParametersShaped shapes state.heap declaration.params.toList arguments →
    state.HeapBelowNext →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value)).closeCalls
            [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value)).closeCalls
            [declaration]))
        JoinEnv.empty entryState code (.returned result bodyState) →
    ClightCallRunAtWarm (WithCounts 0 (good entry entryHeap))
      (fun reserved allocation memory =>
        (StaticValues.mk pointers value).PlacedAt context program.input reserved allocation
            memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
            reserved allocation memory)
      program (headerContractRuntime program entry entryHeap)
      Program.GeneratedMainInlineHeader.identifiers.projection function
      (GeneratedValueType · declaration.type) arguments state (Source.Model.leave state bodyState)
      result

namespace Closing

namespace Input

variable {input : Input}

variable (input) in
/-- `input.contractCellFunctions links selection false intIds (fun _ => none) cells` at the names
other than those of the entries of the table of statics `pointers`, and none at those: the
function map of `CalleeEntryReady.headerContractWarmShapedCallRefines_linked`, whose body reads
both tables through `Primitives.withWarmCells`. -/
def contractTableFunctions (links : List (Name × Clight.Function)) (selection : ContractSelection)
    (intIds : NatToIntClight.Identifiers) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Name → Option Clight.Function :=
  fun name =>
    if pointers.any (·.1 == name) then none
    else input.contractCellFunctions links selection false intIds (fun _ => none) cells name

/-- The function map `input.contractTableFunctions links selection intIds pointers cells` maps no
name with a stored value of the tables (`exists_mem_of_tablesStored`). -/
theorem contractTableFunctions_stored {links : List (Name × Clight.Function)}
    {selection : ContractSelection} {intIds : NatToIntClight.Identifiers}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    {name : Name} (found : (tablesStored pointers cells value name).isSome = true) :
    input.contractTableFunctions links selection intIds pointers cells name = none := by
  unfold contractTableFunctions contractCellFunctions
  rcases exists_mem_of_tablesStored found with ⟨entry, member, rfl⟩ | ⟨entry, member, rfl⟩
  · have named : (pointers.any fun other => other.1 == entry.1) = true :=
      List.any_eq_true.mpr ⟨entry, member, beq_self_eq_true entry.1⟩
    simp only [named, ↓reduceIte]
  · have named : (cells.any fun other => other.1 == entry.1) = true :=
      List.any_eq_true.mpr ⟨entry, member, beq_self_eq_true entry.1⟩
    simp only [named, Bool.or_true, ↓reduceIte, ite_self]

/-- The closed calls of the declaration of `input` over the source primitives that read the
stored values of the tables `pointers` and `cells` refine at the function map
`input.contractTableFunctions links selection intIds pointers cells` under every predicate `good`
under which the primitive calls of the contract route refine at
`input.contractFunctionsTied links selection false intIds` (`primitives`), for every call relation
`R` in those closed calls (`closed`): the map maps neither the declaration nor a stored name nor,
at another name, a function that `contractFunctionsTied` does not map, so every call of `R` at a
name that it maps is a primitive call of the source model (`Source.closedCall_cases`,
`Primitives.withWarmCells_call_other`). -/
theorem closedCallsRefineAt_contractTableFunctions
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {links : List (Name × Clight.Function)} {selection : ContractSelection}
    {intIds : NatToIntClight.Identifiers} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
    (primitives :
      CallsRefineAt good input.program runtime projectionIds [input.declaration]
        (input.contractFunctionsTied links selection false intIds) Source.Model.prims.call)
    (R : Source.CallRel
      (CertiLean.Runtime.model
        ((Source.Model.prims.withWarmCells (tablesStored pointers cells value)).withPartialApply
          (GlobalInfo.ofDecls [input.declaration]))))
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells
              (tablesStored pointers cells value)).withPartialApply
              (GlobalInfo.ofDecls [input.declaration])))
          [input.declaration]
          ((Source.Model.prims.withWarmCells
            (tablesStored pointers cells value)).withPartialApply
            (GlobalInfo.ofDecls [input.declaration])).call
          Source.Model.enter Source.Model.leave name arguments state finalState result) :
    CallsRefineAt good input.program runtime projectionIds [input.declaration]
      (input.contractTableFunctions links selection intIds pointers cells) R := by
  intro name arguments state finalState result call function mapped
  cases found : tablesStored pointers cells value name with
  | some _ =>
      rw [contractTableFunctions_stored (by rw [found]; rfl)] at mapped
      cases mapped
  | none =>
      unfold contractTableFunctions at mapped
      split at mapped
      · cases mapped
      · unfold contractCellFunctions at mapped
        split at mapped
        · cases mapped
        · rename_i fresh
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at fresh
          rcases Source.closedCall_cases (closed _ _ _ _ _ call.2) with
            primitive | ⟨d, member, named, -⟩
          · change (Source.Model.prims.withWarmCells (tablesStored pointers cells value)).call
              name arguments state finalState result at primitive
            rw [CertiLean.Runtime.Primitives.withWarmCells_call_other found] at primitive
            exact primitives name arguments state finalState result ⟨call.1, primitive⟩ function
              (by simpa only [Option.or_none] using mapped)
          · rw [List.mem_singleton] at member
            subst member
            exact absurd named.symm fresh.1

/-- The function map `input.contractTableFunctions links selection intIds pointers cells` does not
map the declaration of `input` (`contractCellFunctions_declaration`). -/
theorem contractTableFunctions_declaration {links : List (Name × Clight.Function)}
    {selection : ContractSelection} {intIds : NatToIntClight.Identifiers}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} :
    input.contractTableFunctions links selection intIds pointers cells input.declaration.name =
      none := by
  unfold contractTableFunctions
  split
  · rfl
  · exact contractCellFunctions_declaration

/--
**The warm contract claim of a shaped body that reads ground statics and once cells, at the
inline-closure header, for every object check and every predicate with the laws of the counted
simulation (compiler IR → C refinement under the contract scope).**

For an input evaluated with the inline-closure header (`inline`), whose module passes
`checkModule` at the shape signature `signature` (`moduleChecked`), which claims no result shape
for the modeled externs (`primResults`) and for the names of a table of ground statics `pointers`
and a table of once cells `cells` (`staticResults`, `cellResults`), whose tables pass
`staticTableCheck` and `onceCellsCheck` (`staticChecked`, `cellsChecked`: their names are not the
declaration's and the context of the declaration calls none as a standard extern), for an object
check `objectCases` sound for the claim predicate `claims` (`objectSound`) and a predicate `good`
of every entry world and entry heap with the laws of the counted simulation (`keeps`,
`keepsIncrement`, `keepsStore`, `keepsPreserve`, `keepsLet`) under which the primitive calls of
the contract route refine (`primitives`) and the `lean_obj_tag` callee runs on every discriminant
of a claimed shape (`tagRuns`): if for every entry world and entry heap the witness `witness`
passes `BodyModule.validateCountedShapedAtWith objectCases false` with the leaf check
`ContractLine.checkCounted excluded checked` for the profile `BodyProfile.headerContract`, the call
table `table` over the function map `input.contractTableFunctions links selection intIds pointers
cells` whose ground statics are `pointers` and whose once cells are `cells` (`tableStatics`,
`tableCells`), the object-tag layer `headerContractObjectTagLayer` and the parameter shapes of the
declaration under `signature`, at the generated callee of the declaration over
`headerContractRuntime` (`validated`), then for every value `value` of the generated type of each
cell (`valueTyped`) the Clight function `input.function` refines the body over the stored values
of the tables from the caller worlds where the statics are placed and the cells are warm
(`HeaderContractWarmShapedCallRefines good`).

`GeneratedCallee.warmShapedCallRefinesAt` over the source primitives that read the stored values:
the certified body is over them (`CountedShapedReadyAt.withWarmCells`), their calls are shaped
(`CallsShaped.withWarmCells`) and meet the read premises (`staticReads_withWarmCells`,
`onceReads_withWarmCells`), and the closed calls refine
(`closedCallsRefineAt_contractTableFunctions`).
-/
theorem CalleeEntryReady.headerContractWarmShapedCallRefines_of
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) (inline : input.inlineClosure = true)
    {links : List (Name × Clight.Function)} {selection : ContractSelection}
    {intIds : NatToIntClight.Identifiers} {signature : ShapeSignature}
    (moduleChecked : checkModule [input.declaration] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (staticChecked : input.staticTableCheck pointers = true)
    (cellsChecked : input.onceCellsCheck cells = true)
    (staticResults : ∀ entry ∈ pointers, signature.result entry.1 = none)
    (cellResults : ∀ entry ∈ cells, signature.result entry.1 = none)
    (table : BodyModule input.program
      (input.contractTableFunctions links selection intIds pointers cells))
    (tableStatics : table.statics = pointers) (tableCells : table.cells = cells)
    {objectCases : Direct.Context → ShapeContext → FVarId → Bool} {claims : ObjectShape → Prop}
    (objectSound :
      ∀ {directContext : Direct.Context} {shapes : ShapeContext} {discriminant : FVarId},
        objectCases directContext shapes discriminant = true →
          ∃ (discriminantType : Expr) (claimed : ObjectShape),
            directContext.localType discriminant = some discriminantType ∧
              Direct.isObjectType discriminantType = true ∧ claims claimed ∧
              ShapeImplies (shapes discriminant) (some claimed) = true)
    {good : BlockAllocation → CertiLean.Runtime.Heap → BlockAllocation →
      CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : ∀ entry entryHeap,
      TieKeeps Program.GeneratedMainInlineHeader.identifiers.projection (good entry entryHeap))
    (keepsIncrement : ∀ entry entryHeap, KeepsIncrementZero (good entry entryHeap))
    (keepsStore : ∀ entry entryHeap, KeepsReplaceStore (good entry entryHeap))
    (keepsPreserve : ∀ entry entryHeap, KeepsPreserveTarget (good entry entryHeap))
    (keepsLet : ∀ entry entryHeap, KeepsLetAssign (good entry entryHeap))
    (primitives : ∀ entry entryHeap,
      CallsRefineAt (WithCounts 0 (good entry entryHeap)) input.program
        (headerContractRuntime input.program entry entryHeap)
        Program.GeneratedMainInlineHeader.identifiers.projection [input.declaration]
        (input.contractFunctionsTied links selection false intIds) Source.Model.prims.call)
    (tagRuns : ∀ entry entryHeap {shapes : ShapeContext}
        {ids : GeneratedMain.InlineHeaderClight.Identifiers} {base : Runtime.Interface}
        {discriminant : FVarId} {claimed : ObjectShape},
        IsScalarRuntimeLayer.Clight1ObjectTagSlice input.program ids → claims claimed →
          ShapeImplies (shapes discriminant) (some claimed) = true →
            ObjectTagCalleeRuns input.program base ids
              Program.GeneratedMainInlineHeader.identifiers.projection (HeapInvariant shapes)
              [WithCounts 0 (good entry entryHeap)] discriminant)
    {excluded : List Name} {checked : List (Decl .impure)} {witness : ShapedWitness}
    (validated : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      BodyModule.validateCountedShapedAtWith objectCases false
          (ContractLine.checkCounted excluded checked)
          (BodyProfile.headerContract input inline (GlobalInfo.ofDecls [input.declaration]) entry
            entryHeap)
          table (some (input.headerContractObjectTagLayer inline entry entryHeap))
          (signature.locals input.declaration.name) [input.declaration]
          (ready.callee body input.program (headerContractRuntime input.program entry entryHeap))
          witness input.code = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    HeaderContractWarmShapedCallRefines good input.program
      (signature.locals input.declaration.name) input.directContext pointers cells value
      input.function input.declaration input.code := by
  intro entry entryHeap
  let callee :=
    ready.callee body input.program (headerContractRuntime input.program entry entryHeap)
  have staticsFacts := of_staticTableCheck staticChecked
  have cellsFacts := of_onceCellsCheck cellsChecked
  have certifiedReady :=
    (BodyModule.validateCountedShapedAtWith_sound (certified := input.programCertificate)
      objectSound witness input.code (validated entry entryHeap)).withWarmCells
      (stored := tablesStored pointers cells value)
      (fun name info cName found required => by
        rcases exists_mem_of_tablesStored found with ⟨static, member, rfl⟩ | ⟨cell, member, rfl⟩
        · exact staticsFacts.2 static member info cName required
        · exact cellsFacts.2 cell member info cName required)
      (fun _ found => contractTableFunctions_stored found)
  rw [tableStatics, tableCells] at certifiedReady
  exact callee.warmShapedCallRefinesAt (certified := input.programCertificate) (claims := claims)
    (primitives := Source.Model.prims.withWarmCells (tablesStored pointers cells value))
    (statics := StaticValues.mk pointers value) (value := value) rfl rfl (signature := signature)
    (fun _ _ _ _ evaluation => evaluation)
    ⟨fun _ _ _ _ _ evaluation => evaluation, fun _ _ _ _ _ evaluation => evaluation⟩
    (CallsShaped.withWarmCells (CallsShaped.prim primResults) fun name found => by
      rcases exists_mem_of_tablesStored found with ⟨static, member, rfl⟩ | ⟨cell, member, rfl⟩
      · exact staticResults static member
      · exact cellResults cell member)
    (checkModule_sound moduleChecked) (keeps entry entryHeap) (keepsIncrement entry entryHeap)
    (keepsStore entry entryHeap) (keepsPreserve entry entryHeap) (keepsLet entry entryHeap)
    (fun R closed =>
      closedCallsRefineAt_contractTableFunctions (primitives entry entryHeap) R closed)
    contractTableFunctions_declaration
    (fun slice claim shape => tagRuns entry entryHeap slice claim shape)
    (staticReads_withWarmCells staticsFacts.1) valueTyped (onceReads_withWarmCells cellsFacts.1)
    certifiedReady

/--
**The warm contract claim of a shaped body that reads ground statics and once cells, at the
inline-closure header and the constructor claims (compiler IR → C refinement under the contract scope).**

`CalleeEntryReady.headerContractWarmShapedCallRefines_of` at `checkObjectCases`
(`checkObjectCases_sound_claims`) and the tie of the framed ghost `MpzGhost.withWord entry
entryHeap` (`MpzGhost.withWord_framed`, with its laws), under which the primitive calls refine
(`CalleeEntryReady.countedPrimitivesRefineAt`) and the callee runs on every discriminant of a
constructor claim (`ObjectTagCalleeRuns.of_constructorClaim`).
-/
theorem CalleeEntryReady.headerContractWarmShapedCallRefines_linked
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {signature : ShapeSignature}
    (moduleChecked : checkModule [input.declaration] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (staticChecked : input.staticTableCheck pointers = true)
    (cellsChecked : input.onceCellsCheck cells = true)
    (staticResults : ∀ entry ∈ pointers, signature.result entry.1 = none)
    (cellResults : ∀ entry ∈ cells, signature.result entry.1 = none)
    (table : BodyModule input.program
      (input.contractTableFunctions links selection intIds pointers cells))
    (tableStatics : table.statics = pointers) (tableCells : table.cells = cells)
    {excluded : List Name} {checked : List (Decl .impure)} {witness : ShapedWitness}
    (validated : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      BodyModule.validateCountedShapedAtWith checkObjectCases false
          (ContractLine.checkCounted excluded checked)
          (BodyProfile.headerContract input inline (GlobalInfo.ofDecls [input.declaration]) entry
            entryHeap)
          table (some (input.headerContractObjectTagLayer inline entry entryHeap))
          (signature.locals input.declaration.name) [input.declaration]
          (ready.callee body input.program (headerContractRuntime input.program entry entryHeap))
          witness input.code = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    HeaderContractWarmShapedCallRefines
      (fun entry entryHeap => MpzTied (MpzGhost.withWord entry entryHeap) entry) input.program
      (signature.locals input.declaration.name) input.directContext pointers cells value
      input.function input.declaration input.code :=
  ready.headerContractWarmShapedCallRefines_of body inline moduleChecked primResults staticChecked
    cellsChecked staticResults cellResults table tableStatics tableCells
    checkObjectCases_sound_claims
    (fun entry entryHeap => (MpzGhost.withWord_framed entry entryHeap).keeps _ entry)
    (fun entry entryHeap => (MpzGhost.withWord_framed entry entryHeap).keepsIncrementZero entry)
    (fun entry entryHeap => (MpzGhost.withWord_framed entry entryHeap).keepsReplaceStore entry)
    (fun entry entryHeap => (MpzGhost.withWord_framed entry entryHeap).keepsPreserveTarget entry)
    (fun entry entryHeap => (MpzGhost.withWord_framed entry entryHeap).keepsLetAssign entry)
    (fun entry entryHeap =>
      ready.countedPrimitivesRefineAt links linked
        (DataRuntimeIncludes.dataRuntime dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection).isScalar
        sliced (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
        (intIds := intIds) (entry := entry) (MpzGhost.withWord_framed entry entryHeap))
    (fun _ _ => fun slice claim shape => .of_constructorClaim slice claim shape) validated value
    valueTyped

/--
**The warm contract claim of a shaped body that reads ground statics and once cells, at the
inline-closure header and every claim other than `live` (compiler IR → C refinement under the contract
scope).**

`CalleeEntryReady.headerContractWarmShapedCallRefines_of` at `checkObjectCasesHeaders`
(`checkObjectCasesHeaders_sound`) and the tie of the framed ghost `MpzGhost.withWord entry
entryHeap` with the header tags of the objects other than constructors (`OtherHeaders`): the laws
of both hold together (the `and` laws of `Contract/ShapedHeaders.lean`), the primitive
calls keep every existing block at the same source state, which keeps both
(`CalleeEntryReady.countedPrimitivesRefineAt_of`), and the callee runs on every discriminant of a
claim other than `live` (`ObjectTagCalleeRuns.of_shapeHeaders`).
-/
theorem CalleeEntryReady.headerContractWarmShapedHeadersCallRefines_linked
    (ready : input.CalleeEntryReady) (body : input.CalleeBody) (inline : input.inlineClosure = true)
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {signature : ShapeSignature}
    (moduleChecked : checkModule [input.declaration] signature = true)
    (primResults : ∀ name ∈ Source.primNames, signature.result name = none)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (staticChecked : input.staticTableCheck pointers = true)
    (cellsChecked : input.onceCellsCheck cells = true)
    (staticResults : ∀ entry ∈ pointers, signature.result entry.1 = none)
    (cellResults : ∀ entry ∈ cells, signature.result entry.1 = none)
    (table : BodyModule input.program
      (input.contractTableFunctions links selection intIds pointers cells))
    (tableStatics : table.statics = pointers) (tableCells : table.cells = cells)
    {excluded : List Name} {checked : List (Decl .impure)} {witness : ShapedWitness}
    (validated : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      BodyModule.validateCountedShapedAtWith checkObjectCasesHeaders false
          (ContractLine.checkCounted excluded checked)
          (BodyProfile.headerContract input inline (GlobalInfo.ofDecls [input.declaration]) entry
            entryHeap)
          table (some (input.headerContractObjectTagLayer inline entry entryHeap))
          (signature.locals input.declaration.name) [input.declaration]
          (ready.callee body input.program (headerContractRuntime input.program entry entryHeap))
          witness input.code = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    HeaderContractWarmShapedCallRefines
      (fun entry entryHeap allocation state memory =>
        MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
          OtherHeaders allocation.embedding state.heap memory)
      input.program (signature.locals input.declaration.name) input.directContext pointers cells
      value input.function input.declaration input.code :=
  ready.headerContractWarmShapedCallRefines_of body inline moduleChecked primResults staticChecked
    cellsChecked staticResults cellResults table tableStatics tableCells
    checkObjectCasesHeaders_sound
    (fun entry entryHeap =>
      ((MpzGhost.withWord_framed entry entryHeap).keeps _ entry).and (OtherHeaders.tieKeeps _))
    (fun entry entryHeap =>
      KeepsIncrementZero.and ((MpzGhost.withWord_framed entry entryHeap).keepsIncrementZero entry)
        OtherHeaders.keepsIncrementZero)
    (fun entry entryHeap =>
      KeepsReplaceStore.and ((MpzGhost.withWord_framed entry entryHeap).keepsReplaceStore entry)
        OtherHeaders.keepsReplaceStore)
    (fun entry entryHeap =>
      KeepsPreserveTarget.and
        ((MpzGhost.withWord_framed entry entryHeap).keepsPreserveTarget entry)
        OtherHeaders.keepsPreserveTarget)
    (fun entry entryHeap =>
      KeepsLetAssign.and ((MpzGhost.withWord_framed entry entryHeap).keepsLetAssign entry)
        OtherHeaders.keepsLetAssign)
    (fun entry entryHeap =>
      ready.countedPrimitivesRefineAt_of links linked
        ((DataRuntimeIncludes.dataRuntime dispatcherBase input.program
          Program.GeneratedMainInlineHeader.identifiers.projection).isScalar.lift _)
        (ContractLayer.includes_extend _ _) sliced
        (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
        (intIds := intIds) (headroom := 0)
        (good := fun allocation state memory =>
          MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory ∧
            OtherHeaders allocation.embedding state.heap memory)
        (fun _ _ _ _ _ relation both preserved =>
          (MpzTied.of_preservesExistingBlocks (MpzGhost.withWord_framed entry entryHeap) relation
            both.1 (BlockAllocation.Extends.refl _) preserved).2)
        fun _ _ _ _ _ _ both relation extension preserved =>
          ⟨((MpzGhost.withWord_framed entry entryHeap).keeps _ entry).preserve both.1 relation
              extension preserved,
            OtherHeaders.keepsPreserveTarget relation extension preserved both.2⟩)
    (fun _ _ => fun slice claim shape =>
      .of_shapeHeaders slice (fun _ _ _ held => held.2) claim shape)
    validated value valueTyped

end Input

end Closing

end CertiLean.EndToEnd

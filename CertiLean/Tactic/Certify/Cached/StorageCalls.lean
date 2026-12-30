/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.Cells
public import CertiLean.Tactic.Certify.Route.Claim

/-! # Preserving readable strings through every call of a module initializer -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header

/-- A function map whose primitive calls keep the bytes of every string.
No closure application or construction is needed for these initializers. -/
structure ReadableFunctions (need : RouteConfig) (externs : Bool) (program : CheckedProgram)
    (base : MpzGhost → Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (functions : Name → Option Clight.Function) : Prop where
  outside : externs = true → ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, functions name = none
  refines : ∀ (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap),
    CallsRefineAt (WithCounts 0 (RouteTie need noCode True
      (MpzGhost.withMalloc entry heap).headed entry)) program
      (base (MpzGhost.withMalloc entry heap).headed) projectionIds P functions Source.Model.prims.call

section TableClaims

-- Keep the selected program, member table and declaration together at
-- both the concrete runtime and its universally quantified header.
variable (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure)

/-- Refine the entire module with string bytes retained also for a later consumer. -/
def ReadableTables (externs : Source.Model.Externs := .none) (smallTags : Bool := false) : Prop :=
  RouteWarmModuleCallRefinesAt noCode (GlobalInfo.ofDecls P) need base
    ((Source.Model.routePrims externs smallTags).withWarmCells
      (Closing.tablesStored pointers cells value))
    (Closing.TablesWarm members program.input pointers cells value) program projectionIds P function
    declaration code True

/-- The initializer refinement at every runtime admitting the recorded extern calls. -/
def HeaderReadableTables (externs : Source.Model.Externs := .none) (smallTags : Bool := false)
    (asked : List Contract.Entry := []) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    ReadableTables need base program
      Program.GeneratedMainInlineHeader.identifiers.projection members pointers cells value P function
      declaration code externs smallTags

end TableClaims

namespace Closing.Input

variable {fieldReads : CertiLean.Runtime.DeleteReads} {input : Input}

/-- Use the ordinary selected targets with the read invariant at every arithmetic call. -/
theorem CalleeEntryReady.readableFunctions (ready : input.CalleeEntryReady) {members : List Input}
    (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {natSelected : List NatArithClight.Kind}
    (natSliced : ∀ kind ∈ natSelected, NatArithRun.Slice input.program kind)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind)
    (contracts : ∀ ghost, ContractLayer.IncludesOf
      (selectedContracts selection intSelected natSelected arithSelected) (base ghost) ghost)
    {need : RouteConfig} {gives : Source.Model.ForeignAnswers} {externs : Bool}
    {excluded : List Name}
    (tables : externs = true → ExternsUnit gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    ReadableFunctions need externs input.program base projectionIds (members.map Input.declaration)
      (input.contractModuleTableFunctionsNatInt members links selection intSelected intIds
        natSelected arithSelected pointers cells) := by
  have ordinary := ready.routeFunctions (projectionIds := projectionIds)
    links linked isScalar sliced intSliced natSliced arithSliced contracts tables notExtern
    pointers cells
  refine ⟨ordinary.outside, ?_⟩
  rw [contractModuleTableFunctionsNatInt_eq]
  intro entry heap name arguments state finalState result typed function found
  exact ready.selectedPrimitivesRefineAt links linked (isScalar _) sliced intSliced natSliced
    arithSliced notExtern (contracts _) (RouteTie.tableKeeps (MpzGhost.withMalloc_framed entry heap))
    name arguments state finalState result typed function (eq_some_of_withoutTables found)

/-- Every path through an initializer body keeps the scalar fields selected by
the certificate, the arrays and every string, whether or not a call reads it. -/
theorem readableTablesWith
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
      ReadableFunctions need externs.on input.program base projectionIds (members.map Input.declaration)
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
    ReadableTables need base input.program projectionIds members pointers cells
      value (members.map Input.declaration) function declaration code externs smallTags := by
  let stored := tablesStored pointers cells value
  have free : ∀ name, (stored name).isSome = true → functions name = none :=
    fun _ found => have ⟨_, has⟩ := Option.isSome_iff_exists.mp found
      of_tablesUnmapped unmapped has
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
    | some _ => exact absurd (found.symm.trans (free name (by rw [read]; rfl))) nofun
  have prims : ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
      functions name = some function →
        ((Source.Model.routePrims externs smallTags).withWarmCells stored).call name arguments state
            finalState result →
          Source.Model.prims.call name arguments state finalState result := by
    intro name arguments state finalState result function found call
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (other found)] at call
    cases externs with
    | none => exact call
    | tables =>
      exact CertiLean.Runtime.Primitives.call_of_notMem_tableNames
        (fun listed => nomatch found.symm.trans (map.outside rfl _ listed)) call
  refine RouteBodyReady.moduleCallRunOnFor (fun n d => directEntry n d = true)
    (@directEntry_wide) (gives := externs.gives)
    (certified := input.programCertificate)
    (RouteTie.step (projectionIds := projectionIds) framed.headed)
    (fun on _ _ _ held => held.releasedTie on) (fun _ _ _ _ held => held.mpzHeaders)
    (fun on _ _ _ held => held.others on) (fun on _ _ _ held => held.scalarHeap on) rfl
    (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
    (primitives :=
      (Source.Model.primsAt smallTags).withWarmCells stored)
    value (tablesWarm_transport members _ pointers cells value) (tablesWarm_mono members _ pointers cells value)
    valueTyped (fun _ _ _ h => h.2) (joins := joinsOf) (closures := false) (checked := checked) ?_
    (fun on => absurd on Bool.false_ne_true)
    (joinEntries.ready entries recorded)
    inPlace declarationsNotExtern undeclared
    (calls := ((Source.Model.routePrims externs smallTags).withWarmCells stored).call)
    (fun _ _ _ _ _ call => withTables_of_withWarmCells call)
    (((Source.Model.routePrims_keepsInPlace externs smallTags).withWarmCells stored).withPartialApply _) prims
    (fun name _ _ _ _ _ found call =>
      (CertiLean.Runtime.Primitives.withWarmCells_call_other
        (primitives := Source.Model.primsAt smallTags) (other found)).symm ▸ prims found call)
    (map.refines entry entryHeap)
    (fun R closedR directContext caller sameTable => by
      cases externs with
      | none => exact TablesRefineAt.of_closedCall (fun _ _ _ _ _ call => call) closedR
      | tables =>
        exact RouteTie.tablesRefineAtFor framed (fun _ => trivial) (sameTable ▸ (tables rfl).defined)
          (isScalar _)
          (((tables rfl).arrays _).mono fun _ found => List.mem_append_left _ found)
          (((tables rfl).arrays _).mono fun _ found => List.mem_append_right _ found)
          ((tables rfl).contracts _)
          (fun _ _ _ _ _ call => withTables_of_withWarmCells call) closedR)
    (fun entry found _ _ _ _ call =>
      CertiLean.Runtime.Primitives.withWarmCells_call_eq (tablesStored_of_static found) call)
    (fun entry found _ _ _ _ call =>
      CertiLean.Runtime.Primitives.withWarmCells_call_eq (tablesStored_of_cell found) call)
    member isCode mapped arguments state entryState result bodyState typed bound execution
  intro d found
  obtain ⟨callee, same, context, lookup, ⟨holder, mem, ctx⟩, statics, filled, body⟩ :=
    callees entry entryHeap d found
  refine ⟨callee, same, context, lookup, fun _ _ _ h => ?_, body.map
    (fun _ node => CalleeBodyReadyWith.withWarmCells
      (stored := stored) (fun name info cName isStored required => ?_) free node) rfl⟩
  · rw [ctx]
    exact h.1 holder mem
  · rcases exists_mem_of_tablesStored isStored with ⟨p, inside, rfl⟩ | ⟨c, inside, rfl⟩
    · exact statics p inside info cName required
    · exact filled c inside info cName required

open scoped CertiLean.Runtime.InPlaceAt

/-- Bodies using the ordinary setter and delete check. -/
theorem readableTables : in_place_type% readableTablesWith :=
  @readableTablesWith false

/-- Bodies using the field-sensitive check. -/
theorem readableTablesFields : type_of% (@readableTablesWith true) :=
  @readableTablesWith true

end Closing.Input

end CertiLean.EndToEnd

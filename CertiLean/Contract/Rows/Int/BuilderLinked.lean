/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Closing.WarmEntries
public import CertiLean.Contract.Concrete.Heap.IntBuilderRun
public import CertiLean.Contract.Rows.Int.ArithDropsTables

/-!
# Calling an `Int` builder of a helper module

`IntBuilderCallRefines input members base projectionIds cells` is the refinement of a root
`input` over a helper module `members`, used for a root that calls an `Int` builder of `members`.
It takes every typed value of the once
`cells` and every terminating source run of the root. The run starts from a well-formed, unshared
input image, and its calls are closed over the members and the warm cells. Each such run must be
matched by a `ClightCallRunAtWarm` of the generated function, at the `Int` arithmetic runtime with
the ghost `MpzGhost.withMalloc`, in caller memory where the tables are warm (`TablesWarm`).

`Closing.Input.LineCalleeReady.intBuilderCallRefines` proves it for a `LineCalleeReady` root under
these premises.

* The root's body has the shape of an `IntBuilder.Site` whose call is `builder args`, for a
  `builder` of `members`, and passes `sourceCheck` and `targetCheck`.
* The members pass the checks of the table route: `checkCountedWith`, `warmBigLetsModule` and the
  generated callees. Their names are distinct, are not primitives and differ from the cell names.
* There are no pointer statics, and the cells pass `onceCellsCheck`.
* The extern links are `Header.ExternLink`s, the base runtime includes `IsScalarRuntimeLayer`,
  and the selected runtime slices are in the program.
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
open CertiLean.Tactic.Header


/-- Calling an arithmetic builder from an unshared input image. The outer
caller is not a recursive member of the helper table. -/
def IntBuilderCallRefines (input : Closing.Input) (members : List Closing.Input)
    (base : Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) : Prop :=
  ∀ value : Name → SourceValue, (∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) →
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) (image : HeapImage),
    image.WellFormed → Source.Ownership.Invariant.ImageUnshared image [] →
  ∀ arguments entryState result bodyState,
    ParametersTyped input.declaration.params.toList arguments →
    let p := (Source.Model.prims.withWarmCells
      (Closing.tablesStored [] cells value)).closeCalls (members.map Closing.Input.declaration)
    bindParams (CertiLean.Runtime.model p) input.declaration.params.toList arguments
      (Source.Model.enter image.source) = some entryState →
    Exec (CertiLean.Runtime.model p) .empty entryState input.code (.returned result bodyState) →
    ClightCallRunAtWarm (WithCounts 0 (MpzTied (MpzGhost.withMalloc entry entryHeap).headed entry))
      (Closing.TablesWarm members input.program.input [] cells value)
      input.program (ContractLayer.extend
        (IntArithRun.extend base (MpzGhost.withMalloc entry entryHeap).headed)
        (MpzGhost.withMalloc entry entryHeap).headed) projectionIds input.function
      (GeneratedValueType · input.declaration.type)
      (nonvoidEntries input.declaration.params.toList arguments) image.source
      (Source.Model.leave image.source bodyState) result

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

/-- Instantiate the checked caller with the arithmetic table of the helper
module. Only the helpers participate in the recursive proof. -/
theorem LineCalleeReady.intBuilderCallRefines
    (ready : input.LineCalleeReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {base : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes base) {selection : ContractSelection}
    (sliced : selection.Slices input.program)
    {intSelected : Bool} {intIds : NatToIntClight.Identifiers}
    (intSliced : intSelected = true → Contract.IntOfNat.Slice input.program intIds)
    {arithSelected : List IntArithClight.Kind}
    (arithSliced : ∀ kind ∈ arithSelected, IntArithRun.SliceCore input.program kind) {drops : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ pointer ∈ pointers, d.name ≠ pointer.1) ∧ ∀ cellEntry ∈ cells, d.name ≠ cellEntry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend
                (IntArithRun.extend base
                  (MpzGhost.withMalloc entry entryHeap).headed)
                (MpzGhost.withMalloc entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleTableFunctionsInt members links selection intSelected intIds
                  arithSelected pointers cells d.name = some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend
                  (IntArithRun.extend base
                    (MpzGhost.withMalloc entry entryHeap).headed)
                  (MpzGhost.withMalloc entry entryHeap).headed) projectionIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleTableFunctionsInt members links selection intSelected intIds
                  arithSelected pointers cells)
                callee true pointers cells false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (bigLets :
      warmBigLetsModule (members.map Input.declaration)
        (pointers.map (·.1) ++ cells.map (·.1)) = true)
    (empty : pointers = [])
    (cellCheck : input.onceCellsCheck cells = true)
    (unique : ((members.map Input.declaration).map (·.name)).Nodup)
    (builder : Decl .impure) (mem : builder ∈ members.map Input.declaration)
    (m : Code .impure) (isCode : builder.value = .code m)
    (s : IntBuilder.Site) (args : Array (Arg .impure))
    (shape : input.code = s.code)
    (callEq : s.call.value = .fap builder.name args)
    (parsed : Retaining.split? s.call.fvarId s.body = some (s.fields, s.rest))
    (source : s.sourceCheck (members.map Input.declaration) (cells.map (·.1))
      input.declaration.params.toList builder m = true)
    (module : BodyModule input.program
      (input.contractModuleTableFunctionsInt members links selection intSelected intIds
        arithSelected pointers cells))
    (statics : module.statics = pointers) (same : module.cells = cells)
    (indices : Name → Nat) (index : Nat) (w : BodyWitness)
    (profile : ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
      BodyProfile input.program
        (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withMalloc entry entryHeap).headed)
          (MpzGhost.withMalloc entry entryHeap).headed) projectionIds input.header
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls (members.map Input.declaration))))
    (target : ∀ entry entryHeap,
      s.targetCheck (profile entry entryHeap) module (members.map Input.declaration)
        (ready.callee input.program
          (ContractLayer.extend (IntArithRun.extend base (MpzGhost.withMalloc entry entryHeap).headed)
            (MpzGhost.withMalloc entry entryHeap).headed)) indices index w = true) :
    IntBuilderCallRefines input members base projectionIds cells := by
  subst pointers
  intro value valueTyped entry entryHeap image wf unshared args' initial result final typed p bound run
  let P := members.map Input.declaration
  let ghost := MpzGhost.withMalloc entry entryHeap
  let runtime := ContractLayer.extend (IntArithRun.extend base ghost.headed) ghost.headed
  let functions := input.contractModuleTableFunctionsInt members links selection intSelected intIds
    arithSelected [] cells
  let stored := tablesStored [] cells value
  have outside : ∀ d ∈ P, d.name ∉ Source.primNames := fun _ found => by
    obtain ⟨m, member, rfl⟩ := List.mem_map.mp found
    exact notExtern m member
  have storedCell : ∀ name, (stored name).isSome = true → ∃ c ∈ cells, c.1 = name := by
    intro name found
    rcases exists_mem_of_tablesStored found with
      ⟨_, mem, _⟩ | ⟨c, mem, rfl⟩
    · cases mem
    · exact ⟨c, mem, rfl⟩
  have unmapped : ∀ name, (stored name).isSome = true → functions name = none := by
    intro name found
    obtain ⟨c, mem, rfl⟩ := storedCell name found
    have named : (cells.any fun other => other.1 == c.1) = true :=
      List.any_eq_true.mpr ⟨c, mem, beq_self_eq_true c.1⟩
    simp [functions, contractModuleTableFunctionsInt, contractModuleCellFunctionsInt, named]
  have length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length := fun d mem _ mapped => by
    obtain ⟨callee, rfl, _, functionLookup, _⟩ := callees entry entryHeap d mem
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  have framed := (MpzGhost.withMalloc_framed entry entryHeap).headed
  refine IntBuilder.Site.callRun (certified := input.programCertificate)
    (callee := ready.callee input.program runtime) (ghost := ghost)
    (framed.dropsKeeps projectionIds entry) (framed.keepsLetAssign entry)
    (fun tied => tied.2) rfl rfl shape callEq parsed mem unique isCode source (target entry entryHeap)
    (fun d mem body eq => ContractLine.checkCountedWith_delFree (lines d mem body eq))
    (stored := stored) (fun n h => List.mem_map.mpr (storedCell n h)) ?_ unmapped
    (tablesWarm_transport members _ [] cells value) (tablesWarm_mono members _ [] cells value)
    (value := value) ?_ ?_ ?_ ?_ ?_ length ?_ wf unshared typed bound run
  · intro name info cName found required
    obtain ⟨c, mem, rfl⟩ := storedCell name found
    exact (of_onceCellsCheck cellCheck).2 c mem info cName required
  · rw [statics]
    exact fun _ _ _ _ => StaticValues.placed_nil _ _ _ _ _
  · rw [statics]
    simp
  · rw [same]
    exact valueTyped
  · rw [same]
    exact fun _ _ _ holds => holds.2
  · rw [same]
    intro c mem args s t v call
    exact closedCall_read
      (primitives := (Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P))
      (fun primitive => CertiLean.Runtime.Primitives.withWarmCells_call_eq
        (tablesStored_of_cell mem) primitive)
      (fun d member => (undeclared d member).2 c mem) call
  · have prims := ready.toCalleeEntryReady.countedIntArithPrimitivesRefineAt
      links linked (projectionIds := projectionIds) isScalar sliced intSliced arithSliced notExtern
      (route := MpzGhost.mallocHeaded_route entry entryHeap)
    refine countedWarmEntries (p := Source.Model.prims.withWarmCells stored)
      (base := IntArithRun.extend base) (ghostOf := MpzGhost.withMalloc)
      (entry := entry) (entryHeap := entryHeap) ?_ ?_
    · intro d member body isCode function mapped
      exact ready.toCalleeEntryReady.countedDropsIntArithTablesModuleCallRefines_linked
        links linked isScalar sliced intSliced arithSliced undeclared callees notExtern
        lines bigLets value valueTyped member isCode mapped
    · refine CallsRefineWith.withWarmCells ?_
        (fun name _ found => unmapped name (Option.isSome_iff_exists.mpr ⟨_, found⟩))
      apply CallsRefineWith.imp (CallsRefineOn.entries (pre := countedBigArguments P)
        (primsCall_outside outside)
        (CallsRefineAt.on (functions := functions) (fun n args s t v typed fn found =>
          prims n args s t v typed fn (by
            simp only [functions, contractModuleTableFunctionsInt, List.any_nil,
              Bool.false_eq_true, ↓reduceIte, contractModuleCellFunctionsInt] at found
            split at found
            · contradiction
            · exact found))))
      intro n fn pred args s t v ran held
      exact (ran held).imp fun _ run =>
        fun reserved allocation memory argumentValues caller callerLocals callerTemps
          continuation temporary relation holds reservedValid _ related casted =>
          run reserved allocation memory argumentValues caller callerLocals callerTemps
            continuation temporary relation holds reservedValid related casted

end Closing.Input
end CertiLean.EndToEnd

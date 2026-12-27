/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Tactic.Certify.Nat.Closing

/-!
# Closing a module under one runtime table

A family supplies its source calls, a world invariant and a call simulation for those calls.
The body simulation, closure of recursive calls and specialization to a single declaration
are shared by the scalar-array and number tables.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (RuntimeTable)

/-- Every call in a relation contained in the closed calls of this table refines at `good`, when its C
function is one of `definitions`. The default is every definition of the program.
The caller and emitter context may vary across the declarations of the module. -/
def TableCallsAt (kind : RuntimeTable)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives)
    (definitions : List (Clight.Ident × Clight.GlobDef) := program.input.definitions) : Prop :=
  ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
    (∀ name arguments state finalState result, R name arguments state finalState result →
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        (primitives.withTable kind.table).call Source.Model.enter
        Source.Model.leave name arguments state finalState result) →
    ∀ directContext caller,
      TableCallsRefineAt kind.table good program runtime projectionIds P
        primitives directContext caller R (definitions := definitions)

section Module

variable
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}

/-- A body can use the selected table at any preserved world invariant. Calls in the
three other layers are excluded by disjointness of the table names. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ReadyCallee.bodiesRefineAt_withTable
    (kind : RuntimeTable)
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    {heap : Bool}
    (lines : ∀ d ∈ P, ∀ code, d.value = .code code →
      ScalarLine.check heap excluded checked code = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (boxes : LocatedRecursiveWith.KeepsBox projectionIds good heap)
    (unmapped : ∀ op : kind.Op, functions (kind.table.name op) = none)
    (calls : TableCallsAt kind good program runtime projectionIds P primitives) :
    BodiesRefineAtEntries good program runtime projectionIds P
      (primitives.withTable kind.table) functions := by
  have bindParams_eq := Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
    (primitives.withTable kind.table).call
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState typed bound execution
  have closedAt :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable kind.table).call Source.Model.enter
          Source.Model.leave name arguments state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d member code value _ _ _ _ _ bound =>
        body d member code value _ _ _ _ _ ((bindParams_eq _ _ _).symm.trans bound)
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, ready⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have bound' := (bindParams_eq _ _ _).symm.trans bound
  have boundHeap : boundState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound').1
  exact
    ClightCallRunAt.of_locatedRecursive callee (primitives := { primitives with call := R })
      (fun _ _ _ _ _ _ _ _ =>
        CalleeBodyReadyWith.framedLocatedRecursive_withinTable kind checkedProgramInput
          baseContext_eq
          (fun _ _ _ _ _ called =>
            Source.closedCall_of_le
              (fun _ _ _ _ _ extended =>
                Or.elim extended (fun prim => Or.inl (Or.inl (Or.inl (Or.inl prim)))) Or.inr)
              (closedAt _ _ _ _ _ called))
          keeps boxes (within := fun _ _ _ => True) refined.and_true
          (checked := checked)
          (entries.imp fun _ _ _ _ _ _ _ ran _ =>
            ran.imp fun _ run => run.of_good (fun _ _ _ holds => holds.1)
              fun _ _ _ holds => ⟨holds, trivial⟩)
          (TableCallsRefineAt.of_closedCall (T := Source.Model.ArrayOp.table)
            (fun op _ _ _ _ extended =>
              Source.Model.CallTable.call_of_withTable (T := kind.table)
                (fun op' same => (kind.name_outside op').2.1
                  (same ▸
                    List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op)))
                extended)
            closedAt)
          (TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
            (fun op _ _ _ _ extended =>
              Source.Model.CallTable.call_of_withTable (T := kind.table)
                (fun op' same => (kind.name_outside op').2.2.1
                  (same ▸
                    List.mem_map_of_mem (Source.Model.NatCallOp.mem_all op)))
                extended)
            closedAt)
          (TableCallsRefineAt.of_closedCall (T := Source.Model.ExactOp.table)
            (fun op _ _ _ _ extended =>
              Source.Model.CallTable.call_of_withTable (T := kind.table)
                (fun op' same => (kind.name_outside op').2.2.2.1 (by
                  rw [same]
                  cases op <;> simp [Source.Model.ExactOp.table]))
                extended)
            closedAt)
          (calls R closedAt _ _)
          (fun name _ _ _ _ _ found outside called =>
            Or.inl
              (Source.Model.CallTable.call_of_withTable (T := kind.table)
                (fun op same => by
                  subst name
                  rw [unmapped op] at found
                  cases found)
                (Source.prim_of_closedCall_outside outside (closedAt _ _ _ _ _ called))))
          ready (lines _ member _ callee.value) callee.returnTypesReady
          (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
          (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
          (fun _ cell => nomatch cell) (by intros; trivial) (by intros; trivial)
          (by intros; trivial))
      ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
        bound')
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound')
      (fun _ _ _ _ _ relation tied extension preserved =>
        keeps.heap (keeps.preserve tied relation extension preserved) boundHeap)
      execution fun _ _ tied => keeps.heap tied rfl

/-- Closing the calls of the module ties the mutually recursive declarations at any
world invariant kept by the calls of the chosen table. -/
theorem tableModuleCallRunAt (kind : RuntimeTable)
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty
          (ReadyCallee certified program runtime projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (calls : TableCallsAt kind good program runtime projectionIds P
      (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (unmapped : ∀ op, functions (kind.table.name op) = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ModelCallRefinesAt good program runtime projectionIds (Source.Model.prims.withTable kind.table)
      P function declaration code :=
  ModelCallRefinesAt.of_bodies
    (fun name _ _ _ _ call => by
      rcases call with prim | ⟨op, named, -⟩
      · exact notExtern name (Source.Model.Prim.mem_primNames prim)
      · exact named ▸ unmapped op)
    (ReadyCallee.bodiesRefineAt_withTable kind checkedProgramInput callees
      (fun d mem code eq => ScalarLine.of_checked (lines d mem code eq))
      keeps (.tagged keeps.preserve) unmapped calls)
    (fun d member _ mapped => (callees d member).elim fun ready =>
      (ready.entriesCallee checkedProgramInput).parameters_length mapped)
    member value mapped

/-- A successful lookup with distinct names identifies the very callee used in a run. -/
theorem familyDefines (kind : Source.Model.CallFamily) (callee : kind.Op → Clight.Fundef)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (externals : ∀ op,
      functionAt program.input.definitions
        (LP64ClightContext.sourceIdentifier (kind.symbol op)) = none ∨
      functionAt program.input.definitions
        (LP64ClightContext.sourceIdentifier (kind.symbol op)) = some (callee op))
    (op : kind.Op) (identifier : Clight.Ident) (fundef : Clight.Fundef)
    (identifier_eq : LP64ClightContext.context.identifier (kind.symbol op) = some identifier)
    (member : (identifier, .function fundef) ∈ program.input.definitions) :
    fundef = callee op := by
  obtain rfl := Option.some.inj identifier_eq.symm
  have found := functionAt_of_mem nodup member
  rcases externals op with absent | present
  · cases absent.symm.trans found
  · exact (Option.some.inj (present.symm.trans found)).symm

/-- The definition check for a deterministic runtime table. -/
theorem tableDefines (kind : RuntimeTable) (callee : kind.Op → Clight.Fundef)
    (nodup : (program.input.definitions.map Prod.fst).Nodup)
    (externals : ∀ op,
      functionAt program.input.definitions
        (LP64ClightContext.sourceIdentifier (kind.table.symbol op)) = none ∨
      functionAt program.input.definitions
        (LP64ClightContext.sourceIdentifier (kind.table.symbol op)) = some (callee op))
    (op : kind.Op) (identifier : Clight.Ident) (fundef : Clight.Fundef)
    (identifier_eq : LP64ClightContext.context.identifier (kind.table.symbol op) = some identifier)
    (member : (identifier, .function fundef) ∈ program.input.definitions) :
    fundef = callee op :=
  familyDefines (.fixed kind) callee nodup externals op identifier fundef identifier_eq member

/-- The dispatcher extended by just the contracts in `entries`. -/
abbrev tableRuntime (entries : List Contract.Entry) (program : CheckedProgram)
    (ghost : MpzGhost) (ids : ProjectionHeaderClight.Identifiers := dispatcherIds) :
    Runtime.Interface :=
  let data := DataRuntime dispatcherBase program ids
  externalUnion data (ContractLayer.Call entries ghost data)

/-- The module claim for a table at every ghost of the route. -/
def TableModuleRefines (kind : RuntimeTable) (entries : List Contract.Entry)
    (good : MpzGhost → BlockAllocation → BlockAllocation → CertiLean.Runtime.State →
      Memory.State → Prop) (program : CheckedProgram) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (ids : ProjectionHeaderClight.Identifiers := dispatcherIds) : Prop :=
  ∀ (ghost : MpzGhost) (entry : BlockAllocation), ghost.Route entry →
    ModelCallRefinesAt (good ghost entry) program (tableRuntime entries program ghost ids)
      ids (Source.Model.prims.withTable kind.table) P function declaration code

/-- The dispatcher with the selected contracts proves the module claim once each
table call refines at every ghost of the route. -/
theorem tableModuleCallRefines (kind : RuntimeTable) (entries : List Contract.Entry)
    (good : MpzGhost → BlockAllocation → BlockAllocation → CertiLean.Runtime.State →
      Memory.State → Prop)
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ ghost : MpzGhost, ∀ d ∈ P,
        Nonempty
          (ReadyCallee certified program (tableRuntime entries program ghost) dispatcherIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    (keeps : ∀ ghost entry, MpzGhost.Route ghost entry → TieKeeps dispatcherIds (good ghost entry))
    (calls : ∀ ghost entry, MpzGhost.Route ghost entry →
      TableCallsAt kind (good ghost entry) program (tableRuntime entries program ghost)
        dispatcherIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)))
    (notExtern : ∀ name ∈ Source.primNames, functions name = none)
    (unmapped : ∀ op, functions (kind.table.name op) = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    TableModuleRefines kind entries good program P function declaration code :=
  fun ghost entry route =>
    tableModuleCallRunAt kind checkedProgramInput (callees ghost) lines
      (keeps ghost entry route) (calls ghost entry route) notExtern unmapped member value mapped

end Module

/-- The dispatcher profile with the table's checked external calls enabled. -/
noncomputable def _root_.CertiLean.CompCert.V318.Concrete.Runtime.BodyProfile.tableCall
    (kind : RuntimeTable) (entries : List Contract.Entry)
    (program : CheckedProgram) (globals : GlobalInfo) (ghost : MpzGhost)
    (nodup : (program.input.definitions.map Prod.fst).Nodup) :
    BodyProfile program (tableRuntime entries program ghost) dispatcherIds Config.lp64Facts.header
      (Source.Model.prims.withPartialApply globals) :=
  { BodyProfile.contractOver program globals ((dataRuntimeIncludes_dispatcher program).lift _) with
    tableCalls := some ([.fixed kind], .all nodup) }

namespace Closing.Input

/-- A checked body and the call proof for its table give the module claim for one declaration.
The name check prevents the declaration from masking its own external contract. -/
theorem CalleeEntryReady.tableCallRefines (kind : RuntimeTable) (entries : List Contract.Entry)
    (good : MpzGhost → BlockAllocation → BlockAllocation → CertiLean.Runtime.State →
      Memory.State → Prop)
    {input : Input} (ready : input.CalleeEntryReady) (body : input.CalleeBody)
    (keeps : ∀ ghost entry, MpzGhost.Route ghost entry → TieKeeps dispatcherIds (good ghost entry))
    (calls : ∀ ghost entry, MpzGhost.Route ghost entry →
      TableCallsAt kind (good ghost entry) input.program (tableRuntime entries input.program ghost)
        dispatcherIds [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration])))
    (outside : input.declaration.name ∉ kind.all.map kind.table.name)
    (bodyReady :
      ∀ ghost : MpzGhost,
        CalleeBodyReady input.programCertificate input.program
          (tableRuntime entries input.program ghost) dispatcherIds [input.declaration]
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
          input.functions
          (ready.callee body input.program (tableRuntime entries input.program ghost)) input.code)
    {excluded : List Name}
    (line : ContractLine.check excluded [input.declaration] input.code = true) :
    TableModuleRefines kind entries good input.program [input.declaration] input.function
      input.declaration input.code := by
  have own : input.functions input.declaration.name = some input.function := ite_eq_left rfl
  exact tableModuleCallRefines kind entries good (certified := input.programCertificate) rfl
    (fun ghost d member => by
      rw [List.mem_singleton] at member
      subst member
      exact ⟨⟨ready.callee body input.program _, rfl, rfl, own, bodyReady ghost⟩⟩)
    (fun d member code value => by
      rw [List.mem_singleton] at member
      subst member
      cases value.symm.trans ready.value
      exact line)
    keeps calls
    (fun name modeled =>
      ite_eq_right fun same : name = input.declaration.name => ready.notExtern (same ▸ modeled))
    (fun op => ite_eq_right fun same : kind.table.name op = input.declaration.name =>
      outside (same ▸ List.mem_map_of_mem (kind.mem_all op)))
    (List.mem_singleton_self _) ready.value own

end Closing.Input

end CertiLean.EndToEnd

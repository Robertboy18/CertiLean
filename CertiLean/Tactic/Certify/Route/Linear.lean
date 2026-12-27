/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Counted.Index
public import CertiLean.Tactic.Certify.Route.Claim

/-! # A counted module that writes array marks

The ordinary route's read invariant requires an unmarked array. A module
whose only table calls are marks may instead track the carrier through
writes. The kernel checks the complete list of C functions of the tables,
their prototypes and the separation of the ordinary function map. The
body uses the normal language of calls, with no name excluded.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Source.Model (ArrayOp NatCallOp ExactOp CallFamily)
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ArrayLinearCall
open CertiLean.Tactic.Header

/-- The checked list of table functions contains no other operation. -/
def linearOnly (present : List TableKey) : Bool :=
  present.all fun key => key == ⟨.fixed .arrayMarks, 1⟩

/-- The calls of the tables refine at the tie with the array carrier. A
call of any other table would have a C function in the checked list. -/
theorem linearTables {gives : Source.Model.ForeignAnswers} {need : RouteConfig}
    {code : Name → Value} {ghost : MpzGhost} {entry : BlockAllocation}
    (framed : ghost.Framed) (drops : need.drops = true) (arrays : need.arrays = false)
    {program : CheckedProgram} {present : List TableKey}
    (functions : TableFunctions program present) (alone : linearOnly present = true)
    (nodup : (program.input.definitions.map Prod.fst).Nodup) (defined : Externals program)
    {runtime : Runtime.Interface} (contracts : ContractLayer.IncludesOf Contract.ArrayLinear.entries runtime ghost)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTables gives).call Source.Model.enter Source.Model.leave
          name arguments state finalState result) :
    TablesRefineAt gives (WithCounts 0 (Tie need code (RouteStrings program) ghost entry)) program
      runtime projectionIds P primitives directContext caller R [] := by
  have absent (table : TableName) (ne : table ≠ .fixed .arrayMarks) :
      definesAny table.symbols program = false := by
    apply functions.absent
    exact List.all_eq_true.mpr fun key member => by
      have same : key = ⟨.fixed .arrayMarks, 1⟩ := eq_of_beq (List.all_eq_true.mp alone key member)
      simp [same, Ne.symm ne]
  refine TablesRefineAt.of_alone (definitions := program.input.definitions)
    (fun _ call _ => call.member) (fun _ _ _ _ _ h => h) closed ?_ ?_ ?_ ?_
  · exact fun _ _ => .of_undefined fun op _ _ named =>
      not_mem_of_definesAny (absent .array nofun)
        (List.mem_map_of_mem (ArrayOp.mem_all op)) named
  · exact fun _ _ => TableCallsRefineAt.of_undefined fun op _ _ named =>
      not_mem_of_definesAny (absent .nat nofun)
        (List.mem_map_of_mem (NatCallOp.mem_all op)) named
  · exact fun _ _ => .of_undefined fun op _ _ named =>
      not_mem_of_definesAny (absent .exact nofun)
        (by change ExactOp.symbol op ∈ ExactOp.all.map ExactOp.symbol; cases op <;> decide) named
  intro kind R closed
  cases kind with
  | foreign row =>
    exact .of_undefined fun _ _ _ named =>
      not_mem_of_definesAny (absent .foreign nofun)
        (List.mem_map_of_mem (f := fun row : Source.Model.ForeignCall => row.symbol) row.2) named
  | fixed kind =>
    by_cases linear : kind = .arrayMarks
    · subst kind
      intro decl call op named symbol outside stuck checked member
      refine TableCallsRefineAt.of_runs (T := Source.Model.ArrayHeaderOp.table)
        (q := primitives) callee parameters
        (fun op => by cases op <;> exact ⟨_, _, rfl⟩) ?_ (fun _ _ _ _ _ => id)
        (tableDefines .arrayMarks callee nodup defined) closed ?_
        call op named symbol outside stuck checked.1 member
      · intro op _ _ _ _ step _
        rw [(Source.Model.ArrayHeaderOp.Step.result (op := op) step).1]
      · intro op identifier fundef atName presentC _ _ _ _ _ mark typed
        cases op with
        | linear =>
          exact ((ArrayLinearCall.refines framed drops arrays mark).externalCallRunAt
            contracts (.head _) typed).fundefCallRunAt _ _
        | propagate =>
          have eq : identifier = LP64ClightContext.sourceIdentifier
              Source.Model.ArrayHeaderOp.propagate.symbol := Option.some.inj atName.symm
          subst identifier
          have mem := functions (key := ⟨.fixed .arrayMarks, 0⟩)
            (symbol := Source.Model.ArrayHeaderOp.propagate.symbol) rfl presentC
          exact absurd (List.all_eq_true.mp alone _ mem) (by decide)
    · exact .of_undefined fun op _ _ named =>
        not_mem_of_definesAny (absent (.fixed kind) (fun h => linear (TableName.fixed.inj h)))
          (List.mem_map_of_mem (kind.mem_all op)) named

/-- The map used by ordinary direct calls has no primitive or table name.
All external calls in this route go through the checked table rules. -/
def separateLinearMap (functions : Name → Option Clight.Function) : Bool :=
  (Source.primNames ++ CertiLean.Runtime.Primitives.tableNames).all fun n => (functions n).isNone

/-- The module map contains only member names. Their ordinary entry
checks and one indexed lookup per member exclude all reserved names. -/
theorem separateLinearMap_of_members {members : List Closing.Input}
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (none : Closing.Input.declaresTable members = false) :
    separateLinearMap (Closing.moduleFunctions members) = true := by
  apply List.all_eq_true.mpr
  intro name listed
  apply Option.isNone_iff_eq_none.mpr
  rcases List.mem_append.mp listed with primitive | table
  · exact Closing.moduleFunctions_eq_none_of_mem_primNames notExtern primitive
  · apply Closing.moduleFunctions_eq_none
    intro member found same
    exact Closing.Input.notMem_tableNames_of_declaresTable none found (same ▸ table)

/-- The counted claim with the carrier of each counted array. The source
model still has every table. In particular a mark is possible only on
a single-threaded array of count one at the instant of the call. -/
def LinearModuleCallRefinesOver (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs : Source.Model.Externs := .none) (smallTags : Bool := false) : Prop :=
  let model := CertiLean.Runtime.model ((Source.Model.routePrims externs smallTags).closeCalls P)
  ∀ (codes : Name → Value) (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap)
      args state initial result final,
    ParametersTyped declaration.params.toList args →
    bindParams model declaration.params.toList args (Source.Model.enter state) = some initial →
    Exec model .empty initial code (.returned result final) →
    let ghost := (MpzGhost.withMalloc entry heap).headed
    ClightCallRunAt (WithCounts 0 (Tie need codes (RouteStrings program) ghost entry))
      program (base ghost) projectionIds function (GeneratedValueType · declaration.type)
      (nonvoidEntries declaration.params.toList args) state (Source.Model.leave state final) result

/-- The closing claim at the checked header, for every base runtime. -/
def HeaderLinearModuleCallRefines (need : RouteConfig) (program : CheckedProgram)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) (externs : Source.Model.Externs := .none) (smallTags : Bool := false)
    (asked : List Contract.Entry := []) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    LinearModuleCallRefinesOver need base program
      Program.GeneratedMainInlineHeader.identifiers.projection P function declaration code externs
      smallTags

namespace Closing.Input

variable {input : Input}

/-- Every terminating source run of a checked member has the target run
with the updated headers. The kernel checks the ordinary in-place criterion
and the complete set of table functions independently of the body search. -/
theorem linearModuleCallRefinesOver
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {need : RouteConfig}
    {gives : Source.Model.ForeignAnswers} {smallTags : Bool} {fieldReads : Bool}
    (drops : need.drops = true) (arrays : need.arrays = false)
    {present : List TableKey} (functionsAt : TableFunctions input.program present)
    (alone : linearOnly present = true)
    (defined : Externals input.program)
    (contracts : ∀ ghost, ContractLayer.IncludesOf Contract.ArrayLinear.entries (base ghost) ghost)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    (inPlace : CertiLean.Runtime.declsInPlaceWith fieldReads (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (separate : separateLinearMap functions = true)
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
              [] checked JoinEnv.empty callee.code)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    LinearModuleCallRefinesOver need base input.program projectionIds
      (members.map Input.declaration) function declaration code (.tables gives) smallTags := by
  dsimp only [LinearModuleCallRefinesOver]
  intro codes entry entryHeap arguments state entryState result bodyState typed bound execution
    reserved allocation memory argumentValues caller callerLocals callerTemps continuation temporary
    relation holds reservedValid related casted
  have framed := MpzGhost.withMalloc_framed entry entryHeap
  have declarationsNotExtern :
      ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := fun _ found => by
    obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp found
    exact notExtern other otherMem
  have names : ((members.map Input.declaration).map (·.name)).Nodup := by
    rw [List.map_map]
    exact nodups
  have absent : ∀ name ∈ Source.primNames ++ CertiLean.Runtime.Primitives.tableNames,
      functions name = none :=
    fun name listed => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp separate name listed)
  have prims : ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
      functions name = some function →
        (Source.Model.routePrims (.tables gives) smallTags).call name arguments state finalState
          result → Source.Model.prims.call name arguments state finalState result := by
    intro name _ _ _ _ _ found call
    exact CertiLean.Runtime.Primitives.call_of_notMem_tableNames
      (fun listed => nomatch found.symm.trans (absent _ (List.mem_append_right _ listed))) call
  refine RouteBodyReady.moduleCallRunOnFor (fun n d => directEntry n d = true)
    (@directEntry_wide) (gives := gives)
    (certified := input.programCertificate) (codes := codes)
    (good := Tie need codes (RouteStrings input.program)
      (MpzGhost.withMalloc entry entryHeap).headed entry)
    (ArrayLinearCall.step (ids := projectionIds) framed.headed)
    (fun on _ _ _ held => held.1.releasedTie on) (fun _ _ _ _ held => held.1.mpzHeaders)
    (fun on _ _ _ held => held.1.others on) (fun on _ _ _ held => held.1.scalarHeap on) rfl
    (fun _ found _ other named => Source.eq_of_mem_of_name_eq names found other named)
    (primitives := Source.Model.primsAt smallTags)
    (globals := GlobalInfo.ofDecls (members.map Input.declaration))
    (pointers := []) (cells := []) (fun _ => .tagged 0) (warm := fun _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) nofun (fun _ _ _ _ => nofun)
    (joins := joinsOf)
    (fun d found =>
      have ⟨callee, same, baseContext_eq, lookup, bodyReady⟩ := callees entry entryHeap d found
      ⟨callee, same, baseContext_eq, lookup, fun _ _ _ _ => nofun, bodyReady⟩)
    (fun on => absurd on Bool.false_ne_true)
    (joinEntries.ready entries recorded)
    inPlace declarationsNotExtern (fun _ _ => ⟨nofun, nofun⟩)
    (calls := (Source.Model.routePrims (.tables gives) smallTags).call)
    (fun _ _ _ _ _ call => call)
    ((Source.Model.routePrims_keepsInPlace (.tables gives) smallTags).withPartialApply _)
    prims prims ?_
    (fun R closedR _ _ _ => linearTables framed.headed drops arrays functionsAt alone
      input.programCertificate.definitionNamesNodup defined (contracts _) closedR)
    nofun nofun member value mapped arguments state entryState result bodyState typed bound
    execution reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid trivial related casted
  intro name _ _ _ _ typed _ found
  exact absurd (found.symm.trans
    (absent name (List.mem_append_left _ (Source.Model.Prim.mem_primNames typed.2)))) nofun

end Closing.Input
end CertiLean.EndToEnd

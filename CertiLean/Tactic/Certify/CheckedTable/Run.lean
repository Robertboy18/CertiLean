/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Layout
public import CertiLean.Tactic.Certify.Route.OwnedTables

/-!
# Running a counted file with additional operations

The same recursive call proof covers the ordinary runtime tables, the new
table and the recorded functions. In particular, none of the members or
tails is supplied as an assumed result of a call.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean Lean.Compiler.LCNF CertiLean
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.RuntimeRefinement CertiLean.EmitC.SemanticBridge CertiLean.EmitC.Simulation

open CertiLean.EndToEnd

namespace CheckedTable

namespace File

variable {input : Closing.Input} {file : File input}
  {value : Name → SourceValue} {apply : Application} {gives : Source.Model.ForeignAnswers}
  {Op : Type} {T : Source.Model.CallTable Op} {bindings : Bindings Op}
  {runtime : Runtime.Interface} {ghost : MpzGhost}
  {entry : BlockAllocation} {heap : CertiLean.Runtime.Heap}
  {codes : Name → Value} {baseRuntime : MpzGhost → Runtime.Interface}
  {inline : input.inlineClosure = true}

/-- Tie every frame to the given root world and heap, at the caller's
actual map from Lean closure names to code addresses. -/
abbrev tie (file : File input) (codes : Name → Value)
    (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) :=
  RouteTie file.need codes (RouteStrings input.program) (MpzGhost.withMalloc entry heap).headed entry

/-- Closure applications supply the normal counted runs at every caller
frame, including the memory and embedding requirements of the statics. -/
def ApplicationsAt (file : File input) (value : Name → SourceValue)
    (runtime : Runtime.Interface) (apply : Application)
    (codes : Name → Value) (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  file.need.closures = true → ∀ callee : JoinedCallee input.program runtime,
    callee.declaration ∈ file.declarations →
    callee.baseContext = input.resolved.context input.runtime →
    ∀ (reserved : Block → Prop) (rootMemory : Memory.State)
      (targetLocals : ClightSemantics.LocalEnvironment (clightModel input.program runtime))
      (rootAllocation : BlockAllocation),
      ClosureNodes input.program runtime Program.GeneratedMainInlineHeader.identifiers.projection
        callee.directContext codes apply 0 good
        (RootFrame.WarmWithin (file.warm value) reserved rootMemory callee.declaration.type
          targetLocals rootAllocation)

/-- The ordinary route supplies exactly its usual tie at each application. -/
def Applications (file : File input) (value : Name → SourceValue)
    (runtime : Runtime.Interface) (apply : Application)
    (codes : Name → Value) (entry : BlockAllocation) (heap : CertiLean.Runtime.Heap) : Prop :=
  file.ApplicationsAt value runtime apply codes (file.tie codes entry heap)

/-- Inputs for the common checked-file runner. Every operation, mapped
primitive and closure uses the same invariant and code pointers. -/
structure Supports (file : File input) (codes : Name → Value) (entry : BlockAllocation)
    (heap : CertiLean.Runtime.Heap) (runtime : Runtime.Interface)
    (gives : Source.Model.ForeignAnswers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  keeps : KeepsRouteStep file.need.scalars
    Program.GeneratedMainInlineHeader.identifiers.projection codes good
  projects : ∀ {w s m}, good w s m → file.tie codes entry heap w s m
  outside : ∀ name ∈ CertiLean.Runtime.Primitives.tableNames, file.functions name = none
  mapped : CallsRefineAt (WithCounts 0 good) input.program runtime
    Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions
    Source.Model.prims.call
  arithmetic : TableKeeps (MpzGhost.withMalloc entry heap).headed entry good
  arrays : RouteTie.ArrayRules file.need (RouteStrings input.program) good
  external : ∀ kind, RouteTable.CallsAt kind file.need input.program runtime
    (MpzGhost.withMalloc entry heap).headed gives good

/-- The warm caller supplies the invariant and gets it back after any
terminating typed execution. -/
def WarmRun (file : File input) (value : Name → SourceValue) (runtime : Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (fn : Clight.Function) (d : Decl .impure) (code : Code .impure) : Prop :=
  ∀ args s bound result final,
    ParametersTyped d.params.toList args →
    bindParams (CertiLean.Runtime.model (primitives.closeCallsAt file.globals file.declarations))
      d.params.toList args (Source.Model.enter s) = some bound →
    Exec (CertiLean.Runtime.model (primitives.closeCallsAt file.globals file.declarations))
      .empty bound code (.returned result final) →
    ClightCallRunAtWarm (WithCounts 0 good) (file.warm value) input.program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection fn
      (GeneratedValueType · d.type) (nonvoidEntries d.params.toList args) s
      (Source.Model.leave s final) result

section
variable {A : Type} {O : Source.Model.CallTable A}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {layers : RouteLayers input.program (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      (MpzGhost.withMalloc entry heap).headed true}
    (layout : file.Layout O value)
    (extra : ∀ op, file.functions (T.name op) = none)
    (fresh : ∀ op, file.stored value (T.name op) = none)
    (safe : (file.source T value apply gives).KeepsInPlace)
    (tables : ExternsUnit gives file.need baseRuntime input file.members file.excluded)
    (laws : file.Supports codes entry heap (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      gives good)
    (ready : file.Ready T value apply (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      gives codes good)
    (apps : file.ApplicationsAt value (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      apply codes good)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn)

include layers layout extra fresh safe laws ready apps member body lookup

/-- The store law is available at the ordinary route tie. Other invariants
can use every operation supported by their own `Supports` witness. -/
private theorem runUnder {stores : Bool}
    (available : StoreTables stores gives file.need baseRuntime input file.members file.excluded)
    (needsTie : stores = true → good = file.tie codes entry heap) :
    file.WarmRun value (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      (file.source T value apply gives) good fn d code := by
  have undeclared := layout.undeclared_of_targets (by
    intro m member
    obtain ⟨_, _, _, found, _⟩ := ready m.declaration (List.mem_map_of_mem member)
    exact ⟨_, found⟩)
  intro args s bound result final typed params execution
  refine BodyFrame.moduleCallRunOnFor (fun n d => directEntry n d = true) (@directEntry_wide)
    (gives := gives) (certified := input.programCertificate) (checked := file.checked)
    (primitives := (file.base value apply).withTable T) (globals := file.globals)
    (calls := (file.source T value apply gives).call)
    laws.keeps
    (fun on _ _ _ held => (laws.projects held).releasedTie on) (fun _ _ _ _ held => (laws.projects held).mpzHeaders)
    (fun on _ _ _ held => (laws.projects held).others on) (fun on _ _ _ held => (laws.projects held).scalarHeap on) rfl
    (fun _ found _ other same => Source.eq_of_mem_of_name_eq layout.names found other same)
    value (Closing.tablesWarm_transport _ _ _ _ _) (Closing.tablesWarm_mono _ _ _ _ _)
    layout.typed (fun _ _ _ warm => warm.2) (joins := joinsOf)
    ready apps (joinEntries.ready layout.entries layout.recorded)
    layout.inPlace layout.ordinary undeclared
    (fun _ _ _ _ _ => within) (safe.withPartialApply _)
    (fun _ _ _ _ _ _ found called => (layout.mapped_of_extra extra laws.outside found called).1)
    (fun _ _ _ _ _ _ found called => (layout.mapped_of_extra extra laws.outside found called).2)
    laws.mapped ?_
    (fun _ found _ _ _ _ called => read fresh (Closing.tablesStored_of_static found) called)
    (fun _ found _ _ _ _ called => read fresh (Closing.tablesStored_of_cell found) called)
    member body lookup args s bound result final typed params execution
  intro R closed directContext caller sameTable
  cases stores with
  | false =>
      exact laws.arithmetic.allTables id laws.arrays laws.external (sameTable ▸ available.defined) layers.data.isScalar
        ((available.arrays _).mono fun _ found => List.mem_append_left _ found)
        ((available.arrays _).mono fun _ found => List.mem_append_right _ found)
        (available.contracts _) (fun _ _ _ _ _ => within) closed
  | true =>
      have eq := needsTie rfl
      subst good
      obtain ⟨tables, enabled, contracts⟩ := available
      exact ownedTables (MpzGhost.withMalloc_framed entry heap) enabled (sameTable ▸ tables.defined)
        layers.data.isScalar (tables.arrays _) (tables.contracts _) (contracts _)
        fun _ _ _ _ _ call =>
          Source.closedCall_of_le (fun _ _ _ _ _ => within) (closed _ _ _ _ _ call)

include tables in
/-- Run the counted module once the dispatch proof has supplied every
callee, including all calls at any supplementary symbol. -/
theorem runWith :
    file.WarmRun value (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      (file.source T value apply gives) good fn d code :=
  runUnder (layers := layers) layout extra fresh safe laws ready apps member body lookup
    (stores := false) tables (by simp)

end

section
variable {A : Type} {O : Source.Model.CallTable A}
    {layers : RouteLayers input.program (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      (MpzGhost.withMalloc entry heap).headed true}
    (layout : file.Layout O value)
    (extra : ∀ op, file.functions (T.name op) = none)
    (fresh : ∀ op, file.stored value (T.name op) = none)
    (safe : (file.source T value apply gives).KeepsInPlace)
    (tables : ExternsUnit gives file.need baseRuntime input file.members file.excluded)
    (map : RouteFunctions file.need true input.program baseRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (ready : file.Ready T value apply (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      gives codes (file.tie codes entry heap))
    (apps : file.Applications value (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      apply codes entry heap)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn)

include layers layout extra fresh safe map ready apps member body lookup

/-- Run with either ordinary tables or the supplementary ownership
proof. For a checked array store the body still validates its original
table call, independently of the separate definition check. -/
theorem runAtStores {stores : Bool}
    (available : StoreTables stores gives file.need baseRuntime input file.members file.excluded) :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need baseRuntime (file.source T value apply gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations fn d code (RouteStrings input.program) entry heap args s bound result final := by
  have framed := MpzGhost.withMalloc_framed entry heap
  exact runUnder (layers := layers) layout extra fresh safe
    ⟨RouteTie.step (projectionIds := Program.GeneratedMainInlineHeader.identifiers.projection)
      framed.headed, fun h => h, map.outside rfl, map.refines codes entry heap,
      RouteTie.tableKeeps framed, RouteTie.arrayRules framed, RouteTie.callsAt framed⟩
    ready apps member body lookup available (fun _ => rfl)

include tables in
/-- Specialize the runner to the ordinary counted route and function map. -/
theorem run_of_ready :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need baseRuntime (file.source T value apply gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations fn d code (RouteStrings input.program) entry heap args s bound result final :=
  runAtStores (layers := layers) layout extra fresh safe map ready apps member body lookup
    (stores := false) tables

end

/-- A typed invocation of any checked member refines to its emitted Clight
definition, at the same counted entry world and all warm caller memories. -/
theorem run
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    {layers : RouteLayers input.program (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      (MpzGhost.withMalloc entry heap).headed true}
    (layout : file.Layout T value)
    (bodies : file.Bodies T bindings value apply inline layers)
    (safe : (file.source T value apply gives).KeepsInPlace)
    (tables : ExternsUnit gives file.need baseRuntime input file.members file.excluded)
    (map : RouteFunctions file.need true input.program baseRuntime
      Program.GeneratedMainInlineHeader.identifiers.projection file.declarations file.functions)
    (rules : ∀ callee : JoinedCallee input.program (baseRuntime (MpzGhost.withMalloc entry heap).headed),
      Refines bindings T input.program (baseRuntime (MpzGhost.withMalloc entry heap).headed)
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
        ((file.base value apply).withPartialApply file.globals) gives callee
        (file.tie codes entry heap) definitions)
    (apps : file.Applications value (baseRuntime (MpzGhost.withMalloc entry heap).headed)
      apply codes entry heap)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn) :
    ∀ args s bound result final,
      RouteWarmCallRefines codes file.globals file.need baseRuntime (file.source T value apply gives)
        (file.warm value) input.program Program.GeneratedMainInlineHeader.identifiers.projection
        file.declarations fn d code (RouteStrings input.program) entry heap args s bound result final :=
  run_of_ready (layers := layers) layout layout.extra layout.fresh safe tables map
    (bodies.callees layout rules) apps member body lookup

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime

/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Contract.Route.DirectApplications
public import CertiLean.Tactic.Certify.Route.Closures
public import CertiLean.Simulation.Concrete.Closure.DirectDepth

/-! # Direct closure applications on the counted route

The same checked bodies work at every depth of the direct application
runtime. Each applied function enters at the preceding depth. A call on
a returned closure consumes a separate budget. Both cases keep the tie
of the route and the caller's root frame, including on allocation.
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

/-- The runtime of the counted route at a return bound and a nesting depth. -/
abbrev directRouteBase (program : CheckedProgram) (base : MpzGhost → Runtime.Interface)
    (bound depth : Nat) (ghost : MpzGhost) : Runtime.Interface :=
  directDepthRuntime program (base ghost) bound depth

/-- Each layer preserves the checked calls of the module's function map. -/
theorem RouteFunctions.direct {need : RouteConfig} {externs : Source.Model.Externs}
    {program : CheckedProgram} {base : MpzGhost → Runtime.Interface}
    {ids : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    (map : RouteFunctions need externs.on program base ids P functions) (bound depth : Nat) :
    RouteFunctions need externs.on program (directRouteBase program base bound depth)
      ids P functions where
  outside := map.outside
  refines codes entry heap :=
    directDepthRuntime_of_lift (holds := fun rt =>
      CallsRefineAt (WithCounts 0 (RouteTie need codes (RouteStrings program)
        (MpzGhost.withMalloc entry heap).headed entry))
        program rt ids P functions Source.Model.prims.call)
      (fun added prior => prior.externalUnion added) (map.refines codes entry heap) bound depth

/-- The same body check supplies a callee at every bound and depth. -/
theorem RouteLayers.direct {program : CheckedProgram} {base : MpzGhost → Runtime.Interface}
    {externs : Bool} (layers : ∀ ghost, RouteLayers program (base ghost) ghost externs)
    (bound depth : Nat) (ghost : MpzGhost) :
    RouteLayers program (directRouteBase program base bound depth ghost) ghost externs where
  data := (layers ghost).data.directDepth bound depth
  closures := (layers ghost).closures.directDepth program bound depth
  unboxes on :=
    directDepthRuntime_of_lift (holds := fun rt => ContractLayer.IncludesOf _ rt ghost)
      (fun added prior => prior.lift added) ((layers ghost).unboxes on) bound depth

/-- The other closures run in the direct runtime at the indicated nesting depth.
The zero in `RouteForeignClosuresAt` adds no further application layer. -/
abbrev RouteForeignDirect (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers)
    (codes : Name → Value) (built : List Name)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (call : SourceCalls) (bound depth : Nat) : Prop :=
  RouteForeignClosuresAt need (directRouteBase program base bound depth)
    program ids codes built warm call 0

/-- The claim for direct applications at every pair of bounds. As for
`RouteClosuresModuleCallRefines`, every argument closure has to run in
the same C file. Copying it also requires a pointer at its name. -/
def RouteDirectModuleCallRefines (need : RouteConfig) (base : MpzGhost → Runtime.Interface)
    (program : CheckedProgram) (context : Direct.Context)
    (projectionIds : ProjectionHeaderClight.Identifiers) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (globals : GlobalInfo) (built : List Name) (P : List (Decl .impure))
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)
    (externs : Source.Model.Externs := .none) (smallTags : Bool := false) : Prop :=
  ∀ codes : Name → Value, CodePointers program context codes →
    (∀ f, ∃ b o, codes f = .pointer b o) →
    ∀ warm : (Block → Prop) → BlockAllocation → Memory.State → Prop,
      WarmTransport warm → WarmMono warm →
        (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
          Closing.TablesWarm members program.input pointers cells value reserved allocation
            memory) →
          ∀ (calls : Nat → SourceCalls) (bound depth : Nat),
            (∀ below ≤ depth,
              RouteForeignDirect need base program projectionIds codes built warm
                (calls below) bound below) →
              RouteWarmModuleCallRefinesAt codes globals need
                (directRouteBase program base bound (depth + 1))
                (((Source.Model.routePrims externs smallTags).withWarmCells
                  (Closing.tablesStored pointers cells value)).withApplyClosure
                    (DirectApplications
                      (directCalls
                        ((Source.Model.routePrims externs smallTags).withWarmCells
                          (Closing.tablesStored pointers cells value))
                        globals P built calls bound depth) bound))
                warm program projectionIds P function declaration code

section Header

variable (need : RouteConfig) (program : CheckedProgram) (context : Direct.Context)
  (members : List Closing.Input) (pointers : List (Name × Clight.Ident))
  (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
  (globals : GlobalInfo) (built : List Name) (P : List (Decl .impure))
  (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure)

/-- The claim at every runtime providing the layers and contracts of the module. -/
def HeaderRouteDirectModuleCallRefines (externs : Source.Model.Externs := .none)
    (smallTags : Bool := false) (asked : List Contract.Entry := []) : Prop :=
  ∀ base : MpzGhost → Runtime.Interface, RouteRuntime program base externs asked →
    RouteDirectModuleCallRefines need base program context
      Program.GeneratedMainInlineHeader.identifiers.projection members pointers cells value globals
      built P function declaration code externs smallTags

end Header

namespace Closing.Input

variable {input : Input}

/-- Establish the direct claim for every member of a checked module. Closure
calls of certified functions use this same result at strictly smaller depth.
The proof of each application covers all intermediate returned closures
and every allocation, without decreasing the nesting depth. -/
theorem routeDirectModuleCallRefinesStores (stores : Bool)
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    (silent : ∀ ghost, ∀ trace : (base ghost).Trace, trace = (base ghost).emptyTrace)
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {need : RouteConfig} (tied : (need.drops || need.closures) = true)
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
    (inPlace : CertiLean.Runtime.declsInPlace (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (map : RouteFunctions need externs.on input.program base projectionIds
      (members.map Input.declaration) functions)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (disjoint : tablesUnmapped functions pointers cells = true)
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {globals : GlobalInfo} {built : List Name} {builtRuntime : Runtime.Interface}
    (builtCode :
      ∀ codes, CodePointers input.program (input.resolved.context input.runtime) codes →
        BuiltCode input.program builtRuntime functions
          (members.map Input.declaration) codes built)
    {checked : List (Decl .impure)}
    (callees :
      ∀ (bound depth : Nat) (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ClosureCalleeReady input members
            (directRouteBase input.program base bound (depth + 1)
              (MpzGhost.withMalloc entry entryHeap).headed)
            projectionIds need smallTags globals functions pointers cells excluded checked d)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    RouteDirectModuleCallRefines need base input.program (input.resolved.context input.runtime)
      projectionIds members pointers cells value globals built (members.map Input.declaration)
      function declaration code externs smallTags := by
  intro codes symbols pointersAt warm transport mono placed calls bound depth foreign
  let primitives := (Source.Model.routePrims externs smallTags).withWarmCells
    (tablesStored pointers cells value)
  let P := members.map Input.declaration
  let applications := fun below =>
    DirectApplications (directCalls primitives globals P built calls bound below) bound
  let runtime := directRouteBase input.program base bound
  have unmapped : ∀ name, (tablesStored pointers cells value name).isSome = true →
      functions name = none := fun _ found =>
    have ⟨_, stored⟩ := Option.isSome_iff_exists.mp found
    of_tablesUnmapped disjoint stored
  suffices close : ∀ below ≤ depth, ∀ d ∈ P, ∀ ⦃body : Code .impure⦄, d.value = .code body →
      ∀ ⦃fn : Clight.Function⦄, functions d.name = some fn →
        RouteWarmModuleCallRefinesAt codes globals need (runtime (below + 1))
          (primitives.withApplyClosure (applications below)) warm input.program projectionIds
          P fn d body from close depth (Nat.le_refl _) declaration member isCode mapped
  intro below
  induction below using Nat.strongRecOn with
  | ind below prior =>
    intro le d declared body isBody fn found
    have runs : ∀ entry entryHeap,
        CalleesRunWithin input.program (runtime below (MpzGhost.withMalloc entry entryHeap).headed)
          projectionIds codes (directCalls primitives globals P built calls bound below)
          (RouteTie need codes (RouteStrings input.program)
            (MpzGhost.withMalloc entry entryHeap).headed entry) warm := by
      intro entry heap name xs s t v run
      cases below with
      | zero => exact (foreign 0 le).runs entry heap run
      | succ below =>
        rcases run with outside | ⟨inside, _, called, here, rfl, _, value, typed,
          start, finish, bind, exec, rfl⟩
        · exact (foreign _ le).runs entry heap outside
        obtain ⟨_, lookup, target⟩ := builtCode codes symbols called here inside
        exact target.calleeRun transport mono typed
          (prior below (Nat.lt_succ_self _) (Nat.le_of_succ_le le) called here value lookup
            entry heap xs s start v finish typed bind exec)
          (fun _ _ _ held => held.closureHeap tied)
          (directDepthRuntime_silent (silent _) bound (below + 1))
    have stable : primitives.KeepsInPlace :=
      (Source.Model.routePrims_keepsInPlace externs smallTags).withWarmCells _
    have keeps := directCalls_keepInPlace (globals := globals) (P := P) (built := built)
      (bound := bound) stable fun lower limit => (foreign lower (Nat.le_trans limit le)).keeps
    have scalars := fun ghost =>
      directDepthRuntime_of_lift (program := input.program) (holds := IsScalarRuntimeLayer.Includes)
        (fun added h => h.lift added) (isScalar ghost) bound (below + 1)
    have externsReady := fun (on : externs.on = true) =>
      StoreTables.lift (extended := directRouteBase input.program base bound (below + 1))
        (tables on) fun entries includes ghost =>
          directDepthRuntime_of_lift (program := input.program)
            (holds := fun rt => ContractLayer.IncludesOf entries rt ghost)
            (fun added h => h.lift added) (includes ghost) bound (below + 1)
    exact routeWarmModuleCallRefinesAtStores stores (codes := codes) scalars
      (projectionIds := projectionIds) (need := need) externsReady notExtern nodups recorded
      entries inPlace (map.direct bound (below + 1))
      value (fun _ found => tablesStored_of_static found)
      (fun _ found => tablesStored_of_cell found)
      unmapped transport mono valueTyped (fun _ _ _ held => (placed held).2) undeclared
      (stable.withDirectApplications keeps bound)
      (fun entry heap member h => by
        obtain ⟨callee, same, baseContext_eq, lookup, ⟨holder, holderMember, context_eq⟩,
          staticExterns, cellExterns, bodyReady⟩ := callees bound below entry heap member h
        refine ⟨callee, same, baseContext_eq, lookup, fun _ _ _ held => ?_,
          bodyReady.map
            (fun _ node => (CalleeBodyReadyWith.withWarmCells
              (stored := tablesStored pointers cells value)
              (fun name info cName isStored required => ?_) unmapped node).withApplyClosure
                (applications below))
            rfl⟩
        · rw [context_eq]
          exact (placed held).1 holder holderMember
        · rcases exists_mem_of_tablesStored isStored with
            ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
          · exact staticExterns pointer pointerMember info cName required
          · exact cellExterns cellEntry cellMember info cName required)
      (fun _ entry heap callee _ same reserved rootMemory targetLocals rootAllocation =>
        ClosureNodes.direct
          (fun _ _ _ _ _ called =>
            runs entry heap called _ reserved rootMemory callee.declaration.type
              targetLocals rootAllocation)
          (RouteTie.step (need := need) (code := codes) (strings := RouteStrings input.program)
            (entry := entry) (projectionIds := projectionIds)
            (MpzGhost.withMalloc_framed entry heap).headed)
          (fun _ _ _ held => held.closureHeap tied)
          (fun _ _ _ _ _ called fvarId => by
            simp only [CertiLean.Runtime.State.read, (keeps called).1.1])
          (directCalls_results (foreign below le).objects) pointersAt
          (.directContext callee (same ▸ symbols)) bound)
      declared isBody (function := fn) found

@[inherit_doc routeDirectModuleCallRefinesStores]
theorem routeDirectModuleCallRefines :
    type_of% (@routeDirectModuleCallRefinesStores input false) :=
  @routeDirectModuleCallRefinesStores input false

/-- The direct application theorem with the checked store contract. -/
theorem routeCheckedDirectModuleCallRefines :
    type_of% (@routeDirectModuleCallRefinesStores input true) :=
  @routeDirectModuleCallRefinesStores input true

end Closing.Input

/-- Symbol agreement alone does not constrain names missing from the
generated program. A pointer-valued fallback meets the additional
precondition for copying closures from the caller. -/
theorem codePointerMap_pointer (program : CheckedProgram) (context : Direct.Context)
    (fallback : Name → Block) (name : Name) :
    ∃ b o, codePointerMap program context (fun f => .pointer (fallback f) Offset.zero) name =
      .pointer b o := by
  unfold codePointerMap
  split
  · split <;> exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

variable {need : RouteConfig} {program : CheckedProgram} {context : Direct.Context}
  {members : List Closing.Input} {pointers : List (Name × Clight.Ident)}
  {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {value : Name → SourceValue}
  {globals : GlobalInfo} {P : List (Decl .impure)} {function : Clight.Function}
  {declaration : Decl .impure} {code : Code .impure} {externs : Source.Model.Externs}
  {smallTags : Bool}
  {asked : List Contract.Entry}
  {held : (Name → Value) → CertiLean.Runtime.State → (Block → Prop) → BlockAllocation →
    Memory.State → Prop}

/-- At a reached memory the counts and tie follow from the placement
history. It suffices to establish the caller condition at the same
code map and the runs of foreign closures up to the claimed depth. -/
theorem HeaderRouteDirectModuleCallRefines.reachedRuns {built : List Name}
    (premise : ∀ codes : Name → Value, ReachedPremise need
      (Closing.TablesWarm members program.input pointers cells value) (held codes))
    (refines : HeaderRouteDirectModuleCallRefines need program context members pointers cells
      value globals built P function declaration code externs smallTags asked)
    {base : MpzGhost → Runtime.Interface} (runtime : RouteRuntime program base externs asked) :
    ∀ codes : Name → Value, CodePointers program context codes →
      (∀ f, ∃ b o, codes f = .pointer b o) →
      ∀ (calls : Nat → SourceCalls) (bound depth : Nat),
        (∀ below ≤ depth,
          RouteForeignDirect need base program
            Program.GeneratedMainInlineHeader.identifiers.projection codes built
            (Closing.TablesWarm members program.input pointers cells value) (calls below)
            bound below) →
          CountedStaticReachedRunsAt codes program
            (fun entry entryHeap =>
              directRouteBase program base bound (depth + 1)
                (MpzGhost.withMalloc entry entryHeap).headed)
            Program.GeneratedMainInlineHeader.identifiers.projection
            ((((Source.Model.routePrims externs smallTags).withWarmCells
              (Closing.tablesStored pointers cells value)).withApplyClosure
                (DirectApplications
                  (directCalls
                    ((Source.Model.routePrims externs smallTags).withWarmCells
                      (Closing.tablesStored pointers cells value))
                    globals P built calls bound depth) bound)).closeCallsAt globals P)
            (nonvoidEntries declaration.params.toList) (held codes) function declaration code :=
  fun codes named total calls bound depth foreign =>
    (refines base runtime codes named total _
      (Closing.tablesWarm_transport _ _ _ _ _) (Closing.tablesWarm_mono _ _ _ _ _)
      (fun _ _ _ held => held) calls bound depth foreign).reachedRuns (premise codes)

end CertiLean.EndToEnd

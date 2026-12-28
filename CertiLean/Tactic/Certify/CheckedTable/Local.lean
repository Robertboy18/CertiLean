/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.CheckedTable.Run

/-!
# Table calls with extra memory invariants

A module whose only external operations are the selected table can choose
a stronger heap invariant. The body witnesses still cover all declarations,
including the recursive suffixes. There are no ordinary table answers to
trust and no closure premise.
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

/-- The source for a file with no closure application or ordinary table
calls. The entry and recursive functions can read warm cells. -/
noncomputable def localSource (file : File input) (T : Source.Model.CallTable Op)
    (value : Name → SourceValue) (apply : Application) :=
  (file.base value apply).withTable T

/-- A call at the name of a stored value is its read. The additional
operations have different names, as checked by the layout. -/
private theorem readLocal (layout : file.Layout T value) {name args s t v}
    (found : file.stored value name = some (value name))
    (called : (file.localSource T value apply).call name args s t v) :
    t = s ∧ v = value name := by
  rcases called with old | ⟨op, eq, _⟩
  · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
      (primitives := Source.Model.primsAt file.smallTags) found old
  · cases eq
    cases found.symm.trans (layout.fresh op)

/-- Compose local table operations with checked ordinary instructions and
recursive calls, preserving every extra part of the caller's heap invariant.
The map contains only checked declarations. Its disjointness from primitive
names excludes primitive dispatch at any member. -/
theorem runLocal {definitions : List (Clight.Ident × Clight.GlobDef)}
    {layers : RouteLayers input.program runtime ghost.headed true}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (layout : file.Layout T value)
    (bodies : file.Bodies T bindings value apply inline layers)
    (internal : file.functions = Closing.moduleFunctions file.members)
    (noClosures : file.need.closures = false)
    (safe : (file.localSource T value apply).KeepsInPlace)
    (keeps : KeepsRouteStep file.need.scalars
      Program.GeneratedMainInlineHeader.identifiers.projection codes good)
    (ordinary : ∀ {a s m}, good a s m →
      RouteTie file.need codes (RouteStrings input.program) ghost.headed entry a s m)
    (rules : ∀ callee : JoinedCallee input.program runtime,
      Refines bindings T input.program runtime
        Program.GeneratedMainInlineHeader.identifiers.projection file.declarations
        ((file.base value apply).withPartialApply file.globals) gives callee good definitions)
    {d : Decl .impure} (member : d ∈ file.declarations)
    {code : Code .impure} (body : d.value = .code code)
    {fn : Clight.Function} (lookup : file.functions d.name = some fn)
    (args s bound result final) (typed : ParametersTyped d.params.toList args)
    (params : bindParams (CertiLean.Runtime.model
      ((file.localSource T value apply).closeCallsAt file.globals file.declarations))
      d.params.toList args (Source.Model.enter s) = some bound)
    (execution : Exec (CertiLean.Runtime.model
      ((file.localSource T value apply).closeCallsAt file.globals file.declarations)) .empty
      bound code (.returned result final)) :
    ClightCallRunAtWarm (WithCounts 0 good) (file.warm value) input.program runtime
      Program.GeneratedMainInlineHeader.identifiers.projection fn (GeneratedValueType · d.type)
      (nonvoidEntries d.params.toList args) s (Source.Model.leave s final) result := by
  refine BodyFrame.moduleCallRunOnFor (fun n d => directEntry n d = true) (@directEntry_wide)
    (gives := gives) (certified := input.programCertificate) (checked := file.checked)
    (primitives := file.localSource T value apply) (globals := file.globals)
    (calls := (file.localSource T value apply).call) (closures := file.need.closures) keeps
    (fun on _ _ _ held => (ordinary held).releasedTie on)
    (fun _ _ _ _ held => (ordinary held).mpzHeaders)
    (fun on _ _ _ held => (ordinary held).others on)
    (fun on _ _ _ held => (ordinary held).scalarHeap on) rfl
    (fun _ found _ other same => Source.eq_of_mem_of_name_eq layout.names found other same)
    value (Closing.tablesWarm_transport _ _ _ _ _) (Closing.tablesWarm_mono _ _ _ _ _)
    layout.typed (fun _ _ _ warm => warm.2) (joins := joinsOf)
    (bodies.callees layout rules) (by simp [noClosures])
    (joinEntries.ready layout.entries layout.recorded) layout.inPlace layout.ordinary
    (bodies.undeclared layout) (fun _ _ _ _ _ called =>
      CertiLean.Runtime.Primitives.withTables_of_call called)
    (safe.withPartialApply _) ?_ (fun _ _ _ _ _ _ _ called => called) ?_
    (fun _ closed _ _ _ => .of_closedCall (fun _ _ _ _ _ h => h) closed)
    (fun _ found _ _ _ _ => readLocal layout (Closing.tablesStored_of_static found))
    (fun _ found _ _ _ _ => readLocal layout (Closing.tablesStored_of_cell found))
    member body lookup args s bound result final typed params execution
  · intro name as st later v f found called
    rcases called with old | ⟨op, eq, _⟩
    · change ((Source.Model.primsAt file.smallTags).withWarmCells (file.stored value)).call
        name as st later v at old
      rw [CertiLean.Runtime.Primitives.withWarmCells_call_other (layout.other found)] at old
      exact old
    · cases eq
      cases found.symm.trans (layout.extra op)
  · intro name as st later v typed fn mapped
    have gone := Closing.moduleFunctions_eq_none_of_mem_primNames (members := file.members)
      (fun m mem => layout.ordinary _ (List.mem_map_of_mem mem))
      (Source.Model.Prim.mem_primNames typed.2)
    rw [internal, gone] at mapped
    contradiction

end File

end CheckedTable

end CertiLean.CompCert.V318.Concrete.Runtime

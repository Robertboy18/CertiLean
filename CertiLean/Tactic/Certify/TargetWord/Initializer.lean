/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.TargetWord.Link
public import CertiLean.Tactic.Certify.Route.Closures
import all CertiLean.Tactic.Certify.TargetWord.Header

/-! # Certificates for initializer bodies with target words

A module with syntactic closure applications is checked at depth one.
The replay constructs closures but has no rule for applying them. The
result therefore covers exactly the executions used to justify stores.
-/

@[expose] public section

namespace CertiLean.EndToEnd.CellReplay.SizeWord

open Lean Lean.Compiler.LCNF CertiLean.EmitC CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC.Simulation
open Closing Closing.Input

/-- Use the same runtime as the checked bodies, including one closure
layer for a body with a syntactic closure application. -/
def startup (nested : Bool) (program : CheckedProgram) (base : MpzGhost → Runtime.Interface) :=
  if nested then nestedRouteBase program base 1 else base

/-- Lift the module evidence into the same runtime as the body certifier. -/
private theorem lift {input : Input}
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {need : RouteConfig} {externs : Source.Model.Externs}
    {excluded : List Name}
    (tables : externs.on = true → ExternsUnit externs.gives need base input members excluded)
    {functions : Name → Option Clight.Function}
    (map : RouteFunctions need externs.on input.program base projectionIds
      (members.map Input.declaration) functions) (nested : Bool) :
    (∀ ghost, IsScalarRuntimeLayer.Includes (startup nested input.program base ghost)) ∧
    (externs.on = true → ExternsUnit externs.gives need (startup nested input.program base)
      input members excluded) ∧
    RouteFunctions need externs.on input.program (startup nested input.program base) projectionIds
      (members.map Input.declaration) functions := by
  cases nested
  · exact ⟨isScalar, tables, map⟩
  exact ⟨nestedRouteBase_of_lift (program := input.program)
      (holds := fun _ => IsScalarRuntimeLayer.Includes) (fun added includes => includes.lift added)
      isScalar 1,
    fun on => ExternsUnit.mk (need := need)
      (nestedRouteBase_of_lift (program := input.program)
        (holds := fun ghost runtime =>
          ContractLayer.IncludesOf (routeTableEntries externs.gives) runtime ghost)
        (fun added includes => includes.lift added) (tables on).contracts 1)
      (nestedRouteBase_of_lift (program := input.program)
        (holds := fun ghost runtime => ContractLayer.IncludesOf tableRunEntries runtime ghost)
        (fun added includes => includes.lift added) (tables on).arrays 1)
      (tables on).defined (tables on).outside, map.nested 1⟩

/-- The checked function for the initializer runs with precisely the
same source values, slots and code map in the target word semantics. -/
theorem initialized {input : Input}
    {members : List Input} {base : MpzGhost → Runtime.Interface}
    (isScalar : ∀ ghost, IsScalarRuntimeLayer.Includes (base ghost))
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {need : RouteConfig} (drops : need.drops = true) {externs : Source.Model.Externs} {smallTags : Bool}
    {excluded : List Name}
    (tables : externs.on = true → ExternsUnit externs.gives need base input members excluded)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    (nodups : (members.map fun member => member.declaration.name).Nodup)
    (recorded :
      ∀ member ∈ members, member.declaration ∈ input.resolved.internalized.declarations.toList)
    (entries :
      joinEntries (input.resolved.context input.runtime).closureMaxArgs
        (members.map Input.declaration) = true)
    {fields : Bool} (inPlace : CertiLean.Runtime.declsInPlaceWith fields (members.map Input.declaration) = true)
    {functions : Name → Option Clight.Function}
    (map : RouteFunctions need externs.on input.program base projectionIds (members.map Input.declaration)
      functions)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (disjoint : tablesUnmapped functions pointers cells = true)
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ entry ∈ pointers, d.name ≠ entry.1) ∧ ∀ entry ∈ cells, d.name ≠ entry.1)
    {globals : GlobalInfo} {closures nested : Bool} {checked : List (Decl .impure)}
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ClosureCalleeReady input members
            (startup nested input.program base (MpzGhost.withMalloc entry entryHeap).headed)
            projectionIds need smallTags globals functions pointers cells excluded checked d closures)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function)
    (links : Linked functions)
    (sites : wordNames.map (visit input.program (input.resolved.context input.runtime)) =
      wordNames.map fun f => some (expected f (visit input.program (input.resolved.context input.runtime) f).join))
    (codes : Name → Value)
    (points : closures = true → CodePointers input.program (input.resolved.context input.runtime) codes) :
    RouteWarmModuleCallRefinesAt codes globals need (startup nested input.program base)
      (((prims.withSmallTags smallTags).withTablesIf externs).withWarmCells
        (tablesStored pointers cells value))
      (TablesWarm members input.program.input pointers cells value)
      input.program projectionIds (members.map Input.declaration) function declaration code := by
  obtain ⟨scalar, entriesReady, mappedCalls⟩ := lift isScalar tables map nested
  have outside : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames :=
    List.forall_mem_map.mpr notExtern
  have tied : (need.drops || need.closures) = true := by rw [drops]; rfl
  refine routeTablesModuleCallRefinesAtFrom (codes := codes) (globals := globals)
    prims Valid primitiveCalls (smallTags := smallTags)
    scalar (projectionIds := projectionIds) (need := need) entriesReady notExtern nodups recorded
    entries inPlace (functions := functions) ⟨mappedCalls, links⟩ disjoint undeclared value valueTyped
    (applyClosure := prims.applyClosure)
    (((keeps.withSmallTags smallTags).withTablesIf externs).withWarmCells _)
    (closures := closures) (checked := checked) ?_
    (fun allowed _ _ callee _ eq _ _ _ _ =>
      { closureHeap := fun _ _ _ held => held.closureHeap tied
        codePointers := .directContext callee (eq ▸ points allowed)
        applications := nofun
        resultsObjects := nofun })
    member isCode (function := function) mapped
  intro entry heap d mem
  obtain ⟨callee, same, context, lookup, holder, statics, once, body⟩ := callees entry heap d mem
  refine ⟨callee, same, context, lookup, holder, statics, once, ?_⟩
  have checkedSites : Supports input.program callee.directContext := by
    apply supported
    rw [callee.context_eq, context]
    exact sites
  rw [drops] at body ⊢
  exact checkedSites.body outside body

end CertiLean.EndToEnd.CellReplay.SizeWord

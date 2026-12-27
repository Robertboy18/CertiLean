/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Callee.Call

/-!
# A table of contract callees as call targets of their callers

`ContractModuleCallRefinesTied.callsRefineAt` (`Contract/Callee/Call.lean`) makes one
contract callee `g` a call target of a caller. This module states it once for a whole table of
contract callees, for every program and every list of rows: a row (`CalleeRow`) is a declaration
of the module `Q` of the contract module route, its body and its Clight function, and the table is
any list of rows.

* `ContractModuleCallRefinesOver base`: the claim of the contract module route over a runtime
  `base ghost` that may depend on the ghost of the route. It is
  `ContractModuleCallRefinesTied program runtime` at `base = fun _ => runtime` and
  `ContractCallRefinesOver base` at the module `[declaration]`, both by definition, so a row may be
  a callee of the contract route with the Nat arithmetic of `lean.h` (`NatArithCallRefines`);

* `CalleeRow.functions table`: the function map of the table, which sends a name to the Clight
  function of the first row whose declaration has that name and no other name to a function;
* `CalleeRow.calls Q table`: the source calls of the table, a call of a name whose first row in
  the table runs its body (`calleeCalls Q row.decl row.code`);
* `CalleeRow.callRunAt`: a call of the table keeps every local read of the caller and is a
  `ClightCallRunAt` of the function of its row whose result has the generated type of the row's
  result type (`CalleeRow.ResultTyped`), for a caller in any module;
* `CalleeRow.callsRefineAt`: if every row of the table refines under the contracts
  (`ContractModuleCallRefinesOver base` at the module `Q`), then for every module `P` with no
  declaration named as a row of the table and every entry world and heap, the calls of the table
  refine (`CallsRefineAt`) at the function map of the table, under the invariant `MpzTied` of the
  contract route and its runtime `ContractLayer.extend (base ghost) ghost`.

* `CallsRefineAt.orCalls`: for every invariant, two call relations that refine over two function
  maps refine together over the join of the maps, when neither relation calls a name that the map
  of the other one maps;
* `CalleeRow.callsRefineAt_or`: the calls `calls` of any caller's primitives that refine over a
  map `functions` (under `MpzTied`), joined with the calls of a table, refine over the join of
  `functions` and the map of the table, when `calls` names no row of the table and `functions`
  maps no row's name.

The table needs no distinct names: a call and the function map both take the first row of its
name. A caller whose source model answers its primitive calls and the calls of the table by
`fun … => calls … ∨ CalleeRow.calls Q table …` takes every row as a call target by one
application of `CalleeRow.callsRefineAt_or`.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- **Two call relations refine over the join of their maps.** For every invariant `good`, if the
typed calls of `calls` refine over `functions` and those of `extra` over `others`, no call of
`calls` names a name that `others` maps and no call of `extra` names a name that `functions` maps,
then the typed calls of either relation refine over the map that takes the function of
`functions` and else the one of `others`. -/
theorem CallsRefineAt.orCalls
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {functions others : Lean.Name → Option Clight.Function}
    {calls extra :
      Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (left : CallsRefineAt good program runtime projectionIds P functions calls)
    (right : CallsRefineAt good program runtime projectionIds P others extra)
    (callsUnmapped : ∀ name arguments state finalState result,
      calls name arguments state finalState result → others name = none)
    (extraUnmapped : ∀ name arguments state finalState result,
      extra name arguments state finalState result → functions name = none) :
    CallsRefineAt good program runtime projectionIds P
      (fun name => (functions name).or (others name))
      (fun name arguments state finalState result =>
        calls name arguments state finalState result ∨
          extra name arguments state finalState result) := by
  rintro name arguments state finalState result ⟨typed, call | call⟩ function mapped <;>
    dsimp only at mapped
  · rw [callsUnmapped name arguments state finalState result call, Option.or_none] at mapped
    exact left name arguments state finalState result ⟨typed, call⟩ function mapped
  · rw [extraUnmapped name arguments state finalState result call, Option.none_or] at mapped
    exact right name arguments state finalState result ⟨typed, call⟩ function mapped

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

/-- The claim of the contract module route over a runtime `base ghost` that may depend on the
ghost: every terminating run of the body `code` of `declaration` in the model with the calls of
the module `P` closed, entered with arguments of the parameter types of `declaration` bound in the
frame `Source.Model.enter state`, to `result` in `bodyState`, is a
`ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry)` of `function` in
`clightModel program (ContractLayer.extend (base ghost) ghost)` at the ghost
`ghost = MpzGhost.withWord entry entryHeap`, from `state` to `Source.Model.leave state bodyState`
with `result`, which has the generated type of the result type of `declaration`. At
`base = fun _ => runtime` it is `ContractModuleCallRefinesTied program runtime projectionIds P` and
at `P = [declaration]` it is `ContractCallRefinesOver base program projectionIds`, both by
definition. -/
def ContractModuleCallRefinesOver (base : MpzGhost → CompCert.V318.Concrete.Runtime.Interface)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams (CertiLean.Runtime.model (Source.Model.prims.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (Source.Model.prims.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program
      (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) projectionIds function
      (GeneratedValueType · declaration.type) arguments state
      (Source.Model.leave state bodyState) result

/-- A contract callee: a declaration, its body and its Clight function. -/
structure CalleeRow where
  /-- The declaration of the callee. -/
  decl : Decl .impure
  /-- The impure LCNF body of the callee. -/
  code : Code .impure
  /-- The Clight function of the callee. -/
  function : Clight.Function

namespace CalleeRow

/-- The first row of `table` whose declaration is named `name`. -/
def find (table : List CalleeRow) (name : Name) : Option CalleeRow :=
  table.find? fun row => row.decl.name == name

/-- The function map of a table: the Clight function of the first row named `name`. -/
def functions (table : List CalleeRow) (name : Name) : Option Clight.Function :=
  (find table name).map CalleeRow.function

/-- The source calls of a table at the module `Q`: a call of `name` whose first row in `table` runs
its body (`calleeCalls Q row.decl row.code`). -/
def calls (Q : List (Decl .impure)) (table : List CalleeRow) (name : Name)
    (arguments : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  ∃ row, find table name = some row ∧ calleeCalls Q row.decl row.code name arguments state
    finalState result

/-- The result type of a call of the table: the generated type of the result type of the first
row of its name. -/
def ResultTyped (table : List CalleeRow) (name : Name) (result : CertiLean.Runtime.Value) :
    Prop :=
  ∀ row, find table name = some row → GeneratedValueType result row.decl.type

/-- **A call of a table of contract callees runs on Clight.** If every row of `table` refines under
the contracts at the module `Q` over the runtime `base` (`ContractModuleCallRefinesOver`), then at
every entry world `entry` and entry heap `entryHeap` a call of the table (`calls Q table`) at a name
that the function map of the table sends to `function` keeps every local read of the caller and
is a `ClightCallRunAt` of `function` under `MpzTied (MpzGhost.withWord entry entryHeap) entry` whose
result has the generated type of its row's result type (`ResultTyped`). -/
theorem callRunAt
    {base : MpzGhost → CompCert.V318.Concrete.Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {Q : List (Decl .impure)}
    {table : List CalleeRow}
    (rows : ∀ row ∈ table,
      ContractModuleCallRefinesOver base program projectionIds Q row.function row.decl row.code)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call : calls Q table name arguments state finalState result)
    {function : Clight.Function} (mapped : functions table name = some function) :
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program
        (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
          (MpzGhost.withWord entry entryHeap)) projectionIds function (ResultTyped table name)
        arguments state finalState result := by
  obtain ⟨row, found, rfl, typed, entryState, bodyState, bound, run, rfl⟩ := call
  simp only [functions, found, Option.map_some, Option.some.injEq] at mapped
  subst mapped
  exact ⟨fun _ => rfl, (rows row (List.mem_of_find?_eq_some found) entry entryHeap arguments state
    entryState result bodyState typed bound run).mono fun typedResult other same => by
      rw [found, Option.some.injEq] at same
      exact same ▸ typedResult⟩

/-- **A table of contract callees composes into every caller.** If every row of `table` refines
under the contracts at the module `Q` over the runtime `base` (`ContractModuleCallRefinesOver`),
then for every module `P`
with no declaration named as a row of `table` and every entry world `entry` and entry heap
`entryHeap`, the calls of the table (`calls Q table`) refine at its function map
(`functions table`) under `MpzTied (MpzGhost.withWord entry entryHeap) entry` in
`clightModel program (ContractLayer.extend (base ghost) ghost)` at
`ghost = MpzGhost.withWord entry entryHeap`: each keeps every local read of the caller and is a
`ClightCallRunAt` of the function of its row. -/
theorem callsRefineAt
    {base : MpzGhost → CompCert.V318.Concrete.Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {Q P : List (Decl .impure)}
    {table : List CalleeRow}
    (rows : ∀ row ∈ table,
      ContractModuleCallRefinesOver base program projectionIds Q row.function row.decl row.code)
    (outside : ∀ row ∈ table, ∀ d ∈ P, d.name ≠ row.decl.name)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program
      (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) projectionIds P
      (functions table) (calls Q table) := by
  rintro name arguments state finalState result ⟨-, call⟩ function mapped
  obtain ⟨reads, run⟩ := callRunAt rows entry entryHeap call mapped
  obtain ⟨row, found, named, -⟩ := call
  exact ⟨reads, run.mono fun _ ⟨d, inside, same⟩ =>
    absurd (same.trans named) (outside row (List.mem_of_find?_eq_some found) d inside)⟩

/-- **A table of contract callees joins the primitive calls of every caller.** If the calls
`calls` of a caller's primitives refine over `functions` under
`MpzTied (MpzGhost.withWord entry entryHeap) entry` (`primitive`), every row of `table` refines
under the contracts at the module `Q` over `base` (`rows`), no declaration of `P` is named as a
row (`outside`), no call of `calls` names a row (`named`) and `functions` maps no row's name
(`unmapped`), then the calls of `calls` and of the table refine over the join of `functions` and
`functions table`. -/
theorem callsRefineAt_or
    {base : MpzGhost → CompCert.V318.Concrete.Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {Q P : List (Decl .impure)}
    {table : List CalleeRow} {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (primitive : CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program
      (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) projectionIds P functions calls)
    (rows : ∀ row ∈ table,
      ContractModuleCallRefinesOver base program projectionIds Q row.function row.decl row.code)
    (outside : ∀ row ∈ table, ∀ d ∈ P, d.name ≠ row.decl.name)
    (named : ∀ name arguments state finalState result,
      calls name arguments state finalState result → find table name = none)
    (unmapped : ∀ row ∈ table, functions row.decl.name = none) :
    CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program
      (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) projectionIds P
      (fun name => (functions name).or (CalleeRow.functions table name))
      (fun name arguments state finalState result =>
        calls name arguments state finalState result ∨
          CalleeRow.calls Q table name arguments state finalState result) :=
  CallsRefineAt.orCalls primitive (callsRefineAt rows outside entry entryHeap)
    (fun name arguments state finalState result call => by
      simp only [CalleeRow.functions, named name arguments state finalState result call,
        Option.map_none])
    (fun _ _ _ _ _ ⟨row, found, call⟩ => call.1 ▸ unmapped row (List.mem_of_find?_eq_some found))

end CalleeRow

end CertiLean.EndToEnd

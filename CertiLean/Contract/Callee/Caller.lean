/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Callee.Table
public import CertiLean.Simulation.Contract.Route

/-!
# The callers of a table of contract callees

A caller certified over primitives that answer the calls of a table of contract callees
(`CalleeRow`) runs on Clight under the contracts, for every program and every table. The result
type of a call of a row is the result type of the row's declaration (`CalleeRow.ResultTyped`);
the source model of the caller only asks the calls of the table whose results have that type.

* `CalleeRow.callsTyped Q table`: the calls of the table (`CalleeRow.calls Q table`) whose results
  have the result type of their row (`CalleeRow.ResultTyped`);
* `CalleeRow.resultTyped_of_relation`: this loses no call that the simulation reaches: a call of
  the table that starts in a caller state related to a Clight memory under the invariant of the
  contract route (`MpzTied`), with related and casted arguments, has a result of its row's type
  (`CalleeRow.callRunAt` and `ClightCallRunAt.resultTyped_of_relation`);
* `CalleeRow.callsTypedRefineAt`: the calls of `callsTyped Q table` refine at the function map of
  the table (`CalleeRow.callsRefineAt` restricted to them);
* `CalleeRow.withCalls Q table primitives`: the primitives `primitives` whose calls also answer
  `callsTyped Q table`;
* `CalleeRow.rowCall_resultTyped`: every call of a row's name over `withCalls Q table primitives`
  with the `Array` calls has a result of the row's type, when `primitives` has no call of the name
  and no operation of the `Array` table has it: the premise `resultTyped` of the body constructor
  `BodyReadyWith.rowCall`;
* `CalleeRow.moduleResultTyped`: every call over `withCalls Q table primitives` with the `Array`
  calls has the result type of a row with its name, when no call of `primitives` and no operation
  of the `Array` table names a row: the profile field `BodyProfile.rowResults` of the validator,
  whose node `rowCall` certifies the calls of the rows;
* `CalleeRow.callerCallRunAt`: the members of a caller module certified over
  `withCalls Q table primitives` and the join of the function maps run on Clight under the
  contracts (`ReadyCallee.closedCallRunAt_mpzTied` with the calls of `CallsRefineAt.orCalls`).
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
open CertiLean.EmitC.RuntimeRefinement

namespace CalleeRow

/-- The calls of the table `table` at the module `Q` whose results have the result type of their
row. -/
def callsTyped (Q : List (Decl .impure)) (table : List CalleeRow) (name : Name)
    (arguments : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  calls Q table name arguments state finalState result ∧ ResultTyped table name result

/-- **A call of the table that the simulation reaches has a result of its row's type.** If every
row of `table` refines under the contracts at the module `Q` over `base`, a call of the table at a
name that the function map of the table sends to `function`, from a caller state related to a
memory (`GeneratedFunctionStateRelation`) at which the invariant `MpzTied` of the contract route
holds, with arguments related to argument values that the parameter casts of `function` fix, has a
result of the result type of its row. -/
theorem resultTyped_of_relation
    {base : MpzGhost → CompCert.V318.Concrete.Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {Q : List (Decl .impure)}
    {table : List CalleeRow}
    (rows : ∀ row ∈ table,
      ContractModuleCallRefinesOver base program projectionIds Q row.function row.decl row.code)
    (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap)
    {name : Name} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (call : calls Q table name arguments state finalState result)
    {function : Clight.Function} (mapped : functions table name = some function)
    {targetLocals allocation memory argumentValues}
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals allocation
        state memory)
    (goodNow : MpzTied (MpzGhost.withWord entry entryHeap) entry allocation state memory)
    (argumentsRelated : allocation.ArgumentsRelation arguments argumentValues)
    (argumentsCasted :
      ArgumentsCasted program
        (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
          (MpzGhost.withWord entry entryHeap)) memory
        (function.parameters.map Prod.snd) argumentValues)
    (caller : Clight.Function)
    (callerTemps :
      ClightSemantics.TempEnvironment
        (clightModel program
          (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
            (MpzGhost.withWord entry entryHeap))))
    (temporary : Clight.Ident) :
    ResultTyped table name result :=
  (callRunAt rows entry entryHeap call mapped).2.resultTyped_of_relation relation goodNow
    argumentsRelated argumentsCasted caller callerTemps temporary

/-- **The typed calls of a table refine at its function map.** `CalleeRow.callsRefineAt` at the
calls of `callsTyped Q table`, which are calls of the table. -/
theorem callsTypedRefineAt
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
      (functions table) (callsTyped Q table) :=
  fun name arguments state finalState result ⟨types, call, _⟩ =>
    callsRefineAt rows outside entry entryHeap name arguments state finalState result
      ⟨types, call⟩

/-- The primitives `primitives` whose calls also answer the typed calls of the table `table` at
the module `Q`. -/
def withCalls (Q : List (Decl .impure)) (table : List CalleeRow)
    (primitives : CertiLean.Runtime.Primitives) : CertiLean.Runtime.Primitives :=
  { primitives with
    call := fun name arguments state finalState result =>
      primitives.call name arguments state finalState result ∨
        callsTyped Q table name arguments state finalState result }

/-- **A call of a row's name over the table has the row's result type.** If the first row of
`table` named `name` has the result type `type`, `primitives` has no call of `name` and no
operation of the `Array` table is named `name`, every call of `name` over
`withCalls Q table primitives` with the `Array` calls returns a value of type `type`. -/
theorem rowCall_resultTyped {Q : List (Decl .impure)} {table : List CalleeRow}
    {primitives : CertiLean.Runtime.Primitives} {name : Name} {row : CalleeRow} {type : Expr}
    (found : find table name = some row) (typed : row.decl.type = type)
    (stuck : ∀ arguments state finalState result,
      ¬ primitives.call name arguments state finalState result)
    (array : name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name) :
    ∀ arguments state finalState result,
      (withCalls Q table primitives).withArrayCalls.call name arguments state finalState result →
        GeneratedValueType result type := by
  rintro arguments state finalState result ((primitive | ⟨-, typedResult⟩) | ⟨op, rfl, -⟩)
  · exact absurd primitive (stuck _ _ _ _)
  · exact typed ▸ typedResult row found
  · exact absurd (List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op)) array

/-- **The calls over the table have the result types of the rows.** If no call of `primitives`
names a row (`named`) and no operation of the `Array` table has the name of a row (`array`), every
call over `withCalls Q table primitives` with the `Array` calls has the result type of a
declaration of the table with its name (`ModuleResultTyped` at `table.map CalleeRow.decl`): the
profile field `BodyProfile.rowResults` of the callers. -/
theorem moduleResultTyped {Q : List (Decl .impure)} {table : List CalleeRow}
    {primitives : CertiLean.Runtime.Primitives}
    (named : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → find table name = none)
    (array : ∀ row ∈ table,
      row.decl.name ∉ Source.Model.ArrayOp.all.map Source.Model.ArrayOp.name) :
    ∀ name arguments state finalState result,
      (withCalls Q table primitives).withArrayCalls.call name arguments state finalState result →
        ModuleResultTyped (table.map CalleeRow.decl) name result := by
  rintro name arguments state finalState result step ⟨d, member, named_eq⟩
  obtain ⟨row, rowMember, rfl⟩ := List.mem_map.mp member
  have found : ∃ first, find table row.decl.name = some first :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨row, rowMember, beq_self_eq_true _⟩)
  rcases step with (primitive | ⟨-, typed⟩) | ⟨op, rfl, -⟩
  · subst named_eq
    obtain ⟨first, firstFound⟩ := found
    rw [named _ _ _ _ _ primitive] at firstFound
    cases firstFound
  · subst named_eq
    obtain ⟨first, firstFound⟩ := found
    exact ⟨first.decl, List.mem_map_of_mem (List.mem_of_find?_eq_some firstFound),
      beq_iff_eq.mp (List.find?_some (p := fun row' : CalleeRow => row'.decl.name == row.decl.name)
        firstFound), typed first firstFound⟩
  · exact (array row rowMember
      (by rw [named_eq]; exact List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op))).elim

/-- **The callers of a table of contract callees run on Clight.** The members of a caller module
`P` whose bodies are certified over `withCalls Q table primitives` and the join of `functions`
with the map of the table run on Clight under the contracts: every terminating run of the body of
a member is a `ClightCallRunAt` of its function, when the calls of `primitives` refine over
`functions` (`primitive`), no call of `primitives` names a declaration of `P` (`undeclared`), every
row refines under the contracts at the module `Q` (`rows`), no
declaration of `P` is named as a row (`outside`), no call of `primitives` names a row (`named`)
and `functions` maps no row's name (`unmapped`). -/
theorem callerCallRunAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {base : MpzGhost → CompCert.V318.Concrete.Runtime.Interface} {program : CheckedProgram}
    {projectionIds : ProjectionHeaderClight.Identifiers} {Q P : List (Decl .impure)}
    {table : List CalleeRow} {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {entry : BlockAllocation} {entryHeap : CertiLean.Runtime.Heap}
    (callees :
      ∀ d ∈ P,
        Nonempty
          (ReadyCallee certified program
            (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
              (MpzGhost.withWord entry entryHeap)) projectionIds P
            ((withCalls Q table primitives).withPartialApply (GlobalInfo.ofDecls P))
            (fun name => (functions name).or (CalleeRow.functions table name)) d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    (primitive : CallsRefineAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program
      (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
        (MpzGhost.withWord entry entryHeap)) projectionIds P functions primitives.call)
    (undeclared : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (rows : ∀ row ∈ table,
      ContractModuleCallRefinesOver base program projectionIds Q row.function row.decl row.code)
    (outside : ∀ row ∈ table, ∀ d ∈ P, d.name ≠ row.decl.name)
    (named : ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → find table name = none)
    (unmapped : ∀ row ∈ table, functions row.decl.name = none)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (value : d.value = .code code)
    {function : Clight.Function}
    (mapped : (functions d.name).or (CalleeRow.functions table d.name) = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped d.params.toList arguments →
      bindParams (CertiLean.Runtime.model ((withCalls Q table primitives).closeCalls P))
          d.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model ((withCalls Q table primitives).closeCalls P)) .empty
          entryState code (.returned result bodyState) →
      ClightCallRunAt (MpzTied (MpzGhost.withWord entry entryHeap) entry) program
        (ContractLayer.extend (base (MpzGhost.withWord entry entryHeap))
          (MpzGhost.withWord entry entryHeap)) projectionIds function
        (GeneratedValueType · d.type) arguments state (Source.Model.leave state bodyState)
        result :=
  ReadyCallee.closedCallRunAt_mpzTied checkedProgramInput callees lines
    (MpzGhost.withWord_framed entry entryHeap)
    (fun name _ _ _ _ call d member => by
      rcases call with primitiveCall | ⟨⟨row, found, -⟩, _⟩
      · exact undeclared _ _ _ _ _ primitiveCall d member
      · rw [← beq_iff_eq.mp
          (List.find?_some (p := fun row : CalleeRow => row.decl.name == name) found)]
        exact outside row (List.mem_of_find?_eq_some found) d member)
    (CallsRefineAt.orCalls primitive (callsTypedRefineAt rows outside entry entryHeap)
      (fun name arguments state finalState result call => by
        simp only [CalleeRow.functions, named name arguments state finalState result call,
          Option.map_none])
      (fun _ _ _ _ _ ⟨⟨row, found, call⟩, _⟩ =>
        call.1 ▸ unmapped row (List.mem_of_find?_eq_some found)))
    member value mapped

end CalleeRow

end CertiLean.EndToEnd

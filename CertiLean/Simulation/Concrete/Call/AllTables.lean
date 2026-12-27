/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.NatCalls
public import CertiLean.Simulation.Concrete.Call.RuntimeTable
public import CertiLean.Source.Claim.AllTables

/-!
# The calls of all tables of standard externs refine

* `TablesRefineAt good program runtime projectionIds P primitives directContext caller R`: the calls
  of every table refine under `good` at one caller: those of the `Array` table, of the exported `Nat`
  functions, of the exact quotients and of every runtime table.
* `TablesRefineAt.of_closedCall`: it holds with no call, at the call relations within the closed
  calls over a call relation whose calls of the names of the tables are calls of the primitives.
* `TablesRefineAt.of_alone`: it holds over all tables when the calls of each table refine over the
  primitives with this table alone. So a theorem about one table serves the claims over all of them.
  The theorems about one table may be about the calls whose C function is one of `definitions`, those
  of one C file of the program, when the calls of the caller have their C functions there.
* `TableCallsRefineAt.of_undefined`: the calls of a table refine with no call at definitions that have
  none of its C functions; `definesAny` is the test of the definitions that the kernel evaluates.

Proof scope: none by itself. Each statement holds for every program and every caller.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.Source.Model (ArrayOp NatCallOp ExactOp CallFamily FamilyOp ForeignAnswers)

/-- A runtime call must match the erasure mask and survive the same name filter
that the counted checker applies to every full application in the body. -/
def checkedParameters (excluded : List Name) (kind : CallFamily)
    (op : kind.Op) (parameters : List (Param .impure)) : Prop :=
  parameters.map DroppedParameter = kind.dropped op ∧ kind.name op ∉ excluded

/-- **The calls of every table of standard externs refine under `good`** at the caller `caller` with
the context `directContext`, under the call relation `R`: those of the `Array` table (`arrays`), of
the exported `Nat` functions (`nats`), of the exact quotients (`exacts`) and of every runtime table
(`runtimeCalls`), each as `TableCallsRefineAt`. The foreign calls have the answers `gives`. -/
structure TablesRefineAt (gives : ForeignAnswers)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : CertiLean.Runtime.Primitives) (directContext : Direct.Context)
    (caller : Clight.Function) (R : Source.CallRel (CertiLean.Runtime.model primitives))
    (excluded : List Name := []) :
    Prop where
  arrays : TableCallsRefineAt ArrayOp.countedTable good program runtime projectionIds P primitives
    directContext caller R
  nats : NatCallsRefineAt good program runtime projectionIds P primitives directContext caller R
  exacts : TableCallsRefineAt ExactOp.table good program runtime projectionIds P primitives
    directContext caller R
  runtimeCalls : ∀ kind : CallFamily, TableCallsRefineAt (kind.table gives) good program runtime
    projectionIds P primitives directContext caller R (checkedParameters excluded kind)

/-- **No call of a table at a closed call relation.** At a call relation `R` within the closed calls
over a call relation `calls` whose calls of the name of an operation of a table are calls of
`primitives` (`within`), the calls of all tables refine with no call
(`TableCallsRefineAt.of_closedCall`). -/
theorem TablesRefineAt.of_closedCall {gives : ForeignAnswers} {excluded : List Name}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {R calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        primitives.call name arguments state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P calls
          Source.Model.enter Source.Model.leave name arguments state finalState result) :
    TablesRefineAt gives good program runtime projectionIds P primitives directContext caller R
      excluded where
  arrays := .of_closedCall (fun _ => within _) closed
  nats := .of_closedCall (T := NatCallOp.table) (fun _ => within _) closed
  exacts := .of_closedCall (fun _ => within _) closed
  runtimeCalls := fun _ => .of_closedCall (fun _ => within _) closed

/-- **A theorem about one table serves a call relation with other calls.** Let the calls of the names
of the operations of `T` in `calls` be calls of `primitives` with the table `T` (`own`). Then the
calls of `T` refine at a call relation `R` within the closed calls over `calls` (`closed`) when they
refine at every call relation within the closed calls over `primitives` with the table `T` alone
(`alone`): only the calls of the names of `T` that no declaration of `P` has matter. -/
theorem TableCallsRefineAt.of_alone {Op : Type} {T : Source.Model.CallTable Op}
    {accepts : Op → List (Param .impure) → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {R calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (own :
      ∀ op arguments state finalState result, calls (T.name op) arguments state finalState result →
        (primitives.withTable T).call (T.name op) arguments state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P calls
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (alone :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            (primitives.withTable T).call Source.Model.enter Source.Model.leave name arguments
            state finalState result) →
        TableCallsRefineAt T good program runtime projectionIds P primitives directContext caller R
          accepts definitions) :
    TableCallsRefineAt T good program runtime projectionIds P primitives directContext caller R
      accepts definitions := by
  intro _ call op named symbol outside stuck accepted member values state finalState result typed
  exact alone
    (fun name arguments state finalState result =>
      (∀ d ∈ P, d.name ≠ name) ∧ (∃ op, name = T.name op) ∧
        R name arguments state finalState result)
    (fun name _ _ _ _ ⟨outside, ⟨op, named⟩, called⟩ => by
      subst named
      exact Source.closedCall_prim (own op _ _ _ _
        (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))))
    call op named symbol outside stuck accepted member values state finalState result
    ⟨typed.1, outside, ⟨op, named⟩, typed.2⟩

/-- **The calls of all tables refine when those of each table refine alone.** At a call relation `R`
within the closed calls (`closed`) over a call relation `calls` within `primitives` with all tables
(`within`), it is enough that the calls of each table refine at every call relation within the
closed calls over `primitives` with this table alone, and only those whose C function is one of
`definitions`, when that is so for every call of `caller` at a C name of the tables (`own`). -/
theorem TablesRefineAt.of_alone {gives : ForeignAnswers} {excluded : List Name}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function} {R calls : Source.CallRel (CertiLean.Runtime.model primitives)}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (own : ∀ ⦃declaration : LetDecl .impure⦄
      (call : ErasedExternCallLet program directContext caller declaration),
        call.cName ∈ CertiLean.Runtime.Primitives.tableSymbols →
          (call.identifier, .function call.fundef) ∈ definitions)
    (within :
      ∀ name arguments state finalState result, calls name arguments state finalState result →
        (primitives.withTables gives).call name arguments state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P calls
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (arrays :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            (primitives.withTable ArrayOp.countedTable).call Source.Model.enter Source.Model.leave
            name arguments state finalState result) →
        TableCallsRefineAt ArrayOp.countedTable good program runtime projectionIds P primitives
          directContext caller R (definitions := definitions))
    (nats :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withNatCalls.call Source.Model.enter Source.Model.leave name arguments
            state finalState result) →
        NatCallsRefineAt good program runtime projectionIds P primitives directContext caller R
          definitions)
    (exacts :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            (primitives.withTable ExactOp.table).call Source.Model.enter Source.Model.leave name
            arguments state finalState result) →
        TableCallsRefineAt ExactOp.table good program runtime projectionIds P primitives
          directContext caller R (definitions := definitions))
    (runtimeCalls :
      ∀ (kind : CallFamily) (R : Source.CallRel (CertiLean.Runtime.model primitives)),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            (primitives.withTable (kind.table gives)).call Source.Model.enter Source.Model.leave name
            arguments state finalState result) →
        TableCallsRefineAt (kind.table gives) good program runtime projectionIds P primitives
          directContext caller R (checkedParameters excluded kind) definitions) :
    TablesRefineAt gives good program runtime projectionIds P primitives directContext caller R
      excluded where
  arrays := .own (.of_alone (T := ArrayOp.countedTable)
    (fun _ _ _ _ _ call => ArrayOp.alone_of_withTables (within _ _ _ _ _ call)) closed arrays)
    fun _ call op symbol => own call (symbol ▸ op.symbol_mem_tableSymbols)
  nats := .own (.of_alone (T := NatCallOp.table)
    (fun _ _ _ _ _ call => NatCallOp.alone_of_withTables (within _ _ _ _ _ call)) closed nats)
    fun _ call op symbol => own call (symbol ▸ op.symbol_mem_tableSymbols)
  exacts := .own (.of_alone (T := ExactOp.table)
    (fun _ _ _ _ _ call => ExactOp.alone_of_withTables (within _ _ _ _ _ call)) closed exacts)
    fun _ call op symbol => own call (symbol ▸ op.symbol_mem_tableSymbols)
  runtimeCalls := fun kind => .own (.of_alone (T := kind.table gives)
    (fun op _ _ _ _ call => FamilyOp.alone_of_withTables ⟨kind, op⟩ (within _ _ _ _ _ call))
    closed (runtimeCalls kind)) fun _ call op symbol =>
      own call (symbol ▸ kind.symbol_mem_tableSymbols op)

/-! ## Programs without the C functions of a table -/

/-- The test of the definitions of the program for a C function at the identifier of one of the C
names `symbols`, which the kernel evaluates on a concrete program. The identifiers are compared as
numbers (`Positive.toNat`), as `functionAt` does, so that each one is computed once. -/
def definesAny (symbols : List String) (program : CheckedProgram) : Bool :=
  program.input.definitions.any fun entry =>
    (match entry.2 with | .function _ => true | _ => false) &&
      symbols.any fun symbol =>
        (LP64ClightContext.sourceIdentifier symbol).toNat == entry.1.toNat

/-- A program that fails the test `definesAny symbols` defines no C function at the identifier of a
C name of `symbols`. -/
theorem not_mem_of_definesAny {symbols : List String} {program : CheckedProgram}
    (none : definesAny symbols program = false) {symbol : String} (listed : symbol ∈ symbols)
    {identifier : Clight.Ident} {fundef : Clight.Fundef}
    (named : LP64ClightContext.context.identifier symbol = some identifier) :
    (identifier, .function fundef) ∉ program.input.definitions := by
  intro member
  obtain rfl := Option.some.inj named.symm
  have found : definesAny symbols program = true :=
    List.any_eq_true.mpr ⟨_, member, Bool.and_eq_true_iff.mpr ⟨rfl,
      List.any_eq_true.mpr ⟨symbol, listed, beq_self_eq_true _⟩⟩⟩
  exact Bool.false_ne_true (none.symm.trans found)

/-- **No call of a table at definitions without its C functions.** When `definitions` have no C
function at the identifier of the C name `T.symbol op` of an operation `op` of the table `T`
(`undefined`), `TableCallsRefineAt` holds there in every program, at every invariant, call relation
and admission `accepts`: a `let` that calls an operation as a standard extern names a definition at
that identifier (`ErasedExternCallLet`). -/
theorem TableCallsRefineAt.of_undefined {Op : Type} {T : Source.Model.CallTable Op}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {caller : Clight.Function}
    {R : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {accepts : Op → List (Lean.Compiler.LCNF.Param .impure) → Prop}
    {definitions : List (Clight.Ident × Clight.GlobDef)}
    (undefined :
      ∀ (op : Op) (identifier : Clight.Ident) (fundef : Clight.Fundef),
        LP64ClightContext.context.identifier (T.symbol op) = some identifier →
          (identifier, .function fundef) ∉ definitions) :
    TableCallsRefineAt T good program runtime projectionIds P primitives directContext caller R
      accepts definitions := by
  intro _ call op _ symbol _ _ _ member
  exact absurd member
    (undefined op call.identifier call.fundef (symbol ▸ call.identifierResolution))

end CertiLean.CompCert.V318.Concrete.Runtime

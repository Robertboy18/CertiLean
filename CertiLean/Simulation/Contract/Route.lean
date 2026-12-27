/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Call.NatCalls
public import CertiLean.Simulation.Concrete.Call.RuntimeTable
public import CertiLean.Simulation.Concrete.Jump.Returning
public import CertiLean.Simulation.Contract.ScalarLine

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Compiler.LCNF.Basic

/-!
# The bodies of the contract route

The call knot under an invariant that the contract route closes its calls with is
`moduleCallRunAt_of_closedCall` and `callsRefineAt_closeCalls` (`Simulation/Contract/Knot.lean`).

The bodies of the contract route (`ContractLine.check excluded`, whose full applications avoid the
names `excluded`) refine by `CalleeBodyReadyWith.framedLocatedRecursive_at` at every entry premise
`good` with the laws of `TieKeeps` (kept across a step that keeps every existing block, the store
of a local, the release of the local blocks at the `return`, a change of the state at the same heap
and the allocation of a constructor) under `CallsRefineAt good`, for every list `excluded` (`[]`
included, so the body may call `Int.ofNat`); `MpzGhost.Framed.keeps` gives the laws for the tie
`MpzTied ghost entry` of every ghost with the frame law
(`CalleeBodyReady.framedLocatedRecursive_mpzTied`) and `TieKeeps.and` for two predicates at once.
`CalleeBodyReadyWith.framedLocatedRecursive_within` runs the calls of the bodies at `good` together
with a predicate of the caller worlds of the frame that the setup and the store of a call keep and
that every entry of the frame has, such as the warm caller worlds (`RootFrame.WarmWithin`).
The bodies may read ground statics of a table `pointers` placed at the root of the frame, as in
`CalleeBodyReadyWith.framedLocatedRecursive`.
`ClightCallRunAt.of_locatedRecursive` turns it into the call run of the body
(`ClightCallRunAt good`, `ReadyCallee.closedCallRunAt_at`).

The calls of the `Array` table (the constructor `arrayCall` of `CalleeBodyReadyWith`) run in the
closed calls over the primitives with the `Array` calls (`Primitives.withArrayCalls`): the route
takes their refinement under `good` as `TableCallsRefineAt Source.Model.ArrayOp.table`, which
holds with no call at the closed calls over the primitives alone
(`TableCallsRefineAt.of_closedCall`). The calls of the table of the exported `Nat` runtime
functions (the constructor `natCall`) run in the closed calls over the primitives with the `Array`
calls and the `Nat` calls (`Primitives.withNatCalls`), and the calls of the exact quotients (the
constructor `exactCall`) in the closed calls with the table `Source.Model.ExactOp.table` as well,
and the calls of one runtime table `kind.table` (the constructor `runtimeCall`; the reads of a byte
array at `.bytes`) in the closed calls with that table on top:
`CalleeBodyReadyWith.framedLocatedRecursive_withinTable` takes their refinements under `good` as
`NatCallsRefineAt`, `TableCallsRefineAt Source.Model.ExactOp.table` and
`TableCallsRefineAt kind.table`;
`CalleeBodyReadyWith.framedLocatedRecursive_within` is its instance at the closed calls with the
`Array` calls alone, where no operation of the `Nat` table, no exact quotient and no read of a byte
array has a call.
`ReadyCallee.bodiesRefineAt_of_callsExacts` gives from
`CalleeBodyReadyWith.framedLocatedRecursive_withinTable` the refinement of the bodies of a module
at one call relation, and `ReadyCallee.bodiesRefineAt_of_callsNats` the same where no exact
quotient has a call. `ReadyCallee.bodiesRefineAt_withNatCalls` gives the refinement of the bodies
at the primitives with the `Nat` calls (`BodiesRefineAtEntries` at `primitives.withNatCalls`) when
the function map has no name of that table, and `ReadyCallee.bodiesRefineAt_withExacts` the same
at the primitives with the exact quotients (`primitives.withTable Source.Model.ExactOp.table`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge

/-- `CallResultType.externType?` has no entry at the name of an operation of the `Array` table,
so `CallResultType.checkExtern` accepts none of them. -/
theorem CallResultType.externType?_arrayOp (op : Source.Model.ArrayOp) :
    CallResultType.externType? op.name = none := by
  cases op <;> decide +kernel

/-- `CallResultType.externType?` has no entry at the name of an exact quotient, so
`CallResultType.checkExtern` accepts none of them. -/
theorem CallResultType.externType?_exactOp (op : Source.Model.ExactOp) :
    CallResultType.externType? op.name = none := by
  cases op <;> decide +kernel

/-- `CallResultType.externType?` has no entry at the name of a read of a byte array, so
`CallResultType.checkExtern` accepts none of them. -/
theorem CallResultType.externType?_byteArrayOp (op : Source.Model.ByteArrayOp) :
    CallResultType.externType? op.name = none := by
  cases op <;> decide +kernel

/-- The primitive return checker accepts none of the runtime table declarations. -/
theorem CallResultType.externType?_runtimeOp (kind : Source.Model.RuntimeTable) (op : kind.Op) :
    CallResultType.externType? (kind.table.name op) = none := by
  cases kind with
  | bytes => exact CallResultType.externType?_byteArrayOp op
  | floats => change Source.Model.FloatOp at op; cases op <;> decide +kernel
  | writes =>
    change Source.Model.ByteWriteOp at op
    cases op with
    | read op => exact CallResultType.externType?_byteArrayOp op
    | getBang | empty | push | copySlice => decide +kernel
  | numbers =>
    change Source.Model.NumberOp at op
    cases op with
    | toInt kind => cases kind <;> decide +kernel
    | ofNatLT w => rcases w with (_ | _ | _ | _ | _) | _ | _ <;> decide +kernel
    | mixHash w => cases w <;> decide +kernel
    | platformFlag q => cases q <;> decide +kernel
    | constant q => cases q <;> decide +kernel
    | _ => decide +kernel
  | ip =>
    change Source.Model.IPOp at op
    cases op with
    | parse p | render p => cases p <;> decide +kernel
  | scalars => change Source.Model.ScalarOp at op; cases op <;> decide +kernel
  | names => change Source.Model.NameOp at op; cases op <;> decide +kernel
  | panics => change Source.Model.PanicOp at op; cases op; decide +kernel
  | arrayMarks => change Source.Model.ArrayHeaderOp at op; cases op <;> decide +kernel
  | allocations =>
    change Source.Model.FreshCall at op
    cases op with
    | floatArray => decide +kernel
    | build q => cases q <;> decide +kernel
  | owners => change Source.Model.OwnedOp at op; cases op <;> decide +kernel
  | promises => change Source.Model.PromiseOp at op; cases op <;> decide +kernel
  | waits => change Source.Model.WaitOp at op; cases op <;> decide +kernel
  | refs =>
    change Source.Model.RefOp at op
    cases op with
    | make k => cases k <;> decide +kernel
    | get | swap | take | put | token => decide +kernel
  | stringWrites => change Source.Model.StringWriteOp at op; cases op <;> decide +kernel
  | freshBytes => change Source.Model.FreshBytesOp at op; cases op <;> decide +kernel
  | stringTests => change Source.Model.StringTestOp at op; cases op <;> decide +kernel

/-- The foreign calls also lie outside the primitive return checker. -/
theorem CallResultType.externType?_familyOp (kind : Source.Model.CallFamily) (op : kind.Op) :
    CallResultType.externType? (kind.name op) = none := by
  cases kind with
  | fixed k => exact externType?_runtimeOp k op
  | foreign row =>
    exact Option.isNone_iff_eq_none.mp (Source.Model.ForeignOp.check
      (p := fun c => (CallResultType.externType? c.name).isNone) (by decide +kernel) row)

/-- `CallResultType.of_checkExtern` over the primitives with the `Array` calls: a name that
`CallResultType.checkExtern` accepts is not the name of an operation of the table
(`CallResultType.externType?_arrayOp`), so its closed calls are those over `primitives`. -/
theorem CallResultType.of_checkExtern_withArrayCalls {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {name : Name} {type : Expr}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (checked : CallResultType.checkExtern P name type = true)
    (externCalls :
      ∀ arguments state finalState result,
        primitives.call name arguments state finalState result →
          Source.Model.Prim name arguments state finalState result)
    (call :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P
        primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments state
        finalState result) :
    GeneratedValueType result type := by
  rcases Source.closedCall_cases call with (primitive | ⟨op, rfl, -⟩) | ⟨d, member, named, -⟩
  · exact CallResultType.of_prim checked (externCalls _ _ _ _ primitive)
  · simp [Source.Model.ArrayOp.table, CallResultType.checkExtern,
      CallResultType.externType?_arrayOp] at checked
  · rw [CallResultType.checkExtern, Bool.and_eq_true] at checked
    have undeclared := List.all_eq_true.mp checked.1 d member
    simp [named] at undeclared

/-- Calls that refine under `good` (`CallsRefineAt`) refine under `good` together with the trivial
predicate of the caller worlds. -/
theorem CallsRefineAt.and_true
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {calls :
      Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
        CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (refines : CallsRefineAt good program runtime projectionIds P functions calls) :
    CallsRefineAt (fun allocation state memory => good allocation state memory ∧ True)
      program runtime projectionIds P functions calls :=
  fun name arguments state finalState result typed function mapped =>
    let ⟨kept, run⟩ := refines name arguments state finalState result typed function mapped
    ⟨kept, fun reserved allocation memory argumentValues caller callerLocals callerTemps
        continuation temporary relation holds valid related casted =>
      let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
          finalHolds, valueRelated, resultTyped⟩ :=
        run reserved allocation memory argumentValues caller callerLocals callerTemps
          continuation temporary relation holds.1 valid related casted
      ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        ⟨finalHolds, trivial⟩, valueRelated, resultTyped⟩⟩

namespace CalleeBodyReadyWith

/--
**The framed simulation of a certified body at a kept entry premise.** For every certified body
(`CalleeBodyReadyWith … false pointers cells`: no nonpersistent increment, ground reads of the table
`pointers` and once reads of the table `cells`) that passes
`ScalarLine.line (ScalarLine.value heap excluded checked)` for some lists `checked` and `excluded` (`[]` included) and every predicate `good` of the world,
the source state and the memory with the laws of `TieKeeps` and `KeepsBox` for `heap`.
The conclusion is `LocatedRecursiveWith` at the root
frame of `FramedLocatedRecursive`,
no source invariant, the entry premise `good` and the result relation `ResultRelationAt good` (the
returned world still satisfies `good`: the release of the local blocks at the `return` keeps it by
`TieKeeps.freeList`), under every call relation `R` contained in the closed calls of `P` over
`primitives` with the `Array` calls, the `Nat` calls, the exact quotients and the reads of a byte
array (`Primitives.withArrayCalls`, `Primitives.withNatCalls`, `Primitives.withTable`) whose
typed calls refine under `good` together with a predicate `within` of the caller worlds of the
frame (`CallsRefineAt`), whose calls of the operations of the `Array` table and of the table of
the exported `Nat` runtime functions refine under `good` (`TableCallsRefineAt`,
`NatCallsRefineAt`) and whose calls of a name of `functions` that no
declaration of `P` has are calls of `primitives` with the `Array` calls (`rows`: so no row call is a
call of the `Nat` table). The
calls of a declaration of `P` (by `refined`, with the result type of the called declaration,
`CallResultType.of_checkModule`) and the extern calls are
`LocatedRecursiveWith.callLetAt_of_lowering` at `good` and `within`: the argument setup keeps
every existing block (`TieKeeps.preserve`, `withinExisting`), the store of the result assigns the
block of a local of `targetLocals` (`TieKeeps.write`, `withinAssign`) and every located entry of
the frame has `within` (`withinEntry`, `LocatedRecursiveWith.change_entryPremise`);
these cases do not use the names of `ContractLine.checkValue`, so `Int.ofNat` and the declarations
of `P` may be called when `checked` does not list them (the module route checks its bodies at
`checked := []`). The other `let`s of the line keep the source heap and assign the destination
local after a call that keeps every existing block, so they keep `good` by the same two laws (the
boxed scalars, `◾` and the constructors with no field: `LocatedRecursiveWith.boxedScalarLet_at`);
the arms of an `if` start at the entry of the `cases` block. A once read of an entry
`(c, type, slot, cell)` of `cells` is the warm path of the once function
(`LocatedRecursiveWith.onceReadLet_entryPremise` at `good`: the call keeps every existing block and
the store assigns a local block), from the premises of `CalleeBodyReadyWith.framedLocatedRecursive`:
the value of `c` has the type `type` (`valueTyped`), its cell is filled with it at the root
(`filled`) and every call of `c` under `R` keeps the state and returns it (`onceReads`). A ground
read of an entry `(g, identifier)` of `pointers` is
`LocatedRecursiveWith.groundReadLetStep_entryPremise` at `good` (the store assigns a local block,
`TieKeeps.write`), from the premises of
`CalleeBodyReadyWith.framedLocatedRecursive`: the table with the values `staticValue` is placed at
the root at the signatures of the context of `callee` (`placed`, `StaticValues.PlacedAt`) and
every call of `g` under `R` keeps the state and returns the value of `g` (`reads`); a scalar
ground read of such an entry is `LocatedRecursiveWith.scalarGroundReadLetStep_entryPremise` at
`good` from the same premises; the bodies with no ground read take the empty table
(`StaticValues.placed_nil`). A persistent increment keeps the world, the state and the memory
(`LocatedRecursiveWith.persistentInc_entryPremise`); a reference constructor keeps the block of
every allocated source address (`LocatedRecursiveWith.referenceConstructorLet_at`). A call of an
operation `op` of the `Array` table is `LocatedRecursiveWith.presentCallLetAt_of_lowering` at the
values at the present parameters (`TableCallsRefineAt`), whose result has the type of the step of
`op` (`Source.Model.CallTable.step_of_closedCall`, no name of the `Nat` table is one of the `Array`
table: `Source.Model.CallTable.closedCall_of_withTable`); a call of an operation `op` of the
`Nat` table is the same at `NatCallsRefineAt`, whose result has the type of the step of `op`
(`Source.Model.CallTable.step_of_closedCall`), and a call of an exact quotient `op` is the same at
`TableCallsRefineAt Source.Model.ExactOp.table` (no exact name is a name of the `Array` table or of
the `Nat` table: `Source.Model.ExactOp.call_of_withNatCalls`). The last layer contains the selected
runtime table. Each step there has the symbol and dropped parameters of its certificate, even for
a shared entry (`TableCallsRefineAt.familyOp`); an extern that
`CallResultType.checkExtern` accepts is not an operation of the four tables
(`CallResultType.closedCall_of_checkExtern_table`, `CallResultType.closedCall_of_checkExtern`,
`CallResultType.of_checkExtern_withArrayCalls`). A call of a declaration of `P` at its void
parameters (`ordinaryMemberCall`) is `LocatedRecursiveWith.ordinaryCallLetAt` at `good` and `within`
by the same laws, from the typed calls of `R` that refine from the arguments that the C functions
take (`entries`).
`CalleeBodyReadyWith.framedLocatedRecursive_within` is the instance at the closed calls over
`primitives` with the `Array` calls alone,
`CalleeBodyReadyWith.framedLocatedRecursive_at` the one at the trivial predicate `within` and
`CalleeBodyReadyWith.framedLocatedRecursive_mpzTied` the one at the tie of a ghost with the frame
law (`MpzGhost.Framed.keeps`); the warm caller worlds of the frame (`RootFrame.WarmWithin`) have the
laws of `within` (`RootFrame.WarmWithin.existing`, `RootFrame.WarmWithin.assign`).
-/
theorem framedLocatedRecursive_withinTable (kind : Source.Model.RuntimeTable)
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          ((primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).withTable
            kind.table).call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    {heap : Bool} (boxes : LocatedRecursiveWith.KeepsBox projectionIds good heap)
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refined :
      CallsRefineAt (fun allocation state memory =>
          good allocation state memory ∧ within allocation state memory)
        program runtime projectionIds P functions R)
    {checked : List (Decl .impure)}
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun
              (ClightCallRunAt (fun allocation state memory =>
                  good allocation state memory ∧ within allocation state memory)
                program runtime projectionIds) P name function resultTyped arguments state
              finalState result) P
        functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table good program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (nats :
      NatCallsRefineAt good program runtime projectionIds P primitives callee.directContext
        callee.lowered.function R)
    (exacts :
      TableCallsRefineAt Source.Model.ExactOp.table good program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (tableRuns :
      TableCallsRefineAt kind.table good program runtime projectionIds P
        primitives callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false pointers cells false false code)
    {excluded : List Name}
    (line : ScalarLine.line (ScalarLine.value heap excluded checked) code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (withinExisting :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          within allocation state memory → within laterAllocation laterState laterMemory)
    (withinAssign :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
        ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
        ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
        targetLocals identifier = some (block, localType) →
          Memory.assignLocation composites type memory block offset bitfield value =
            some laterMemory →
          within allocation state memory → within allocation laterState laterMemory)
    (withinEntry :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          within allocation state memory) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt good program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [good] := by
  have namesNodup : (program.input.definitions.map Prod.fst).Nodup := by
    rw [checkedProgramInput]
    exact certified.definitionNamesNodup
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  induction ready generalizing executionContinuation with
  | «return» fvarId =>
      exact LocatedRecursiveWith.returnLocal_at (fvarId := fvarId)
        (fun _ _ _ _ relation freedEquation tied =>
          keeps.freeList tied relation (fun _ member => localBlock_of_mem_blocksOfLocals member)
            freedEquation)
        returnsReady.returned
  | unreachable type header =>
      exact LocatedRecursiveWith.unreachable_at (certified := certified)
        (primitives := { primitives with call := R })
        (functionDeclaration := callee.declaration)
        ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header type
  | erased boxHeader literalRefinement valueShape objectType _ nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      exact LocatedRecursiveWith.boxedScalarLet_at (certified := certified)
        (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
        keeps ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
        literalRefinement (.of_erased valueShape) (by decide) objectType
        (nextRecursive line.2 returnsReady.letDecl_next)
  | scalarConstructor boxHeader literalRefinement valueShape scalar fit objectType _
      nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      exact LocatedRecursiveWith.boxedScalarLet_at (certified := certified)
        (primitives := { primitives with call := R }) (functionDeclaration := callee.declaration)
        keeps ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
        literalRefinement (by rw [valueShape]; exact .constructor scalar) fit objectType
        (nextRecursive line.2 returnsReady.letDecl_next)
  | natural literalHeader literalRefinement valueShape range objectType _ nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      have next := nextRecursive line.2 returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed _ rootExtension preserved execution =>
          LocatedEntryRelation.naturalLetSimulation
            (certified := certified) (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration)
            ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
            literalRefinement valueShape range objectType located typed execution
            fun edge _ childTyped nextExecution =>
              next.elim_entryPremise premises edge.child
                (keeps.write
                  (keeps.preserve tied located.entry.invariant.state.runtime
                    edge.execution.targetExecution.allocationExtension
                    edge.execution.targetExecution.callPreservation)
                  edge.child.entry.invariant.state
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                childTyped trivial
                (rootExtension.trans edge.execution.targetExecution.allocationExtension)
                ((preserved.existing premises
                    edge.execution.targetExecution.callPreservation).assignLocation
                  premises edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult)
                nextExecution
  | scalarLiteral literalRefinement valueShape scalarLiteral _ nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      have next := nextRecursive line.2 returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed _ rootExtension preserved execution =>
          LocatedEntryRelation.scalarLiteralLetSimulation
            (certified := certified) (primitives := { primitives with call := R })
            (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
            valueShape scalarLiteral located typed execution
            fun edge _ childTyped nextExecution =>
              next.elim_entryPremise premises edge.child
                (keeps.write tied edge.child.entry.invariant.state
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment)
                childTyped trivial rootExtension
                (preserved.assignLocation premises
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment)
                nextExecution
  | @box _ _ sourceType _ includes scalarBoxHeader boxingRefinement littleEndian valueShape _
      nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      have allowed : (taggedBoxType? sourceType || heap) = true := by
        simpa [ScalarLine.value, valueShape] using line.1
      exact LocatedRecursiveWith.boxStep (certified := certified) (nextInvariant := none)
        (primitives := { primitives with call := R }) boxes keeps.write includes
        scalarBoxHeader checkedProgramInput callee.functionNames
        ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian valueShape allowed
        (fun _ _ _ _ _ => trivial) (nextRecursive line.2 returnsReady.letDecl_next)
  | constructor includes setterHeader valueShape reference _ nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      exact LocatedRecursiveWith.referenceConstructorLet_at (certified := certified)
        (functionDeclaration := callee.declaration) keeps includes checkedProgramInput
        directContext_eq callee.functionNames setterHeader valueShape reference
        (nextRecursive line.2 returnsReady.letDecl_next)
  | @constructorSetters declaration next _ _ includes _ setterHeader _ _ valueShape reference _
      nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      have strip_eq : ScalarSetChain.strip declaration.fvarId next = next :=
        ScalarLine.strip line.2
      rw [strip_eq] at nextRecursive
      exact LocatedRecursiveWith.referenceConstructorLet_at (certified := certified)
        (functionDeclaration := callee.declaration) keeps includes checkedProgramInput
        directContext_eq callee.functionNames setterHeader valueShape reference
        (nextRecursive line.2 returnsReady.letDecl_next)
  | projection projectionIds_eq certificate composites_eq valueShape objectType _
      nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      subst projectionIds_eq
      have next := nextRecursive line.2 returnsReady.letDecl_next
        (executionContinuation := executionContinuation)
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed _ rootExtension preserved execution =>
          LocatedEntryRelation.projectionLetSimulation
            (primitives := { primitives with call := R }) certificate composites_eq
            callee.functionNames compatibility valueShape objectType located typed execution
            fun outcome _ _ _ preservation childLocated childTyped nextExecution =>
              next.elim_entryPremise premises childLocated
                (keeps.write
                  (keeps.preserve tied located.entry.invariant.state.runtime
                    outcome.allocationExtension preservation)
                  childLocated.entry.invariant.state outcome.destinationLookup
                  outcome.assignment)
                childTyped trivial (rootExtension.trans outcome.allocationExtension)
                ((preserved.existing premises preservation).assignLocation
                  (assignedMemory := outcome.finalMemory) premises outcome.destinationLookup
                  outcome.assignment)
                nextExecution
  | unboxUInt32 _ _ _ valueShape | unboxNarrow _ _ _ valueShape =>
      simp [ScalarLine.line, ScalarLine.value, ContractLine.checkValue, valueShape] at line
  | call call notTail parameterTypes variables resultType _ nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      exact
        (LocatedRecursiveWith.callLetAt_of_lowering (invariant := none)
          (good := fun allocation state memory =>
            good allocation state memory ∧ within allocation state memory)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserve tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.write tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          call.toCallLetTarget (refined.callLetRefinesAt _) notTail
          (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ _ _ result _ => CallResultType.of_checkModule resultType result)
          trivial
          ((nextRecursive line.2 returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | externCall call notTail parameterTypes variables externCalls resultType _ nextRecursive =>
      simp only [ScalarLine.line, ScalarLine.value, ContractLine.checkValue, call.value_eq, Bool.and_eq_true,
        Bool.not_eq_true'] at line
      exact
        (LocatedRecursiveWith.callLetAt_of_lowering (invariant := none)
          (good := fun allocation state memory =>
            good allocation state memory ∧ within allocation state memory)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserve tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.write tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          call.toCallLetTarget (refined.callLetRefinesAt _) notTail
          (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
              argumentsLowering fresh
            obtain rfl : surfaceArguments = call.surfaceArguments :=
              Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
            exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
          (fun _ _ _ _ called _ =>
            CallResultType.of_checkExtern_withArrayCalls resultType externCalls
              (CallResultType.closedCall_of_checkExtern resultType
                (CallResultType.closedCall_of_checkExtern_table (T := Source.Model.ExactOp.table)
                  CallResultType.externType?_exactOp resultType
                  (CallResultType.closedCall_of_checkExtern_table
                    (T := kind.table) (CallResultType.externType?_runtimeOp kind)
                    resultType (closed _ _ _ _ _ called)))))
          trivial
          ((nextRecursive line.2 returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | persistentInc _ nextRecursive =>
      simp only [ScalarLine.line, Bool.true_and] at line
      exact LocatedRecursiveWith.persistentInc_entryPremise
        (nextRecursive line returnsReady.increment_next)
  | persistentDec => simp [ScalarLine.line] at line
  | scalarIf discriminantType route armsReady armsRecursive =>
      simp only [ScalarLine.line] at line
      exact LocatedRecursiveWith.intro_entryPremise
        fun premises located tied typed _ rootExtension preserved execution => by
          obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
          exact LocatedEntryRelation.scalarIfSimulation shape compatibility discriminantType
            (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
            located typed execution fun alternative member _ armLocated armExecution =>
              (armsRecursive alternative member
                  (ScalarLine.of_arm line alternative member)
                  (returnsReady.alternative member)).elim_entryPremise premises armLocated tied
                typed trivial rootExtension preserved armExecution
  | scalarSwitch route lookup byte armsReady armsRecursive =>
      simp only [ScalarLine.line] at line
      apply LocatedRecursiveWith.scalarSwitch_entryPremise route lookup byte
        (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
      intro alternative member armContinuation same
      have arm := armsRecursive alternative member (executionContinuation := armContinuation)
        (ScalarLine.of_arm line alternative member)
        (returnsReady.alternative member)
      rwa [same] at arm
  | inc counted_eq | pap counted_eq => exact absurd counted_eq Bool.false_ne_true
  | groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal _ nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      exact LocatedRecursiveWith.groundReadLetStep_entryPremise
        (frame := some ⟨reserved, rootMemory, returnType⟩) (invariant := none)
        (nextInvariant := none)
        (statics := ⟨pointers, staticValue⟩) valueShape objectType notCurrent infoRequired
        callMode referenceMode parameters signatureObject identifierResolution notLocal member
        placed (reads _ member)
        (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ _ execution relation tied =>
          keeps.write tied relation execution.destinationLookup execution.assignment)
        (nextRecursive line.2 returnsReady.letDecl_next)
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution notLocal onceMember separated stateOffset initDefined _
      nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      obtain ⟨_, initSymbol⟩ :=
        Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
          program.input.definitions _ initDefined
      exact LocatedRecursiveWith.onceReadLet_entryPremise (invariant := none)
        (premise := good) valueShape (valueTyped _ member)
        surfaceEmission slotLowering readName notCurrent infoRequired callMode referenceMode
        parameters onceResolution cellIdentifiers slotResolution cellResolution initResolution
        notLocal namesNodup onceMember separated stateOffset (filled member initSymbol)
        (onceReads _ member) trivial
        (fun _ _ _ _ _ relation extension preservation tied =>
          keeps.preserve tied relation.runtime extension preservation)
        (fun _ _ _ _ _ outcome tied =>
          keeps.write tied outcome.finalRelation outcome.destinationLookup outcome.assignment)
        (nextRecursive line.2 returnsReady.letDecl_next)
  | arrayCall op call named symbol notTail outside stuck dropped variables resultTyped _
      nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      exact
        LocatedRecursiveWith.presentCallLetAt_of_lowering (invariant := none) (pre := good)
          (post := good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserve tied relation.runtime extension preserved)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            keeps.write tied outcome.finalRelation outcome.destinationLookup outcome.assignment)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => arrays call op named symbol outside stuck dropped call.member _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.CallTable.step_of_closedCall (T := Source.Model.ArrayOp.table) named
                outside stuck
                (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.NatCallOp.table)
                  outside (fun op' same => op'.name_ne_arrayOp op (same.trans named))
                  (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.ExactOp.table)
                    outside (fun op' same => op'.name_ne_arrayOp op (same.trans named))
                    (Source.Model.CallTable.closedCall_of_withTable
                      (T := kind.table) outside
                      (fun op' same => (kind.name_outside op').2.1
                        ((show kind.table.name op' = op.name from same.trans named) ▸
                          List.mem_map_of_mem (Source.Model.ArrayOp.mem_all op)))
                      (closed _ _ _ _ _ called))))))
          trivial (nextRecursive line.2 returnsReady.letDecl_next)
  | selfTail allowed => exact absurd allowed Bool.false_ne_true
  | scalarGroundRead member valueShape surfaceEmission slotLowering notCurrent infoRequired
      callMode referenceMode parameters signature identifierResolution notLocal _
      nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      exact LocatedRecursiveWith.scalarGroundReadLetStep_entryPremise
        (frame := some ⟨reserved, rootMemory, returnType⟩) (invariant := none)
        (nextInvariant := none)
        (statics := ⟨pointers, staticValue⟩) valueShape surfaceEmission slotLowering notCurrent
        infoRequired callMode referenceMode parameters signature identifierResolution notLocal
        member placed (reads _ member)
        (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ _ execution relation tied =>
          keeps.write tied relation execution.destinationLookup execution.assignment)
        (nextRecursive line.2 returnsReady.letDecl_next)
  | rowCall call notTail outside variables resultTyped _ nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      exact
        (LocatedRecursiveWith.callLetAt_of_lowering (invariant := none)
          (good := fun allocation state memory =>
            good allocation state memory ∧ within allocation state memory)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserve tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.write tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          call.toCallLetTarget (refined.callLetRefinesAt _) notTail
          (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _ (rows call.functionLookup outside called))
          trivial
          ((nextRecursive line.2 returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | selfTailBuffered allowed => exact absurd allowed Bool.false_ne_true
  | isShared counted_eq | setTag counted_eq | objectSet counted_eq => exact absurd counted_eq Bool.false_ne_true
  | checkedDec allowed | mixedDec allowed | externalDec allowed | apply allowed =>
      exact absurd allowed Bool.false_ne_true
  | ordinaryMemberCall call found internal notTail parameterTypes variables declared mask
      resultType caller other _ nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      have outside : ∀ c ∈ checked, c.name ≠ call.name := fun c member named => by
        have value := line.1
        rw [call.value_eq] at value
        have hit : (checked.any fun d => d.name == call.name) = true :=
          List.any_eq_true.mpr ⟨c, member, by simp [named]⟩
        simp [ScalarLine.value, ContractLine.checkValue, hit] at value
      exact
        (LocatedRecursiveWith.ordinaryCallLetOn (invariant := none)
          (precondition := fun name _ _ => ∀ c ∈ checked, c.name ≠ name)
          (good := fun allocation state memory =>
            good allocation state memory ∧ within allocation state memory)
          (primitives := { primitives with call := R })
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            ⟨keeps.preserve tied.1 relation.runtime extension preserved,
              withinExisting extension preserved tied.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            ⟨keeps.write tied.1 outcome.finalRelation outcome.destinationLookup
                outcome.assignment,
              withinAssign outcome.destinationLookup outcome.assignment tied.2⟩)
          entries call found internal notTail parameterTypes variables declared mask resultType
          (fun _ _ _ _ => outside) trivial
          ((nextRecursive line.2 returnsReady.letDecl_next).change_entryPremise
            fun _ _ _ _ _ _ tied => tied.1)).change_entryPremise
          fun _ _ _ premises extension preserved tied =>
            ⟨tied, withinEntry premises extension preserved⟩
  | natCall op call named symbol notTail outside stuck present variables resultTyped _
      nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      exact
        LocatedRecursiveWith.presentCallLetAt_of_lowering (invariant := none) (pre := good)
          (post := good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserve tied relation.runtime extension preserved)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            keeps.write tied outcome.finalRelation outcome.destinationLookup outcome.assignment)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => nats call op named symbol outside stuck present call.member _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.CallTable.step_of_closedCall (T := Source.Model.NatCallOp.table)
                (p := primitives.withArrayCalls) named outside
                (fun _ _ _ _ withArrays =>
                  stuck _ _ _ _ (named ▸ op.call_of_withArrayCalls (named ▸ withArrays)))
                (Source.Model.CallTable.closedCall_of_withTable (T := Source.Model.ExactOp.table)
                  outside (fun op' same => op'.name_ne_natCallOp op (same.trans named))
                  (Source.Model.CallTable.closedCall_of_withTable
                    (T := kind.table) outside
                    (fun op' same => (kind.name_outside op').2.2.1
                      ((show kind.table.name op' = op.name from same.trans named) ▸
                        List.mem_map_of_mem (Source.Model.NatCallOp.mem_all op)))
                    (closed _ _ _ _ _ called)))))
          trivial (nextRecursive line.2 returnsReady.letDecl_next)
  | presentedPrimitiveCall allowed => exact absurd allowed Bool.false_ne_true
  | exactCall op call named symbol notTail outside stuck dropped variables resultTyped _
      nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      exact
        LocatedRecursiveWith.presentCallLetAt_of_lowering (invariant := none) (pre := good)
          (post := good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserve tied relation.runtime extension preserved)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            keeps.write tied outcome.finalRelation outcome.destinationLookup outcome.assignment)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => exacts call op named symbol outside stuck dropped call.member _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (Source.Model.CallTable.step_of_closedCall (T := Source.Model.ExactOp.table)
                (p := primitives.withArrayCalls.withNatCalls) named outside
                (fun _ _ _ _ withNats =>
                  stuck _ _ _ _ (Source.Model.ExactOp.call_of_withNatCalls named withNats))
                (Source.Model.CallTable.closedCall_of_withTable
                  (T := kind.table) outside
                  (fun op' same => (kind.name_outside op').2.2.2.1 (by
                    rw [show kind.table.name op' = op.name from same.trans named]
                    cases op <;> simp))
                  (closed _ _ _ _ _ called))))
          trivial (nextRecursive line.2 returnsReady.letDecl_next)
  | runtimeCall row call named symbol notTail outside stuck dropped variables resultTyped _
      nextRecursive =>
      simp only [ScalarLine.line, Bool.and_eq_true] at line
      obtain ⟨runs, step⟩ := TableCallsRefineAt.familyOp kind .none (fun _ _ => id) tableRuns closed row
        call named symbol outside stuck dropped
      exact
        LocatedRecursiveWith.presentCallLetAt_of_lowering (invariant := none) (pre := good)
          (post := good)
          (fun _ _ _ _ _ relation _ _ extension _ preserved tied =>
            keeps.preserve tied relation.runtime extension preserved)
          (fun _ _ _ _ _ _ _ outcome _ _ tied =>
            keeps.write tied outcome.finalRelation outcome.destinationLookup outcome.assignment)
          call.toPresentLetTarget
          (fun _ _ _ _ _ => runs _ _ _ _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun destination _ _ _ emission _ lowering fresh =>
            call.callLowering destination emission lowering fresh)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _ _ (step _ _ _ _ called))
          trivial (nextRecursive line.2 returnsReady.letDecl_next)

/--
**The framed simulation of a certified body at a kept entry premise, with the `Array` calls.**
`CalleeBodyReadyWith.framedLocatedRecursive_withinTable` at the byte-read table and a call relation
`R` contained in the closed calls of `P` over `primitives` with the `Array` calls (`Primitives.withArrayCalls`): each of
them is a closed call with the `Nat` calls, the exact quotients and the reads of a byte array as
well (`Source.closedCall_of_le`), no operation of the table of the exported `Nat` runtime
functions, no exact quotient and no read of a byte array has a call there
(`TableCallsRefineAt.of_closedCall` at `Source.Model.NatCallOp.call_of_withArrayCalls`, at
`Source.Model.ExactOp.call_of_withNatCalls` and at `Source.Model.ByteArrayOp.call_of_withExacts`),
and a call of a name that no declaration of `P`
has is a call of `primitives` with the `Array` calls (`Source.prim_of_closedCall_outside`).
-/
theorem framedLocatedRecursive_within
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    {within : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (refined :
      CallsRefineAt (fun allocation state memory =>
          good allocation state memory ∧ within allocation state memory)
        program runtime projectionIds P functions R)
    {checked : List (Decl .impure)}
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun
              (ClightCallRunAt (fun allocation state memory =>
                  good allocation state memory ∧ within allocation state memory)
                program runtime projectionIds) P name function resultTyped arguments state
              finalState result) P
        functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table good program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false pointers cells false false code)
    {excluded : List Name}
    (line : ContractLine.check excluded checked code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (withinExisting :
      ∀ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃state laterState : CertiLean.Runtime.State⦄ ⦃memory laterMemory : Memory.State⦄,
        allocation.Extends laterAllocation → memory.PreservesExistingBlocks laterMemory →
          within allocation state memory → within laterAllocation laterState laterMemory)
    (withinAssign :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state laterState : CertiLean.Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃composites : CompositeEnvironment⦄
        ⦃identifier : Clight.Ident⦄ ⦃block : Block⦄ ⦃localType type : Clight.CType⦄
        ⦃offset : Offset⦄ ⦃bitfield : Bitfield⦄ ⦃value : Value⦄,
        targetLocals identifier = some (block, localType) →
          Memory.assignLocation composites type memory block offset bitfield value =
            some laterMemory →
          within allocation state memory → within allocation laterState laterMemory)
    (withinEntry :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
        ⦃memory : Memory.State⦄,
        RootFrame.Premises (some ⟨reserved, rootMemory, returnType⟩) targetLocals
            rootAllocation →
          rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          within allocation state memory) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt good program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [good] :=
  framedLocatedRecursive_withinTable .bytes checkedProgramInput baseContext_eq
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ withArrays => Or.inl (Or.inl (Or.inl withArrays)))
        (closed _ _ _ _ _ called))
    keeps (.tagged keeps.preserve) refined entries arrays
    (TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
      (fun op _ _ _ _ withArrays => op.call_of_withArrayCalls withArrays) closed)
    (TableCallsRefineAt.of_closedCall
      (fun op _ _ _ _ withArrays =>
        Source.Model.ExactOp.call_of_withNatCalls (op := op) rfl (Or.inl withArrays))
      closed)
    (TableCallsRefineAt.of_closedCall
      (fun op _ _ _ _ withArrays =>
        Source.Model.ByteArrayOp.call_of_withExacts (op := op) rfl (Or.inl (Or.inl withArrays)))
      closed)
    (fun _ _ _ _ _ _ _ outside called =>
      Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
    ready (ScalarLine.of_checked line) returnsReady placed reads valueTyped filled onceReads
    withinExisting withinAssign withinEntry

/-- `CalleeBodyReadyWith.framedLocatedRecursive_within` at the trivial predicate `within` of the
caller worlds: the typed calls of `R` refine under `good` alone. -/
theorem framedLocatedRecursive_at
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (refined : CallsRefineAt good program runtime projectionIds P functions R)
    {checked : List (Decl .impure)}
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
              resultTyped arguments state finalState result) P
        functions R)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table good program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false pointers cells false false code)
    {excluded : List Name}
    (line : ContractLine.check excluded checked code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt good program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [good] :=
  framedLocatedRecursive_within checkedProgramInput baseContext_eq closed keeps
    (within := fun _ _ _ => True) refined.and_true
    (entries.imp fun _ _ _ _ _ _ _ ran outside =>
      (ran outside).imp fun _ run => run.of_good (fun _ _ _ holds => holds.1) fun _ _ _ holds =>
        ⟨holds, trivial⟩)
    arrays ready line returnsReady placed reads valueTyped filled onceReads (by intros; trivial)
    (by intros; trivial) (by intros; trivial)

/-- `CalleeBodyReadyWith.framedLocatedRecursive_at` at the tie `MpzTied ghost entry` of a ghost
with the frame law (`MpzGhost.Framed.keeps`) and the closed calls over `primitives`, where no call
of the `Array` table runs (`Source.Model.closedCall_withArrayCalls`,
`TableCallsRefineAt.of_closedCall`). -/
theorem framedLocatedRecursive_mpzTied
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : JoinedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (refined : CallsRefineAt (MpzTied ghost entry) program runtime projectionIds P functions R)
    {checked : List (Decl .impure)}
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun (ClightCallRunAt (MpzTied ghost entry) program runtime projectionIds) P
              name function resultTyped arguments state finalState result)
        P functions R)
    {code : Code .impure}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false [] cells false false code)
    {excluded : List Name}
    (line : ContractLine.check excluded checked code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })}
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (MpzTied ghost entry) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [MpzTied ghost entry] :=
  framedLocatedRecursive_at checkedProgramInput baseContext_eq
    (fun _ _ _ _ _ called => Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called))
    (framed.keeps projectionIds entry) refined entries
    (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed)
    ready line
    returnsReady (StaticValues.placed_nil _ (fun _ => .erased) _ _ _)
    (fun _ member => nomatch member) valueTyped filled onceReads

end CalleeBodyReadyWith

namespace CalleeBodyReady

/-- `CalleeBodyReadyWith.framedLocatedRecursive_mpzTied` at the bodies with no once read
(`CalleeBodyReady`, the table of cells `[]`). -/
theorem framedLocatedRecursive_mpzTied
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (refined : CallsRefineAt (MpzTied ghost entry) program runtime projectionIds P functions R)
    {code : Code .impure}
    (ready :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee code)
    {excluded : List Name} (line : ContractLine.check excluded P code = true)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (CertiLean.Runtime.model { primitives with call := R })} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) none program runtime
      { primitives with call := R } projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelationAt (MpzTied ghost entry) program runtime { primitives with call := R }
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
      code [] none [MpzTied ghost entry] :=
  CalleeBodyReadyWith.framedLocatedRecursive_mpzTied checkedProgramInput baseContext_eq closed
    framed refined
    (CallsRefineWith.entries_of_voidChecked
      (run := ClightCallRunAt (MpzTied ghost entry) program runtime projectionIds)
      (fun d member _ _ _ => ⟨d, member, rfl⟩) refined)
    ready line returnsReady (value := fun _ => .erased)
    (fun _ member => nomatch member) (fun member => nomatch member)
    (fun _ member => nomatch member)

end CalleeBodyReady

/--
**The internal call of a callee whose body may declare join points, from the arguments of its
parameters that are not void.**

The call is between two predicates of the memory, under a list of entry premises, from the caller
worlds of a premise. Let the body `callee.code` have a located recursive simulation called with
`stop` on the source states that satisfy `invariant`, at the entry premises `premises` and the
result relation `ResultRelationAt premise`, at the roots of every caller world of `pre` and `warm`
with valid reserved blocks and every entry locals with the local allocation of the function entry
(`ClightSemantics.FunctionEntry1LocalAllocation`), with lexical entries anchored at the parameters
that are not void and the body, before every Clight tail that is empty when the body declares no
join point before its first `cases` (`recursive`). Let the invariant hold at the entry state
`entryState` of the callee whenever the caller state is in `AllocationStateRelation` with a caller
world of `pre` (`entryFact`), every entry premise at the entry of the callee after every world
extension and memory change that keeps every existing block of such a world (`entryPremise`), and
let `premise` at the final world, state and memory of the body give `post` at
`Source.Model.leave state bodyState` (`finalPost`). Then the call of `callee.lowered.function` runs
from every caller world of `pre` and `warm`, on arguments related to the arguments of the parameters
that are not void (`nonvoidEntries`) and cast to the parameter types, to
`Source.Model.leave state bodyState` with `result`, of the generated type `callee.declaration.type`,
and ends in `post`: `JoinedCallee.returning_keptWith` at `kept := reserved` with the final fact
`premise` at `bodyState`, and the return to the caller. The entry premises that are not `premise`
hold at the entry only: a body may use them before a step that does not keep them.

`ClightCallRunAt.of_locatedRecursiveOn_warm` is it at a body without join points, and
`ClightCallRunBetween.of_joinedRecursive_warm` at a callee without void parameters.
-/
theorem ClightCallRunBetween.entries_of_joinedRecursive_warm
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {pre post premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {premises : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        pre allocation state memory → (∀ block, reserved block → memory.validBlock block) →
        warm reserved allocation memory →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
      ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
        ∀ clightTail : List Clight.Statement,
          (Direct.emitJoinPoints callee.directContext callee.code = .ok [] → clightTail = []) →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) invariant
            program runtime primitives projectionIds callee.directContext callee.lowered .stop
            .stop entryLocals rootAllocation JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
              (ResultRelationAt premise program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code clightTail
            (some ⟨callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid,
              callee.code⟩) premises)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        pre allocation state memory → InvariantHolds invariant entryState)
    (entryPremise :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        pre allocation state memory → allocation.Extends laterAllocation →
        memory.PreservesExistingBlocks laterMemory →
        ∀ held ∈ premises, held laterAllocation entryState laterMemory)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (finalPost :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        premise allocation bodyState memory →
          post allocation (Source.Model.leave state bodyState) memory) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      AllocationStateRelation projectionIds reserved allocation state memory →
      pre allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      warm reserved allocation memory →
      allocation.ArgumentsRelation (nonvoidEntries callee.declaration.params.toList arguments)
        argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        post finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid warmed related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
      finalRelation, kept, valueRelated, resultTyped⟩ :=
    callee.returning_keptWith (invariant := invariant) (kept := reserved)
      (final := fun allocation memory => premise allocation bodyState memory)
      (recursive reserved allocation memory holds reservedValid warmed)
      (fun _ _ target resultRelated => by
        cases target with
        | returning resultValue returnContinuation finalMemory =>
            obtain ⟨⟨rfl, -⟩, returned⟩ := resultRelated
            obtain ⟨finalAllocation, extension, finalRelation, valueRelated, kept⟩ :=
              returned _ _ _ _ _ rfl rfl
            exact
              ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation, kept,
                valueRelated⟩
        | _ =>
            obtain ⟨impossible, -⟩ := resultRelated
            cases impossible)
      bound typed (entryFact relation holds) execution relation reservedValid related casted
      fun _ _ entryExtension preservation => entryPremise relation holds entryExtension preservation
  exact
    ⟨resultValue, finalMemory, finalAllocation, _,
      steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
      frame, finalRelation, finalPost kept, valueRelated, resultTyped⟩

/--
**The internal call of a generated function whose body simulation runs on the states of an
invariant, from the caller worlds of a premise.**

`ClightCallRunAt.of_locatedRecursive_warm` for a located recursive simulation of the body at every
invariant `invariant : Option (State → Prop)` in place of `none`: the invariant holds at the entry
state `entryState` of the callee whenever the caller state is in `AllocationStateRelation` with a
caller world of `good` (`entryInvariant`); the conclusion is the same. The invariant of a body of
the contract route that drops its big numbers is `State.HeapBelowNext ∧ State.DropsBig drops`
(`CalleeBodyReadyWith.countedFramedLocatedRecursiveOn`), which holds at the entry once the
arguments are big numbers below the heap frontier (`State.DropsBig.of_enter_bindParams`).
`ClightCallRunAt.of_locatedRecursive_warm` is it at `invariant := none`. It is
`ClightCallRunBetween.entries_of_joinedRecursive_warm` at a body without join points, whose Clight
tail is empty (`LocatedRecursiveWith.ofJoinFree`).
-/
theorem ClightCallRunAt.of_locatedRecursiveOn_warm
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {good pre premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {invariant : Option (CertiLean.Runtime.State → Prop)}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        good allocation state memory → warm reserved allocation memory →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) invariant program
            runtime primitives projectionIds callee.directContext callee.lowered .stop .stop
            entryLocals rootAllocation JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
              (ResultRelationAt premise program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code [] none [pre])
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryInvariant :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → InvariantHolds invariant entryState)
    (entryPremise :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
        memory.PreservesExistingBlocks laterMemory → pre laterAllocation entryState laterMemory)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (finalGood :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        premise allocation bodyState memory →
          good allocation (Source.Model.leave state bodyState) memory) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      AllocationStateRelation projectionIds reserved allocation state memory →
      good allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      warm reserved allocation memory →
      allocation.ArgumentsRelation (nonvoidEntries callee.declaration.params.toList arguments)
        argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        good finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type :=
  ClightCallRunBetween.entries_of_joinedRecursive_warm callee.toJoinedCallee
    (fun reserved allocation memory holds _ warmed entryLocals allocated rootAllocation extension _
        admissible =>
      .ofJoinFree callee.joinPoints admissible
        (recursive reserved allocation memory holds warmed entryLocals allocated rootAllocation
          extension))
    bound typed entryInvariant
    (fun _ _ _ _ _ relation holds extension preserved _ found => by
      rcases List.mem_singleton.mp found with rfl
      exact entryPremise relation holds extension preserved)
    execution finalGood

/--
**The internal call of a generated function under a predicate of the memory, from the caller
worlds of a premise.**

`GeneratedCallee.callRun_kept` at `kept := reserved` with the entry premise `pre` in place of a
source invariant, from every caller world of `good` whose reserved blocks, world and memory satisfy
`warm`: when the body `callee.code` has a located recursive simulation called with `stop` at the
entry premise `pre` and the result relation `ResultRelationAt premise`, at the roots of every
caller world of `good` and `warm`, when `pre` holds at the entry of the callee after every
world extension and memory change that keeps every existing block of a caller world of `good`
(`entryPremise`), and `premise` at the final world, state and memory of the body gives `good` at
`Source.Model.leave state bodyState` (`finalGood`), the call of `callee.lowered.function` from a
caller world of `good` and `warm` in `AllocationStateRelation` with `state`, whose reserved blocks
are valid, on arguments related to the arguments of the parameters that are not void
(`nonvoidEntries`) and cast to the parameter types, takes Clight steps to the return to the caller
with a result related to `result`, of the generated type
`callee.declaration.type`, in a world that extends the caller's, a memory that preserves its
reserved blocks, and a final world and memory in `AllocationStateRelation` with
`Source.Model.leave state bodyState` that satisfy `good`. `ClightCallRunAt.of_locatedRecursive` is
it at `warm := fun _ _ _ => True`; the contract route with once reads takes the premise that the
once cells are warm at the reserved blocks (`OnceStatics.Warm`) as `warm`
(`Closing.Input.CalleeEntryReady.contractOnceCallRefinesOver_linked`). It is
`ClightCallRunAt.of_locatedRecursiveOn_warm` at `invariant := none`. The contract routes take
`pre := premise`; a body whose entry needs more than its returns give takes them apart.
-/
theorem ClightCallRunAt.of_locatedRecursive_warm
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {good pre premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        good allocation state memory → warm reserved allocation memory →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) none program
            runtime primitives projectionIds callee.directContext callee.lowered .stop .stop
            entryLocals rootAllocation JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
              (ResultRelationAt premise program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code [] none [pre])
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryPremise :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
        memory.PreservesExistingBlocks laterMemory → pre laterAllocation entryState laterMemory)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (finalGood :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        premise allocation bodyState memory →
          good allocation (Source.Model.leave state bodyState) memory) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      AllocationStateRelation projectionIds reserved allocation state memory →
      good allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      warm reserved allocation memory →
      allocation.ArgumentsRelation (nonvoidEntries callee.declaration.params.toList arguments)
        argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        good finalAllocation (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type :=
  ClightCallRunAt.of_locatedRecursiveOn_warm callee recursive bound typed
    (fun _ _ _ _ _ => trivial) entryPremise execution finalGood

/--
**The internal call of a generated function under a predicate of the memory.**

`GeneratedCallee.callRun_kept` at `kept := reserved` with the entry premise `pre` in place of a
source invariant: when the body `callee.code` has a located recursive simulation called with `stop`
at the entry premise `pre` and the result relation `ResultRelationAt premise`, at the roots of
every caller world of `good`, when `pre` holds at the entry of the callee after every world
extension and memory change that keeps every existing block of a caller world of `good`
(`entryPremise`), and `premise` at the final world, state and memory of the body gives `good` at
`Source.Model.leave state bodyState` (`finalGood`), the call of `callee.lowered.function` has a
`ClightCallRunAt good` from the arguments of the parameters that are not void (`nonvoidEntries`)
and `state` to `Source.Model.leave state bodyState` with `result`, of the generated type
`callee.declaration.type`. `CalleeBodyReady.framedLocatedRecursive_mpzTied` is an
instance of the body premise at `good := pre := premise := MpzTied ghost entry`
(`Closing.Input.CalleeEntryReady.bodiesRefineAt_mpzTied`). It is
`ClightCallRunAt.of_locatedRecursive_warm` at `warm := fun _ _ _ => True`.
-/
theorem ClightCallRunAt.of_locatedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime)
    {primitives : CertiLean.Runtime.Primitives}
    {good pre premise : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (recursive :
      ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State),
        good allocation state memory →
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation), allocation.Extends rootAllocation →
          LocatedRecursiveWith (some ⟨reserved, memory, callee.declaration.type⟩) none program
            runtime primitives projectionIds callee.directContext callee.lowered .stop .stop
            entryLocals rootAllocation JoinEnv.empty (.returned result bodyState)
            (RootFrame.resultRelation (some ⟨reserved, memory, callee.declaration.type⟩)
              (ResultRelationAt premise program runtime primitives projectionIds
                (ClightSemantics.Continuation.stop).callContinuation entryLocals rootAllocation))
            callee.code [] none [pre])
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryPremise :
      ∀ ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
        ⦃memory laterMemory : Memory.State⦄,
        AllocationStateRelation projectionIds reserved allocation state memory →
        good allocation state memory → allocation.Extends laterAllocation →
        memory.PreservesExistingBlocks laterMemory → pre laterAllocation entryState laterMemory)
    (execution :
      Exec (CertiLean.Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState))
    (finalGood :
      ∀ ⦃allocation : BlockAllocation⦄ ⦃memory : Memory.State⦄,
        premise allocation bodyState memory →
          good allocation (Source.Model.leave state bodyState) memory) :
    ClightCallRunAt good program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds reservedValid related casted =>
    ClightCallRunAt.of_locatedRecursive_warm (warm := fun _ _ _ => True) callee
      (fun reserved allocation memory holds _ => recursive reserved allocation memory holds)
      bound typed entryPremise execution finalGood reserved allocation memory argumentValues
      caller callerLocals callerTemps continuation temporary relation holds reservedValid trivial
      related casted

/--
**The bodies of a module refine at one call relation, the calls of the exact quotients
included.**

For a checked program assembled from `certified` (`checkedProgramInput`), a module `P` each of
whose declarations is a `ReadyCallee` of the function map `functions` over the primitives
`primitives` (`callees`) and has a body that passes `ContractLine.check excluded checked` for some
lists `checked` and `excluded` (`lines`; the module route checks at `checked := []`, so that a body
may call a declaration of `P`), every predicate `good` with the laws of `TieKeeps` and every call
relation `R` within the closed calls of `P` over `primitives` with the `Array` calls, the `Nat`
calls and the calls of the exact quotients (`closed`) whose calls of the `Array` table (`arrays`),
of the table of the exported `Nat` runtime functions (`nats`), of the exact quotients
(`exacts`, `TableCallsRefineAt Source.Model.ExactOp.table`) and of a declaration of `P`
(`refined`) refine under `good`, the
latter also from the arguments that the C functions take (`entries`), and whose calls of a name
of `functions` that no declaration of `P` has are calls of `primitives` with the `Array` calls
(`rows`), every run of the body of a declaration of `P` under `R` refines under `good`, from the
arguments of the parameters that are not void (`nonvoidEntries`). The body
simulation is `CalleeBodyReadyWith.framedLocatedRecursive_withinTable` at the trivial predicate
of the caller worlds (`CallsRefineAt.and_true`) and no once cell; the call is
`ClightCallRunAt.of_locatedRecursive`: the entry of the callee keeps every existing block
(`TieKeeps.preserve`) and the source heap (`bindParams`, `TieKeeps.heap`), and the return leaves
the state of the body. `ReadyCallee.bodiesRefineAt_of_callsNats` (the closed calls with the
`Array` calls and the `Nat` calls, where no exact quotient has a call),
`ReadyCallee.bodiesRefineAt_of_calls` (the closed calls with the `Array` calls alone, where no
operation of the `Nat` table and no exact quotient has a call) and
`ReadyCallee.bodiesRefineAt_withExacts` (the closed calls over `primitives` with the exact
quotients) are its instances.
-/
theorem ReadyCallee.bodiesRefineAt_of_callsExacts
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (nats :
      ∀ directContext caller,
        NatCallsRefineAt good program runtime projectionIds P primitives directContext caller R)
    (exacts :
      ∀ directContext caller,
        TableCallsRefineAt Source.Model.ExactOp.table good program runtime projectionIds P
          primitives directContext caller R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withArrayCalls.withNatCalls.withTable Source.Model.ExactOp.table).call
          Source.Model.enter Source.Model.leave name arguments state finalState result)
    (arrays :
      ∀ directContext caller,
        TableCallsRefineAt Source.Model.ArrayOp.table good program runtime projectionIds P
          primitives directContext caller R)
    (refined : CallsRefineAt good program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
              resultTyped arguments state finalState result) P
        functions R) :
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        ClightCallRunAt good program runtime projectionIds function
          (GeneratedValueType · d.type) (nonvoidEntries d.params.toList arguments) state
          (Source.Model.leave state bodyState) result := by
  intro d member code value function mapped arguments state boundState result bodyState typed bound
    execution
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, ready⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans callee.value
  have boundHeap : boundState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  exact
    ClightCallRunAt.of_locatedRecursive callee (primitives := { primitives with call := R })
      (fun _ _ _ _ _ _ _ _ =>
        CalleeBodyReadyWith.framedLocatedRecursive_withinTable .bytes checkedProgramInput
          baseContext_eq
          (fun _ _ _ _ _ called =>
            Source.closedCall_of_le (fun _ _ _ _ _ withExacts => Or.inl withExacts)
              (closed _ _ _ _ _ called))
          keeps (within := fun _ _ _ => True) (.tagged keeps.preserve) refined.and_true
          (entries.imp fun _ _ _ _ _ _ _ ran outside =>
            (ran outside).imp fun _ run => run.of_good (fun _ _ _ holds => holds.1)
              fun _ _ _ holds => ⟨holds, trivial⟩)
          (arrays _ _) (nats _ _) (exacts _ _)
          (TableCallsRefineAt.of_closedCall
            (fun op _ _ _ _ withExacts =>
              Source.Model.ByteArrayOp.call_of_withExacts (op := op) rfl withExacts)
            closed)
          rows ready (ScalarLine.of_checked (lines _ member _ callee.value))
          callee.returnTypesReady
          (StaticValues.placed_nil _ (fun _ => .erased) _ _ _) (fun _ static => nomatch static)
          (value := fun _ => .erased) (fun _ cell => nomatch cell) (fun cell => nomatch cell)
          (fun _ cell => nomatch cell) (by intros; trivial) (by intros; trivial)
          (by intros; trivial))
      ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
        bound)
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ _ _ relation tied extension preserved =>
        keeps.heap (keeps.preserve tied relation extension preserved) boundHeap)
      execution fun _ _ tied => keeps.heap tied rfl

/--
**The bodies of a module refine at one call relation.**

`ReadyCallee.bodiesRefineAt_of_callsExacts` at every call relation `R` within the closed calls of
`P` over `primitives` with the `Array` calls and the `Nat` calls (`closed`): no exact quotient has a
call there (`TableCallsRefineAt.of_closedCall`, `Source.Model.ExactOp.call_of_withNatCalls`), and
`R` is within the closed calls with the exact quotients as well (`Source.closedCall_of_le`).
`ReadyCallee.bodiesRefineAt_withNatCalls` (the closed calls over `primitives` with the `Nat`
calls) is its instance.
-/
theorem ReadyCallee.bodiesRefineAt_of_callsNats
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (nats :
      ∀ directContext caller,
        NatCallsRefineAt good program runtime projectionIds P primitives directContext caller R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (arrays :
      ∀ directContext caller,
        TableCallsRefineAt Source.Model.ArrayOp.table good program runtime projectionIds P
          primitives directContext caller R)
    (refined : CallsRefineAt good program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
              resultTyped arguments state finalState result) P
        functions R) :
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        ClightCallRunAt good program runtime projectionIds function
          (GeneratedValueType · d.type) (nonvoidEntries d.params.toList arguments) state
          (Source.Model.leave state bodyState) result :=
  ReadyCallee.bodiesRefineAt_of_callsExacts checkedProgramInput callees lines keeps nats
    (fun _ _ =>
      TableCallsRefineAt.of_closedCall
        (fun op _ _ _ _ withNats =>
          Source.Model.ExactOp.call_of_withNatCalls (op := op) rfl withNats)
        closed)
    rows
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ withNats => Or.inl withNats)
        (closed _ _ _ _ _ called))
    arrays refined entries

/--
`ReadyCallee.bodiesRefineAt_of_callsExacts` at every call relation `R` within the closed calls of
`P` over `primitives` with the `Array` calls (`closed`) whose calls of the `Array` table (`arrays`)
and of a declaration of `P` (`refined`) refine under `good`: no operation of the table of the
exported `Nat` runtime functions and no exact quotient has a call there
(`TableCallsRefineAt.of_closedCall`, `NatCallOp.call_of_withArrayCalls`,
`ExactOp.name_ne_arrayOp`), and a call of a name outside `P` is a call of `primitives` with the
`Array` calls (`Source.prim_of_closedCall_outside`).
`ReadyCallee.bodiesRefineAt_at` (the closed calls over `primitives`, where no call of the table
runs) and `ReadyCallee.bodiesRefineAt_withArrayCalls` (the closed calls over `primitives` with the
`Array` calls) are its instances.
-/
theorem ReadyCallee.bodiesRefineAt_of_calls
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result)
    (arrays :
      ∀ directContext caller,
        TableCallsRefineAt Source.Model.ArrayOp.table good program runtime projectionIds P
          primitives directContext caller R)
    (refined : CallsRefineAt good program runtime projectionIds P functions R)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          (∀ c ∈ checked, c.name ≠ name) →
            EntriesRun (ClightCallRunAt good program runtime projectionIds) P name function
              resultTyped arguments state finalState result) P
        functions R) :
    ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
      ∀ arguments state entryState result bodyState,
        ParametersTyped d.params.toList arguments →
        bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState body
            (.returned result bodyState) →
        ClightCallRunAt good program runtime projectionIds function
          (GeneratedValueType · d.type) (nonvoidEntries d.params.toList arguments) state
          (Source.Model.leave state bodyState) result :=
  ReadyCallee.bodiesRefineAt_of_callsExacts checkedProgramInput callees lines keeps
    (fun _ _ =>
      TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
        (fun op _ _ _ _ withArrays => op.call_of_withArrayCalls withArrays) closed)
    (fun _ _ =>
      TableCallsRefineAt.of_closedCall (T := Source.Model.ExactOp.table)
        (fun op _ _ _ _ withArrays =>
          Source.Model.CallTable.call_of_withTable (T := Source.Model.ArrayOp.table)
            (fun op' same => op.name_ne_arrayOp op' same.symm) withArrays)
        closed)
    (fun _ _ _ _ _ _ _ outside called =>
      Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ withArrays => Or.inl (Or.inl withArrays))
        (closed _ _ _ _ _ called))
    arrays refined entries

/--
**The bodies of a module refine at a kept entry premise.**

`ReadyCallee.bodiesRefineAt_of_calls` at every call relation within the closed calls over
`primitives` (`BodiesRefineAtEntries`): such a relation is within the closed calls over
`primitives` with the `Array` calls (`closedCall_withArrayCalls`), where no call of the table runs
(`TableCallsRefineAt.of_closedCall`). `ReadyCallee.bodiesRefineAt_mpzTied` is the instance at the
tie of a ghost with the frame law; the module of one declaration is
`Closing.Input.CalleeEntryReady.bodiesRefineAt_mpzTied`.
-/
theorem ReadyCallee.bodiesRefineAt_at
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good) :
    BodiesRefineAtEntries good program runtime projectionIds P primitives functions :=
  fun _ closed refined entries =>
    ReadyCallee.bodiesRefineAt_of_calls checkedProgramInput callees lines keeps
      (fun _ _ _ _ _ called => Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called))
      (fun _ _ => TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed) refined
      (entries.imp fun _ _ _ _ _ _ _ ran _ => ran)

/--
**The bodies of a module refine at the source model with the `Array` calls.**

`ReadyCallee.bodiesRefineAt_of_calls` at every call relation within the closed calls over
`primitives.withArrayCalls` (`BodiesRefineAtEntries` at `primitives.withArrayCalls`) at which the
calls of the `Array` table refine under `good` (`arrays`; `RouteTie.arrayCallsRefineAt` at the tie
of the array route).
-/
theorem ReadyCallee.bodiesRefineAt_withArrayCalls
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (arrays :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
            state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table good program runtime projectionIds P
            primitives directContext caller R) :
    BodiesRefineAtEntries good program runtime projectionIds P primitives.withArrayCalls
      functions := by
  have bindParams_eq := Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
    primitives.withArrayCalls.call
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState typed bound execution
  have closedAt :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d member code value _ _ _ _ _ bound =>
        body d member code value _ _ _ _ _ ((bindParams_eq _ _ _).symm.trans bound)
  exact
    ReadyCallee.bodiesRefineAt_of_calls checkedProgramInput callees lines keeps closedAt
      (arrays R closedAt) refined (entries.imp fun _ _ _ _ _ _ _ ran _ => ran) d member code
      value function mapped arguments state
      boundState result bodyState typed ((bindParams_eq _ _ _).symm.trans bound) execution

/--
**The bodies of a module refine at the source model with the `Nat` calls.**

`ReadyCallee.bodiesRefineAt_of_callsNats` at every call relation within the closed calls over
`primitives.withNatCalls` (`BodiesRefineAtEntries` at `primitives.withNatCalls`) at which the
calls of the table of the exported `Nat` runtime functions refine under `good` (`nats`;
`NatExternal.natCallsRefineAt` under the MPZ tie), when `functions` maps no name of that table
(`natFunctions`): such a relation has no call of the `Array` table, whose names are no names of
the `Nat` table (`Source.Model.NatCallOp.name_ne_arrayOp`), and its calls of a name of `functions`
that no declaration of `P` has are calls of `primitives`
(`Source.Model.CallTable.call_of_withTable`).
-/
theorem ReadyCallee.bodiesRefineAt_withNatCalls
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (natFunctions : ∀ op : Source.Model.NatCallOp, functions op.name = none)
    (nats :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withNatCalls.call Source.Model.enter Source.Model.leave name arguments
            state finalState result) →
        ∀ directContext caller,
          NatCallsRefineAt good program runtime projectionIds P primitives directContext caller
            R) :
    BodiesRefineAtEntries good program runtime projectionIds P primitives.withNatCalls
      functions := by
  have bindParams_eq := Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
    primitives.withNatCalls.call
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState typed bound execution
  have closedAt :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withNatCalls.call Source.Model.enter Source.Model.leave name arguments
          state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d member code value _ _ _ _ _ bound =>
        body d member code value _ _ _ _ _ ((bindParams_eq _ _ _).symm.trans bound)
  exact
    ReadyCallee.bodiesRefineAt_of_callsNats checkedProgramInput callees lines keeps
      (nats R closedAt)
      (fun name _ _ _ _ _ found outside called =>
        Or.inl
          (Source.Model.CallTable.call_of_withTable (T := Source.Model.NatCallOp.table)
            (fun op same => by
              change op.name = _ at same; subst same; rw [natFunctions op] at found; cases found)
            (Source.prim_of_closedCall_outside outside (closedAt _ _ _ _ _ called))))
      (fun _ _ _ _ _ called =>
        Source.closedCall_of_le
          (fun _ _ _ _ _ withNats => Or.elim withNats (fun prim => Or.inl (Or.inl prim)) Or.inr)
          (closedAt _ _ _ _ _ called))
      (fun _ _ _ _ op named _ outside stuck _ _ _ _ _ _ typed =>
        absurd
          (Source.Model.CallTable.call_of_withTable (T := Source.Model.NatCallOp.table)
            (fun op' same => op'.name_ne_arrayOp op (same.trans named))
            (Source.prim_of_closedCall_outside outside (closedAt _ _ _ _ _ typed.2)))
          (stuck _ _ _ _))
      refined (entries.imp fun _ _ _ _ _ _ _ ran _ => ran) d member code value function mapped
      arguments state boundState result bodyState typed ((bindParams_eq _ _ _).symm.trans bound)
      execution

/--
**The bodies of a module refine at the source model with the exact quotients.**

`ReadyCallee.bodiesRefineAt_of_callsExacts` at every call relation within the closed calls over
`primitives.withTable Source.Model.ExactOp.table` (`BodiesRefineAtEntries` at those primitives) at
which the calls of the exact quotients refine under `good` (`exacts`;
`Tactic.Header.DivExact.Slices.refine` under the MPZ tie), when `functions` maps no name of
the table (`exactFunctions`): such a relation has no call of the `Array` table or of the table of
the exported `Nat` runtime functions, whose names are no names of an exact quotient
(`Source.Model.ExactOp.name_ne_arrayOp`, `Source.Model.ExactOp.name_ne_natCallOp`), and its calls
of a name of `functions` that no declaration of `P` has are calls of `primitives`
(`Source.Model.CallTable.call_of_withTable`).
-/
theorem ReadyCallee.bodiesRefineAt_withExacts
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (exactFunctions : ∀ op : Source.Model.ExactOp, functions op.name = none)
    (exacts :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            (primitives.withTable Source.Model.ExactOp.table).call Source.Model.enter
            Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ExactOp.table good program runtime projectionIds P
            primitives directContext caller R) :
    BodiesRefineAtEntries good program runtime projectionIds P
      (primitives.withTable Source.Model.ExactOp.table) functions := by
  have bindParams_eq := Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
    (primitives.withTable Source.Model.ExactOp.table).call
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState typed bound execution
  have closedAt :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          (primitives.withTable Source.Model.ExactOp.table).call Source.Model.enter
          Source.Model.leave name arguments state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d member code value _ _ _ _ _ bound =>
        body d member code value _ _ _ _ _ ((bindParams_eq _ _ _).symm.trans bound)
  exact
    ReadyCallee.bodiesRefineAt_of_callsExacts checkedProgramInput callees lines keeps
      (fun _ _ =>
        TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
          (fun op _ _ _ _ withExacts =>
            Source.Model.CallTable.call_of_withTable (T := Source.Model.ExactOp.table)
              (fun op' same => op'.name_ne_natCallOp op same) withExacts)
          closedAt)
      (exacts R closedAt)
      (fun name _ _ _ _ _ found outside called =>
        Or.inl
          (Source.Model.CallTable.call_of_withTable (T := Source.Model.ExactOp.table)
            (fun op same => by
              change op.name = _ at same; subst same; rw [exactFunctions op] at found
              cases found)
            (Source.prim_of_closedCall_outside outside (closedAt _ _ _ _ _ called))))
      (fun _ _ _ _ _ called =>
        Source.closedCall_of_le
          (fun _ _ _ _ _ withExacts =>
            Or.elim withExacts (fun prim => Or.inl (Or.inl (Or.inl prim))) Or.inr)
          (closedAt _ _ _ _ _ called))
      (fun _ _ =>
        TableCallsRefineAt.of_closedCall (T := Source.Model.ArrayOp.table)
          (fun op _ _ _ _ withExacts =>
            Source.Model.CallTable.call_of_withTable (T := Source.Model.ExactOp.table)
              (fun op' same => op'.name_ne_arrayOp op same) withExacts)
          closedAt)
      refined (entries.imp fun _ _ _ _ _ _ _ ran _ => ran) d member code value function mapped
      arguments state boundState result bodyState typed ((bindParams_eq _ _ _).symm.trans bound)
      execution

/-- `ReadyCallee.bodiesRefineAt_at` at the tie `MpzTied ghost entry` of a ghost with the frame
law (`MpzGhost.Framed.keeps`). -/
theorem ReadyCallee.bodiesRefineAt_mpzTied
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty (ReadyCallee certified program runtime projectionIds P primitives functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation} :
    BodiesRefineAtEntries (MpzTied ghost entry) program runtime projectionIds P primitives
      functions :=
  ReadyCallee.bodiesRefineAt_at checkedProgramInput callees lines (framed.keeps projectionIds entry)

/--
**The members of a module run at a kept entry premise with the calls of the module closed.**

Under the premises of `ReadyCallee.bodiesRefineAt_at` over the primitives with the partial
applications at the arities of `P`, when the typed calls of the primitives refine under `good`
(`primitiveRuns`), every terminating run of the body `code` of a declaration `d` of `P` in the model
of `primitives.closeCalls P`, entered with arguments of the parameter types of `d`, bound in the
frame `Source.Model.enter state`, is a `ClightCallRunAt good` of the function that `functions` maps
the name of `d` to, from `state` to `Source.Model.leave state bodyState`, with a result of the
generated type of the result type of `d`. The calls of the module are closed by
`callsRefineAt_closeCalls` at the bodies of `ReadyCallee.bodiesRefineAt_at`.
`ReadyCallee.closedCallRunAt_mpzTied` is the instance at the tie of a ghost with the frame law.
-/
theorem ReadyCallee.closedCallRunAt_at
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty
          (ReadyCallee certified program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : TieKeeps projectionIds good)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns :
      CallsRefineAt good program runtime projectionIds P functions primitives.call)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (value : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped d.params.toList arguments →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) d.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
          (.returned result bodyState) →
      ClightCallRunAt good program runtime projectionIds function
        (GeneratedValueType · d.type) arguments state (Source.Model.leave state bodyState)
        result := by
  have bodies := ReadyCallee.bodiesRefineAt_at checkedProgramInput callees lines keeps
  have length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter (!·.type.isVoid)).length = function.parameters.length :=
    fun d member _ mapped => (callees d member).elim fun ready =>
      (ready.entriesCallee checkedProgramInput).parameters_length mapped
  have entries := callsRefineEntriesAt_closeCalls
    (CallsRefineWith.entries (run := ClightCallRunAt good program runtime projectionIds) outside
      primitiveRuns)
    length bodies
  intro arguments state entryState result bodyState typed bound execution
  exact ClightCallRunAt.allArguments (bindParams_length_eq_of_some bound)
    (length d member function mapped)
    (bodies (primitives.closeCalls P).call (fun _ _ _ _ _ call => call)
      (CallsRefineWith.ofEntries (run := ClightCallRunAt good program runtime projectionIds)
        (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRunAt.allArguments length filtered ran)
        length entries)
      entries d member code value function mapped arguments state entryState result bodyState
      typed
      ((Source.bindParams_withCall
        (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
        (primitives.closeCalls P).call _ _ _).symm.trans bound)
      execution)

/-- `ReadyCallee.closedCallRunAt_at` at the tie `MpzTied ghost entry` of a ghost with the frame
law (`MpzGhost.Framed.keeps`). -/
theorem ReadyCallee.closedCallRunAt_mpzTied
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        Nonempty
          (ReadyCallee certified program runtime projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d))
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code → ContractLine.check excluded checked code = true)
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns :
      CallsRefineAt (MpzTied ghost entry) program runtime projectionIds P functions
        primitives.call)
    {d : Decl .impure} (member : d ∈ P) {code : Code .impure} (value : d.value = .code code)
    {function : Clight.Function} (mapped : functions d.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped d.params.toList arguments →
      bindParams (CertiLean.Runtime.model (primitives.closeCalls P)) d.params.toList arguments
          (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
          (.returned result bodyState) →
      ClightCallRunAt (MpzTied ghost entry) program runtime projectionIds function
        (GeneratedValueType · d.type) arguments state (Source.Model.leave state bodyState)
        result :=
  ReadyCallee.closedCallRunAt_at checkedProgramInput callees lines
    (framed.keeps projectionIds entry) outside primitiveRuns member value mapped

end CertiLean.CompCert.V318.Concrete.Runtime

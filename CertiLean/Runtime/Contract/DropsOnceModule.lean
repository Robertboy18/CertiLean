/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.CountedDropsModule
import CertiLean.Runtime.Contract.TablesModule

/-!
# The contract module route with checked drops and closed-term reads

The members of a module whose bodies drop objects (`ContractLine.checkCountedWith`) and read
ground statics and once cells refine under the counts, from big arguments at the parameters that
they drop or pass to a call of the module, over the source primitives whose calls of the names of
the two tables return their stored values (`Primitives.withWarmCells`), from the caller worlds
where the statics are placed and the cells are warm. Every result holds for every program.

* `Primitives.KeepsBig.withWarmCells`: the warm reads keep the big-number invariant of the
  primitives.
* `CountedDropsWarmModuleCallRefinesAtPrims`: `CountedDropsModuleCallRefinesAtPrims` from the
  caller worlds of a premise `warm` (`ClightCallRunAtWarm`).
* `DropsKeeps.callRunNatsWarm`: the call of one body with checked drops at the two tables refines
  from the caller worlds of `warm`.
* `MpzGhost.Framed.countedDropsBodiesRefineOnWarm`: every body of the module refines at
  `ClightCallRunAtWarm` from the calls of the module and the primitive calls.
* `warmBigLets`, `warmBigLetsModule`, `warmBigLetsModule_bigLet`: the check that no `let` whose
  local a body drops or passes to a call of the module calls a name of the tables, and its
  soundness (`BigLet` over the warm reads).
* `ClightCallRunAtWarm.mono`: the run at a weaker invariant.
* `countedDropsWarmModuleCallRefinesAt_of`: the knot over the calls of the module.
* `Closing.Input.countedDropsTablesWarm_of`: the knot at `Closing.TablesWarm` over
  `Closing.tablesStored`, at every runtime and ghost whose primitive calls refine.
* `CountedDropsTablesModuleCallRefines` and
  `Closing.Input.CalleeEntryReady.countedDropsTablesModuleCallRefines_linked`: the claim at
  `Closing.TablesWarm` over `Closing.tablesStored` and its proof at the dispatcher, the ghost
  `MpzGhost.withWord` and the primitive calls of
  `CalleeEntryReady.countedModulePrimitivesRefineAt`.
-/

namespace CertiLean.Runtime

open Lean

/-- **The warm reads keep the big numbers.** Primitives that keep the big numbers keep them with
the reads of the stored values of `cells` added (`Primitives.withWarmCells`): a warm read leaves
the state unchanged (`WarmCellRead`). -/
theorem Primitives.KeepsBig.withWarmCells {primitives : Primitives}
    (primitivesKeep : primitives.KeepsBig) (cells : Name → Option Value) :
    (primitives.withWarmCells cells).KeepsBig :=
  { primitivesKeep with
    call := fun {name _ _ _ _} called => by
      cases found : cells name with
      | none =>
          rw [Primitives.withWarmCells_call_other found] at called
          exact primitivesKeep.call called
      | some value =>
          rw [Primitives.withWarmCells_call_stored found] at called
          cases called
          exact State.keepsBigBelow_refl _ }

end CertiLean.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `CountedDropsWarmModuleCallRefinesAtPrims` from the calls of a precondition `pre`: every
terminating run of the body `code` of `declaration` over the closed calls of `P` at
`primitives`, from arguments under `pre declaration.name`, is a
`ClightCallRunAtWarm (WithCounts 0 (MpzTied ghost entry)) warm` of `function` from the entries of
the arguments at the parameters that are not void (`nonvoidEntries`) at the headed ghost
`ghost = (ghostOf entry entryHeap).headed`: the run from every caller world that extends `entry`,
whose memory the ghost ties to the source heap of the caller, in which every heap object has its
count, and that satisfies `warm` at the reserved blocks. -/
def CountedDropsWarmModuleCallRefinesOn
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (primitives : CertiLean.Runtime.Primitives)
    (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    pre declaration.name arguments state →
    bindParams (CertiLean.Runtime.model (primitives.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunAtWarm (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) warm
      program
      (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
        (ghostOf entry entryHeap).headed) projectionIds function
      (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
      state (Source.Model.leave state bodyState) result

/-- `CountedDropsModuleCallRefinesAtPrims` from the caller worlds of a premise `warm`: every
terminating run of the body `code` of `declaration` over the closed calls of `P` at
`primitives`, from a state whose arguments are big numbers at the parameters that the body of the
declaration of `P` named `declaration.name` drops or passes to a call of `P`
(`countedBigArguments P declaration.name`), is a
`ClightCallRunAtWarm (WithCounts 0 (MpzTied ghost entry)) warm` of `function` from the entries of
the arguments at the parameters that are not void (`nonvoidEntries`) at the headed ghost
`ghost = (ghostOf entry entryHeap).headed`: the run from every caller world that extends `entry`,
whose memory the ghost ties to the source heap of the caller, in which every heap object has its
count, and that satisfies `warm` at the reserved blocks. -/
def CountedDropsWarmModuleCallRefinesAtPrims (primitives : CertiLean.Runtime.Primitives)
    (base : MpzGhost → Runtime.Interface)
    (ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost)
    (program : CheckedProgram) (projectionIds : ProjectionHeaderClight.Identifiers)
    (warm : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap) arguments state entryState
    result bodyState,
    ParametersTyped declaration.params.toList arguments →
    countedBigArguments P declaration.name arguments state →
    bindParams (CertiLean.Runtime.model (primitives.closeCalls P))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec (CertiLean.Runtime.model (primitives.closeCalls P)) .empty entryState code
        (.returned result bodyState) →
    ClightCallRunAtWarm (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry)) warm
      program
      (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
        (ghostOf entry entryHeap).headed) projectionIds function
      (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
      state (Source.Model.leave state bodyState) result

end CertiLean.EndToEnd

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

/--
**The call of a body with checked drops, ground statics and once cells refines under the counts
from the caller worlds of a premise `warm`.**

`DropsKeeps.callRunNats` for a body certified at the ground statics `pointers` and the once cells
`cells` (`bodyReady`), from the caller worlds that satisfy `warm`: the statics are placed and the
cells are filled at every world of `warm` (`placed`, `cellsWarm`), `warm` passes to later worlds and
larger sets of reserved blocks (`transport`, `mono`), the calls of the statics and the cells leave
the state unchanged and return their values (`staticReads`, `onceReads`), and the calls of `P`
refine at `ClightCallRunAtWarm (WithCounts 0 good) warm` from the calls of `pre`, from the arguments
that the C functions take (`entries`). The body simulation is
`CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops` at drops of big numbers
(`CountedDropReady.of_mpz`) and the warm caller worlds of the root frame of the callee
(`RootFrame.WarmWithin`), where `warm` holds by transport from the caller; the calls of `P` refine
there by `ClightCallRunAtWarm.within` and `CallsRefineOn.ofEntries`. It holds for every program.
-/
theorem DropsKeeps.callRunNatsWarm
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good) {ghost : MpzGhost}
    (ties :
      ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        good allocation state memory → ghost.headed.Ties allocation state.heap memory)
    (checkedProgramInput : program.input = certified.program)
    {callee : GeneratedCallee program runtime}
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {drops : Bool}
    (bodyReady :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        true pointers cells false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (line : ContractLine.checkCountedWith drops excluded checked callee.code = true)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (placed :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
          allocation memory)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    {R : Source.CallRel (CertiLean.Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        @Source.closedCall (CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave
          name arguments state finalState result)
    (arrays :
      TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
        projectionIds P primitives callee.directContext callee.lowered.function R)
    (nats :
      NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
        callee.directContext callee.lowered.function R)
    (rows :
      ∀ ⦃name arguments state finalState result⦄ ⦃function : Clight.Function⦄,
        functions name = some function → (∀ d ∈ P, d.name ≠ name) →
          R name arguments state finalState result →
            primitives.withArrayCalls.call name arguments state finalState result)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result → finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result → finalState = state ∧ result = value entry.1)
    {invariant : CertiLean.Runtime.State → Prop}
    (dropsBig :
      ∀ {source : CertiLean.Runtime.State}, invariant source →
        source.DropsBig (countedDecIds callee.code))
    (incKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {count : Nat} {check : Bool}, invariant source →
          CertiLean.Runtime.Increment value count check false source later → invariant later)
    (scalarKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {wordIndex offset : Nat}
        {type : Expr}, invariant source →
          CertiLean.Runtime.ScalarSet primitives.byteOrder sourceObject wordIndex offset
              sourceValue type source later →
            invariant later)
    (usizeKeeps :
      ∀ {source later : CertiLean.Runtime.State}
        {sourceObject sourceValue : CertiLean.Runtime.Value} {index : Nat}, invariant source →
          CertiLean.Runtime.USizeSet sourceObject index sourceValue source later →
            invariant later)
    (decKeeps :
      ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
        {check : Bool}, invariant source →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            invariant later)
    (lets :
      ∀ declaration ∈ ContractLine.countedLets callee.code,
        LetPreserves invariant { primitives with call := R } declaration)
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (length :
      ∀ d ∈ P, ∀ function, functions d.name = some function →
        (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
          function.parameters.length)
    (entries :
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAtWarm (WithCounts 0 good) warm program
              runtime projectionIds) P name function resultTyped arguments state finalState result)
        P functions R)
    (callsPre :
      ∀ declaration ∈ ContractLine.countedLets callee.code, ∀ name arguments,
        declaration.value = .fap name arguments →
          ∀ ⦃source : CertiLean.Runtime.State⦄ ⦃values : List CertiLean.Runtime.Value⦄,
            invariant source →
              EvalArgs (CertiLean.Runtime.model { primitives with call := R }) source
                arguments.toList values →
                pre name values source)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (CertiLean.Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entered : state.HeapBelowNext → invariant entryState)
    (execution :
      Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState callee.code
        (.returned result bodyState)) :
    ClightCallRunAtWarm (WithCounts 0 good) warm program runtime projectionIds
      callee.lowered.function (GeneratedValueType · callee.declaration.type)
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result := by
  have boundHeap : entryState.heap = state.heap :=
    (CertiLean.Runtime.State.heap_next_of_bindParams bound).1
  have boundCall :=
    (Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans bound
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary relation holds reservedValid warmed related casted
  exact
    ClightCallRunAt.of_locatedRecursiveOn_warm callee (primitives := { primitives with call := R })
      (warm := fun reserved allocation memory =>
        warm reserved allocation memory ∧ ∀ block, reserved block → memory.validBlock block)
      (invariant := some invariant)
      (fun reserved _ memory _ ⟨callerWarm, valid⟩ entryLocals _ rootAllocation extension =>
        have rootWarm : warm reserved rootAllocation memory :=
          transport _ _ _ _ _ callerWarm extension (Memory.State.PreservesReservedBlocks.refl _ _)
        have warmEntries :=
          CallsRefineWith.imp
            (run' := fun name function resultTyped arguments state finalState result =>
              pre name arguments state →
                EntriesRun (ClightCallRunAt
                  (fun callAllocation callState callMemory =>
                    WithCounts 0 good callAllocation callState callMemory ∧
                      RootFrame.WarmWithin warm reserved memory callee.declaration.type
                        entryLocals rootAllocation callAllocation callState callMemory)
                  program runtime projectionIds) P name function resultTyped arguments state
                  finalState result)
            entries fun _ _ _ _ _ _ _ ran held =>
              (ran held).imp fun _ run => ClightCallRunAtWarm.within transport mono run
        CalleeBodyReadyWith.countedFramedLocatedRecursiveOnDrops checkedProgramInput
          baseContext_eq (invariant := some invariant)
          (fun _ _ _ _ _ called =>
            Source.closedCall_of_le (fun _ _ _ _ _ withNats => Or.inl (Or.inl withNats))
              (closed _ _ _ _ _ called))
          keeps.keeps keeps.increment keeps.replaceStore keeps.preserveTarget incKeeps scalarKeeps
          usizeKeeps
          (within := RootFrame.WarmWithin warm reserved memory callee.declaration.type entryLocals
            rootAllocation)
          (CallsRefineOn.ofEntries length warmEntries) arrays nats
          (TableCallsRefineAt.of_closedCall
            (fun op _ _ _ _ withNats =>
              Source.Model.ExactOp.call_of_withNatCalls (op := op) rfl withNats)
            closed)
          (TableCallsRefineAt.of_closedCall
            (fun op _ _ _ _ withNats =>
              Source.Model.ByteArrayOp.call_of_withExacts (op := op) rfl (Or.inl withNats))
            closed)
          rows bodyReady line
          (warmEntries.imp fun _ _ _ _ _ _ _ ran held => ran held.1)
          lets callsPre
          (fun _ _ member =>
            CountedDropReady.of_mpz ⟨⟨ghost, ties⟩, keeps.decrement, keeps.release,
              fun holds read lookup => (dropsBig holds member read).2 lookup,
              fun holds _ decrement => decKeeps holds decrement⟩)
          callee.returnTypesReady
          (placed rootWarm)
          (fun entry entryMember => fun call => staticReads entry entryMember call)
          (value := value) valueTyped
          (fun member => fun initSymbol =>
            RootFrame.OnceFilled.of_warm (cellsWarm rootWarm)
              (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member) valid
              initSymbol)
          (fun entry member => fun call => onceReads entry member call)
          (fun _ _ _ _ _ _ extension existing within =>
            RootFrame.WarmWithin.existing extension existing within)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ lookup assignment within =>
            RootFrame.WarmWithin.assign lookup assignment within)
          (fun _ _ _ premises extension preserved => ⟨premises, rootWarm, extension, preserved⟩))
      boundCall
      (SourceStateTyped.of_bindParams callee.parameterTypes typed
        (SourceStateTyped.enter callee.directContext state) bound)
      (fun _ _ _ relation _ => entered relation.sourceWellFormed.heapBelowNext)
      (fun _ _ _ _ _ relation both extension preserved =>
        ⟨both.1.of_bindParams relation bound extension preserved,
          keeps.keeps.heap (keeps.keeps.preserve both.2 relation extension preserved) boundHeap⟩)
      execution (fun _ _ both => ⟨both.1, keeps.keeps.heap both.2 rfl⟩) reserved allocation memory
      argumentValues caller callerLocals callerTemps continuation temporary relation holds
      reservedValid ⟨warmed, reservedValid⟩ related casted

/--
**The bodies of a module with checked drops, ground statics and once cells refine from the calls
of a precondition of the drops, from the caller worlds of a premise `warm`.**

For a checked program assembled from `certified` (`checkedProgramInput`), a module `P` each of
whose declarations has a generated callee emitted in the context of `resolved`, whose lowered
function `functions` maps its name to, at whose context the statics `pointers` are placed with the
values `value` in every world of `warm`, with a body certified at `counted = true`, with the
ground reads of `pointers`, the once reads of `cells`, no self tail call and at the same `drops`
(`callees`), that passes `ContractLine.checkCountedWith drops excluded checked` (`lines`), a
premise `warm` that passes to later worlds and larger sets of reserved blocks (`transport`,
`mono`) and fills the cells with the values `value` of their generated types (`cellsWarm`,
`valueTyped`), closed calls of the names of both tables that leave the state unchanged and return
their values (`staticReads`, `onceReads`), `let`s that evaluate to big numbers at the destinations
that they drop or that `ids code` names under every call relation within the closed calls of `P`
(`bigLets`, `BigLet`), a precondition `pre` of the drops (`dropsPre`, `DropsPre`), primitives that
keep the big numbers (`primitivesKeep`) and a ghost with the frame law: under every call relation
`R` within the closed calls of `P` whose calls of `pre` refine at `ClightCallRunAtWarm` under
`WithCounts 0 (MpzTied ghost.headed entry)` from the arguments that the C functions take, every
terminating run of a body of `P` from `pre` is a `ClightCallRunAtWarm` under that predicate from
the caller worlds of `warm`, from the arguments of its parameters that are not void. Each body is
`DropsKeeps.callRunNatsWarm` at the tie of the headed ghost, at the invariant
`State.HeapBelowNext ∧ State.DropsBig (countedDecIds code ++ ids code)` of
`DropsKeeps.dropsCallRunNats`; the calls of the `Array` and `Nat` tables do not occur
(`TableCallsRefineAt.of_closedCall`). It holds for every program.
-/
theorem MpzGhost.Framed.countedDropsBodiesRefineOnWarm
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) {entry : BlockAllocation}
    (checkedProgramInput : program.input = certified.program)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {drops : Bool}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    (callees :
      ∀ d ∈ P, ∃ callee : GeneratedCallee program runtime, callee.declaration = d ∧
        callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some callee.lowered.function ∧
        (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
          (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
            allocation memory) ∧
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
          true pointers cells false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ d ∈ P, ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.BigLet { primitives with call := R }
              (countedDecIds code ++ ids code) declaration)
    (dropsPre : DropsPre P ids pre)
    (primitivesKeep : primitives.KeepsBig) :
    ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave name arguments state finalState result) →
      CallsRefineWith
        (fun name function resultTyped arguments state finalState result =>
          pre name arguments state →
            EntriesRun (ClightCallRunAtWarm (WithCounts 0 (MpzTied ghost.headed entry)) warm
              program runtime projectionIds) P name function resultTyped arguments state
              finalState result)
        P functions R →
      ∀ d ∈ P, ∀ body, d.value = .code body → ∀ function, functions d.name = some function →
        ∀ arguments state entryState result bodyState,
          ParametersTyped d.params.toList arguments →
          pre d.name arguments state →
          bindParams (CertiLean.Runtime.model primitives) d.params.toList arguments
              (Source.Model.enter state) = some entryState →
          Exec (Source.withCall (CertiLean.Runtime.model primitives) R) .empty entryState body
              (.returned result bodyState) →
          ClightCallRunAtWarm (WithCounts 0 (MpzTied ghost.headed entry)) warm program runtime
            projectionIds function (GeneratedValueType · d.type)
            (nonvoidEntries d.params.toList arguments) state
            (Source.Model.leave state bodyState) result := by
  have free : ∀ d ∈ P, ∀ body, d.value = .code body → CertiLean.DelFree body :=
    fun d member body value => ContractLine.checkCountedWith_delFree (lines d member body value)
  have length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length := fun d member _ mapped => by
    obtain ⟨callee, rfl, _, functionLookup, _, _⟩ := callees d member
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact callee.parameters_length
  intro R closed entries d member code isCode function mapped arguments state entryState result
    bodyState typed held bound execution
  obtain ⟨callee, rfl, baseContext_eq, functionLookup, placed, bodyReady⟩ := callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases isCode.symm.trans callee.value
  exact (framed.headed.dropsKeeps projectionIds entry).callRunNatsWarm (fun tied => tied.2)
    checkedProgramInput baseContext_eq bodyReady (lines _ member _ callee.value) value transport
    mono placed valueTyped cellsWarm
    (fun _ _ _ _ _ called =>
      Source.closedCall_of_le (fun _ _ _ _ _ prim => .inl (.inl prim)) (closed _ _ _ _ _ called))
    (TableCallsRefineAt.of_closedCall (fun _ _ _ _ _ => id) closed)
    (TableCallsRefineAt.of_closedCall (T := Source.Model.NatCallOp.table)
      (fun _ _ _ _ _ => id) closed)
    (fun _ _ _ _ _ _ _ outside called =>
      Source.prim_of_closedCall_outside outside
        (Source.Model.closedCall_withArrayCalls (closed _ _ _ _ _ called)))
    (fun entry entryMember _ _ _ _ call => staticReads entry entryMember (closed _ _ _ _ _ call))
    (fun entry entryMember _ _ _ _ call => onceReads entry entryMember (closed _ _ _ _ _ call))
    (invariant := fun source =>
      source.HeapBelowNext ∧ source.DropsBig (countedDecIds callee.code ++ ids callee.code))
    (fun holds _ found => holds.2 (List.mem_append_left _ found))
    (fun holds step => step.keepsBigBelow.dropsBig holds)
    (fun holds set => set.keepsBigBelow.dropsBig holds)
    (fun holds set => set.keepsBigBelow.dropsBig holds)
    (fun holds decrement => decrement.keepsBigBelow.dropsBig holds)
    (fun declaration found =>
      CertiLean.Runtime.State.DropsBig.letPreserves_bigLet
        (primitivesKeep.closedCall primitivesKeep.call free closed)
        (bigLets R closed _ member _ callee.value declaration found))
    length entries
    (fun _ found _ _ value_eq _ _ holds =>
      dropsPre.calls _ member _ callee.value _ found _ _ value_eq holds.2)
    typed bound
    (fun bounded =>
      CertiLean.Runtime.State.DropsBig.of_enter_bindParams
        (primitives := { primitives with call := R })
        ((Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives) R _ _ _).trans
          bound)
        bounded (dropsPre.big _ member _ callee.value held))
    execution

/-- `warmBigLets P reads drops code`: `code` passes `countedBigLets P [] drops`, and each `let` of
`code` on the contract route with count steps (`ContractLine.countedLets`) whose destination has
the name of a local of `drops` has a value that is no full application of a name of `reads`
(`warmBigLetsModule_bigLet`). -/
def warmBigLets (P : List (Decl .impure)) (reads : List Name) (drops : List FVarId)
    (code : Code .impure) : Bool :=
  countedBigLets P [] drops code &&
    (ContractLine.countedLets code).all fun declaration =>
      drops.all (fun objectId => decide (objectId.name ≠ declaration.fvarId.name)) ||
        match declaration.value with
        | .fap name _ => !reads.contains name
        | _ => true

/-- `warmBigLetsModule P reads`: the body of every declaration of `P` passes `warmBigLets P reads`
at its dropped locals and the arguments of its calls of `P` (`countedDecIds code ++
countedCallIds P code`). -/
def warmBigLetsModule (P : List (Decl .impure)) (reads : List Name) : Bool :=
  P.all fun d =>
    match d.value with
    | .code code => warmBigLets P reads (countedDecIds code ++ countedCallIds P code) code
    | _ => true

/-- Check a single counted fragment, including a suffix whose caller is outside
the declaration table. Only the bindings in this fragment need numeric facts. -/
theorem warmBigLets_bigLet {P : List (Decl .impure)} {reads : List Name}
    {code : Code .impure} {drops : List FVarId}
    (test : warmBigLets P reads drops code = true)
    {stored : Name → Option CertiLean.Runtime.Value}
    (storedReads : ∀ name, (stored name).isSome = true → name ∈ reads) :
    ∀ R : Source.CallRel (CertiLean.Runtime.model
        ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P))),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P)))
          P ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P)).call
          Source.Model.enter Source.Model.leave name arguments state finalState result) →
      ∀ declaration ∈ ContractLine.countedLets code,
          CertiLean.Runtime.BigLet
            { (Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P) with
              call := R }
            drops declaration := by
  intro R closed declaration found
  simp only [warmBigLets, Bool.and_eq_true] at test
  have unread := List.all_eq_true.mp test.2 declaration found
  simp only [Bool.or_eq_true] at unread
  rcases unread with fresh | unread
  · exact CertiLean.Runtime.BigLet.of_fresh fun objectId member =>
      of_decide_eq_true (List.all_eq_true.mp fresh objectId member)
  · rcases countedBigLets_sound test.1 declaration found with fresh | big | ⟨_, _, _, named⟩
    · exact CertiLean.Runtime.BigLet.of_fresh fresh
    · refine CertiLean.Runtime.BigLet.of_bigCalls rfl closed big ?_
      intro name arguments called values source later result step bounded _ heap
      rw [called] at unread
      have other : stored name = none := by
        cases stored_eq : stored name with
        | none => rfl
        | some _ =>
            have mem := storedReads name (by rw [stored_eq]; rfl)
            exact absurd mem (by simpa using unread)
      have primitive : Source.Model.prims.call name values source later result := by
        have warmStep :
            (Source.Model.prims.withWarmCells stored).call name values source later result := step
        rwa [CertiLean.Runtime.Primitives.withWarmCells_call_other other] at warmStep
      exact Source.Model.Prim.bigAt primitive bounded heap
    · cases named

/-- **The `let`s of a module that passes `warmBigLetsModule` evaluate to big numbers over the warm
reads.** Over the source primitives whose calls of the names with a stored value in `stored`
answer the warm read (`Primitives.withWarmCells`), with the partial applications at the arities of
`P`, when every name with a stored value is in `reads` (`storedReads`), each `let` of the body of a
declaration of a module `P` that passes `warmBigLetsModule P reads` is a `BigLet` at the dropped
locals and the arguments of the calls of `P` of the body under every call relation `R` within the
closed calls of `P`: its destination has the name of none of them (`BigLet.of_fresh`), or its
value is one of `CertiLean.Runtime.bigLetValue P` that calls no name of `reads`, which is then a
call of a modeled extern (`Primitives.withWarmCells_call_other`, `Source.Model.Prim.bigAt`;
`BigLet.of_bigCalls`). It holds for every module. -/
theorem warmBigLetsModule_bigLet {P : List (Decl .impure)} {reads : List Name}
    (checked : warmBigLetsModule P reads = true)
    {stored : Name → Option CertiLean.Runtime.Value}
    (storedReads : ∀ name, (stored name).isSome = true → name ∈ reads) :
    ∀ R : Source.CallRel (CertiLean.Runtime.model
        ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P))),
      (∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall
          (rt := CertiLean.Runtime.model
            ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P)))
          P ((Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P)).call
          Source.Model.enter Source.Model.leave name arguments state finalState result) →
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ∀ declaration ∈ ContractLine.countedLets code,
          CertiLean.Runtime.BigLet
            { (Source.Model.prims.withWarmCells stored).withPartialApply (GlobalInfo.ofDecls P) with
              call := R }
            (countedDecIds code ++ countedCallIds P code) declaration := by
  intro R closed d member code value_eq declaration found
  have test := List.all_eq_true.mp checked d member
  rw [value_eq] at test
  exact warmBigLets_bigLet test storedReads R closed declaration found

/-- `ClightCallRunAtWarm` holds at every weaker result predicate. -/
theorem ClightCallRunAtWarm.mono
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped weaker : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (ran :
      ClightCallRunAtWarm good warm program runtime projectionIds function resultTyped arguments
        state finalState result)
    (weaken : resultTyped result → weaker result) :
    ClightCallRunAtWarm good warm program runtime projectionIds function weaker arguments state
      finalState result :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation holds reservedValid warmed related casted =>
    let ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
        finalGood, valueRelated, typed⟩ :=
      ran reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary relation holds reservedValid warmed related casted
    ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final, finalGood,
      valueRelated, weaken typed⟩

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
**The knot of the members of a module with checked drops, ground statics and once cells, from
the calls of a precondition of the drops.**

For a checked program assembled from `certified` (`checkedProgramInput`), source primitives
`primitives` that keep the big numbers (`primitivesKeep`), a runtime `base ghost`, a ghost
`ghostOf entry entryHeap` with the frame law at every entry world and entry heap (`framed`), a
module `P` and a function map `functions`: if at the headed ghost of every entry world and entry
heap every declaration of `P` has a generated callee whose function `functions` gives its name,
whose statics `pointers` are placed in every world of `warm` and whose body is certified at
`counted = true`, with the ground reads of `pointers`, the once reads of `cells` and at `drops`
over `primitives` with the partial applications of `P` (`callees`), every body passes
`ContractLine.checkCountedWith drops excluded checked` (`lines`), `warm` passes to later worlds and
larger sets of reserved blocks and fills the cells with values of their types (`transport`,
`mono`, `cellsWarm`, `valueTyped`), the closed calls of the names of the tables leave the state
unchanged and return their values (`staticReads`, `onceReads`), the `let`s of every body are
`BigLet`s at its dropped locals and the locals `ids code` under every call relation within the
closed calls (`bigLets`), `pre` is a precondition of the drops at `ids` (`dropsPre`, `DropsPre`),
and the primitive calls refine at `ClightCallRunAtWarm` from the calls of `pre`
(`primitiveEntries`), then the function that `functions` gives the name of a declaration of `P`
refines its body from the caller worlds of `warm` (`CountedDropsWarmModuleCallRefinesOn pre`).
The bodies are `MpzGhost.Framed.countedDropsBodiesRefineOnWarm` and the knot is
`callsRefineWith_closeCalls` at the run from that precondition. It holds for every program and every
source primitives.
-/
theorem countedDropsWarmModuleCallRefinesOn_of
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {primitives : CertiLean.Runtime.Primitives}
    (primitivesKeep : primitives.KeepsBig) {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {drops : Bool}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap), ∀ d ∈ P,
        ∃ callee : GeneratedCallee program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed),
          callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
              allocation memory) ∧
          CalleeBodyReadyWith certified program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed) projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee true pointers
            cells false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave name arguments state finalState result) →
        ∀ d ∈ P, ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.BigLet
              { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R }
              (countedDecIds code ++ ids code) declaration)
    (dropsPre : DropsPre P ids pre)
    (primitiveEntries :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineWith
          (fun name function resultTyped arguments state finalState result =>
            pre name arguments state →
              EntriesRun
                (ClightCallRunAtWarm (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
                  warm program
                  (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                    (ghostOf entry entryHeap).headed) projectionIds)
                P name function resultTyped arguments state finalState result)
          P functions primitives.call)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedDropsWarmModuleCallRefinesOn pre primitives base ghostOf program projectionIds warm P
      function declaration code := by
  intro entry entryHeap arguments state entryState result bodyState typed big bound execution
  have bodies := (framed entry entryHeap).countedDropsBodiesRefineOnWarm (entry := entry)
    checkedProgramInput value (callees entry entryHeap) lines transport mono valueTyped cellsWarm
    staticReads onceReads bigLets dropsPre
    (primitivesKeep.withPartialApply _)
  have entries := callsRefineWith_closeCalls
    (run := fun name function resultTyped arguments state finalState result =>
      pre name arguments state →
        EntriesRun
          (ClightCallRunAtWarm (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
            warm program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed) projectionIds)
          P name function resultTyped arguments state finalState result)
    (fun _ _ _ _ _ _ _ _ weaken ran held =>
      EntriesRun.imp (ran held) fun _ run => run.mono weaken)
    (primitiveEntries entry entryHeap)
    (fun _ closed refined d dMember body isBody function mapped arguments state entryState result
        bodyState typed bound execution held =>
      .inl ⟨d, dMember, rfl, bodies _ closed refined d dMember body isBody function mapped
        arguments state entryState result bodyState typed held bound execution⟩)
  exact bodies (primitives.closeCalls P).call (fun _ _ _ _ _ call => call) entries declaration
    member code isCode function mapped arguments state entryState result bodyState typed big
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
      (primitives.closeCalls P).call _ _ _).symm.trans bound)
    execution

/--
**The knot of the members of a module with checked drops, ground statics and once cells.**

For a checked program assembled from `certified` (`checkedProgramInput`), source primitives
`primitives` that keep the big numbers (`primitivesKeep`), a runtime `base ghost`, a ghost
`ghostOf entry entryHeap` with the frame law at every entry world and entry heap (`framed`), a
module `P` and a function map `functions`: if at the headed ghost of every entry world and entry
heap every declaration of `P` has a generated callee whose function `functions` gives its name,
whose statics `pointers` are placed in every world of `warm` and whose body is certified at
`counted = true`, with the ground reads of `pointers`, the once reads of `cells` and at `drops`
over `primitives` with the partial applications of `P` (`callees`), every body passes
`ContractLine.checkCountedWith drops excluded checked` (`lines`), `warm` passes to later worlds and
larger sets of reserved blocks and fills the cells with values of their types (`transport`,
`mono`, `cellsWarm`, `valueTyped`), the closed calls of the names of the tables leave the state
unchanged and return their values (`staticReads`, `onceReads`), the `let`s of every body are
`BigLet`s at its dropped locals and the arguments of its calls of `P` (`countedCallIds`) under
every call relation within the closed calls (`bigLets`), and the primitive calls refine at
`ClightCallRunAtWarm` from the calls of `countedBigArguments P` (`primitiveEntries`), then the
function that `functions` gives the name of a declaration of `P` refines its body from the caller
worlds of `warm` (`CountedDropsWarmModuleCallRefinesAtPrims`). It is
`countedDropsWarmModuleCallRefinesOn_of` at the locals `countedCallIds P` and the precondition
`countedBigArguments P` (`countedBigArguments_dropsPre`). It holds for every program and every
source primitives.
-/
theorem countedDropsWarmModuleCallRefinesAt_of
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {primitives : CertiLean.Runtime.Primitives}
    (primitivesKeep : primitives.KeepsBig) {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed)
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)} {drops : Bool}
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop} (value : Name → SourceValue)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap), ∀ d ∈ P,
        ∃ callee : GeneratedCallee program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed),
          callee.declaration = d ∧ callee.baseContext = resolved.context runtimeBoundary ∧
          functions d.name = some callee.lowered.function ∧
          (∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
            (StaticValues.mk pointers value).PlacedAt callee.directContext program.input reserved
              allocation memory) ∧
          CalleeBodyReadyWith certified program
            (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
              (ghostOf entry entryHeap).headed) projectionIds P
            (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions callee true pointers
            cells false drops callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (transport : WarmTransport warm) (mono : WarmMono warm)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (cellsWarm :
      ∀ ⦃reserved allocation memory⦄, warm reserved allocation memory →
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm program.input
          reserved allocation memory)
    (staticReads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (bigLets :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
            P (primitives.withPartialApply (GlobalInfo.ofDecls P)).call Source.Model.enter
            Source.Model.leave name arguments state finalState result) →
        ∀ d ∈ P, ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.BigLet
              { primitives.withPartialApply (GlobalInfo.ofDecls P) with call := R }
              (countedDecIds code ++ countedCallIds P code) declaration)
    (primitiveEntries :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        CallsRefineWith
          (fun name function resultTyped arguments state finalState result =>
            countedBigArguments P name arguments state →
              EntriesRun
                (ClightCallRunAtWarm (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
                  warm program
                  (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                    (ghostOf entry entryHeap).headed) projectionIds)
                P name function resultTyped arguments state finalState result)
          P functions primitives.call)
    {declaration : Decl .impure} (member : declaration ∈ P)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedDropsWarmModuleCallRefinesAtPrims primitives base ghostOf program projectionIds warm P
      function declaration code :=
  countedDropsWarmModuleCallRefinesOn_of primitivesKeep framed checkedProgramInput value callees
    lines transport mono valueTyped cellsWarm staticReads onceReads bigLets
    (countedBigArguments_dropsPre P) primitiveEntries member isCode mapped

end CertiLean.EndToEnd

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- The claim of the contract module route with checked drops, ground statics and once reads:
`CountedDropsWarmModuleCallRefinesAtPrims` at the base runtime `dispatcher program` of every ghost,
the ghost `MpzGhost.withWord` and `dispatcherIds`, over the source primitives whose calls of the
names of the table of statics `pointers` and the table of once cells `cells` return their values
`value` (`Closing.tablesStored`), from the caller worlds where the statics are placed at the
direct context of every input of `members` and the cells are warm (`Closing.TablesWarm`). -/
def CountedDropsTablesModuleCallRefines (program : CheckedProgram) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesAtPrims
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (fun _ => dispatcher program) MpzGhost.withWord program dispatcherIds
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

/-- `CountedDropsTablesModuleCallRefines` from the calls of a precondition `pre`:
`CountedDropsWarmModuleCallRefinesOn pre` at the base runtime `dispatcher program` of every ghost,
the ghost `MpzGhost.withWord` and `dispatcherIds`, over the source primitives whose calls of the
names of the table of statics `pointers` and the table of once cells `cells` return their values
`value` (`Closing.tablesStored`), from the caller worlds where the statics are placed at the
direct context of every input of `members` and the cells are warm (`Closing.TablesWarm`). -/
def CountedDropsTablesModuleCallRefinesOn
    (pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop)
    (program : CheckedProgram) (members : List Closing.Input)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) (value : Name → SourceValue)
    (P : List (Decl .impure)) (function : Clight.Function) (declaration : Decl .impure)
    (code : Code .impure) : Prop :=
  CountedDropsWarmModuleCallRefinesOn pre
    (Source.Model.prims.withWarmCells (Closing.tablesStored pointers cells value))
    (fun _ => dispatcher program) MpzGhost.withWord program dispatcherIds
    (Closing.TablesWarm members program.input pointers cells value) P function declaration code

namespace Closing.Input

open CertiLean.EmitC.SemanticBridge

variable {input : Input}

/--
**The members of a module with checked drops, ground statics and once reads refine from the calls
of a precondition of the drops, over the placed statics and the warm cells, at every runtime and
ghost whose primitive calls refine.**

For an input, a runtime `base ghost`, a ghost `ghostOf entry entryHeap` with the frame law at every
entry world and entry heap (`framed`), a module `members` none of whose names is a modeled extern
(`notExtern`), a table of ground statics `pointers` and a table of once cells `cells`, none of
whose names is a declaration of the module (`undeclared`), and a function map `functions` that is
none at the names of the tables and `baseMap` elsewhere (`functions_eq`): if at the headed ghost of
`ghostOf entry entryHeap` of every entry world and entry heap every declaration `d` of the module
has a generated callee at `ContractLayer.extend (base ghost) ghost`, emitted in the context of the
function section of `input`, whose lowered function `functions` maps the name of `d` to, whose
direct context is that of an input of `members`, whose context calls no name of the tables as a
standard extern, with a body certified at `counted = true`, with the ground reads of `pointers`,
the once reads of `cells` and at `drops` over the top-half primitives with the partial
applications at the arities of the module (`callees`), every body passes
`ContractLine.checkCountedWith drops excluded checked` (`lines`), the `let`s of the module are
`BigLet`s at the dropped locals and the locals `ids code` over the stored values of the tables
under every call relation within the closed calls (`bigLets`), `pre` is a precondition of the
drops at `ids` (`dropsPre`, `DropsPre`), and the calls of the source primitives
refine at `baseMap` at the headed ghost of every entry world and entry heap (`primitives`), then
for every value `value` of the generated type of each cell (`valueTyped`) every member refines
under the closed calls of the module over the stored values of the tables, from the caller worlds
where the statics are placed with the values `value` and the cells are warm with them
(`Closing.TablesWarm`), from the calls of `pre` (`CountedDropsWarmModuleCallRefinesOn pre`).

It is `countedDropsWarmModuleCallRefinesOn_of` at `Closing.TablesWarm`
(`Closing.tablesWarm_transport`, `Closing.tablesWarm_mono`) over `Closing.tablesStored`, whose names
are those of the entries (`Closing.exists_mem_of_tablesStored`): the bodies are certified over the
warm reads (`CalleeBodyReadyWith.withWarmCells`), a closed call of the name of an entry returns its
stored value (`closedCall_read`), and the primitive calls are `primitives` at the map without the
tables (`CallsRefineWith.withWarmCells`), from all the arguments at the names that the module does
not declare (`CallsRefineOn.entries`, `primsCall_outside`). It holds for every program, runtime and
ghost.
-/
theorem countedDropsTablesWarmOn_of {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed) {members : List Input}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {drops : Bool} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {functions baseMap : Name → Option Clight.Function}
    (functions_eq :
      ∀ name, functions name =
        if pointers.any (·.1 == name) then none
        else if cells.any (·.1 == name) then none else baseMap name)
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ pointer ∈ pointers, d.name ≠ pointer.1) ∧ ∀ cellEntry ∈ cells, d.name ≠ cellEntry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              functions d.name = some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                  (ghostOf entry entryHeap).headed) projectionIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                functions callee true pointers cells false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (value : Name → SourceValue) {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ R : Source.CallRel (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells (tablesStored pointers cells value)).withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration)))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              ((Source.Model.prims.withWarmCells
                  (tablesStored pointers cells value)).withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration))))
            (members.map Input.declaration)
            ((Source.Model.prims.withWarmCells (tablesStored pointers cells value)).withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration))).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.BigLet
              { (Source.Model.prims.withWarmCells
                    (tablesStored pointers cells value)).withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)) with call := R }
              (countedDecIds code ++ ids code) declaration)
    (dropsPre : DropsPre (members.map Input.declaration) ids pre)
    (primitives :
      ∀ entry entryHeap,
        CallsRefineAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
          input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds (members.map Input.declaration) baseMap Source.Model.prims.call)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedDropsWarmModuleCallRefinesOn pre
      (Source.Model.prims.withWarmCells (tablesStored pointers cells value)) base ghostOf
      input.program projectionIds (TablesWarm members input.program.input pointers cells value)
      (members.map Input.declaration) function declaration code := by
  have restricts :
      ∀ name function, functions name = some function → baseMap name = some function := by
    intro name function mapped
    rw [functions_eq] at mapped
    split at mapped
    · cases mapped
    · split at mapped
      · cases mapped
      · exact mapped
  have unmapped : ∀ name,
      (tablesStored pointers cells value name).isSome = true → functions name = none := by
    intro name found
    rw [functions_eq]
    rcases exists_mem_of_tablesStored found with
      ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
    · have named : (pointers.any fun other => other.1 == pointer.1) = true :=
        List.any_eq_true.mpr ⟨pointer, pointerMember, beq_self_eq_true pointer.1⟩
      simp only [named, ↓reduceIte]
    · have named : (cells.any fun other => other.1 == cellEntry.1) = true :=
        List.any_eq_true.mpr ⟨cellEntry, cellMember, beq_self_eq_true cellEntry.1⟩
      simp only [named, ↓reduceIte, ite_self]
  have outside : ∀ d ∈ members.map Input.declaration, d.name ∉ Source.primNames := fun _ found => by
    obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp found
    exact notExtern entry entryMember
  exact countedDropsWarmModuleCallRefinesOn_of (certified := input.programCertificate)
    (Source.Model.prims_keepsBig.withWarmCells _) framed
    (projectionIds := projectionIds) rfl value
    (fun entry entryHeap d dMember => by
      obtain ⟨callee, named, baseContext_eq, functionLookup, ⟨holder, holderMember, context_eq⟩,
        staticExterns, cellExterns, bodyReady⟩ := callees entry entryHeap d dMember
      refine ⟨callee, named, baseContext_eq, functionLookup, ?_,
        CalleeBodyReadyWith.withWarmCells (stored := tablesStored pointers cells value) ?_
          unmapped bodyReady⟩
      · intro _ _ _ holds
        rw [context_eq]
        exact holds.1 holder holderMember
      · intro name info cName found required
        rcases exists_mem_of_tablesStored found with
          ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
        · exact staticExterns pointer pointerMember info cName required
        · exact cellExterns cellEntry cellMember info cName required)
    lines (tablesWarm_transport members _ pointers cells value)
    (tablesWarm_mono members _ pointers cells value) valueTyped (fun _ _ _ holds => holds.2)
    (fun pointer pointerMember _ _ _ _ call =>
      closedCall_read
        (primitives :=
          (Source.Model.prims.withWarmCells (tablesStored pointers cells value)).withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration)))
        (fun primitive =>
          CertiLean.Runtime.Primitives.withWarmCells_call_eq
            (tablesStored_of_static pointerMember) primitive)
        (fun d dMember => (undeclared d dMember).1 pointer pointerMember) call)
    (fun cellEntry cellMember _ _ _ _ call =>
      closedCall_read
        (primitives :=
          (Source.Model.prims.withWarmCells (tablesStored pointers cells value)).withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration)))
        (fun primitive =>
          CertiLean.Runtime.Primitives.withWarmCells_call_eq
            (tablesStored_of_cell cellMember) primitive)
        (fun d dMember => (undeclared d dMember).2 cellEntry cellMember) call)
    bigLets dropsPre
    (fun entry entryHeap =>
      CallsRefineWith.withWarmCells
        ((CallsRefineOn.entries (pre := pre)
            (primsCall_outside outside)
            (CallsRefineAt.on fun name arguments state finalState result typed function found =>
              primitives entry entryHeap name arguments state finalState result typed function
                (restricts name function found))).imp
          fun _ _ _ _ _ _ _ ran held => (ran held).imp fun _ run =>
            fun reserved allocation memory argumentValues caller callerLocals callerTemps
                continuation temporary relation holds reservedValid _ related casted =>
              run reserved allocation memory argumentValues caller callerLocals callerTemps
                continuation temporary relation holds reservedValid related casted)
        fun name _ found => unmapped name (Option.isSome_iff_exists.mpr ⟨_, found⟩))
    member isCode mapped

/--
**The members of a module with checked drops, ground statics and once reads refine from big
arguments at the dropped parameters, over the placed statics and the warm cells, at every runtime
and ghost whose primitive calls refine.**

For an input, a runtime `base ghost`, a ghost `ghostOf entry entryHeap` with the frame law at every
entry world and entry heap (`framed`), a module `members` none of whose names is a modeled extern
(`notExtern`), a table of ground statics `pointers` and a table of once cells `cells`, none of
whose names is a declaration of the module (`undeclared`), and a function map `functions` that is
none at the names of the tables and `baseMap` elsewhere (`functions_eq`): if at the headed ghost of
`ghostOf entry entryHeap` of every entry world and entry heap every declaration `d` of the module
has a generated callee at `ContractLayer.extend (base ghost) ghost`, emitted in the context of the
function section of `input`, whose lowered function `functions` maps the name of `d` to, whose
direct context is that of an input of `members`, whose context calls no name of the tables as a
standard extern, with a body certified at `counted = true`, with the ground reads of `pointers`,
the once reads of `cells` and at `drops` over the top-half primitives with the partial
applications at the arities of the module (`callees`), every body passes
`ContractLine.checkCountedWith drops excluded checked` (`lines`), the `let`s of the module pass
`warmBigLetsModule` at the names of the tables (`bigLets`), and the calls of the source primitives
refine at `baseMap` at the headed ghost of every entry world and entry heap (`primitives`), then
for every value `value` of the generated type of each cell (`valueTyped`) every member refines
under the closed calls of the module over the stored values of the tables, from the caller worlds
where the statics are placed with the values `value` and the cells are warm with them
(`Closing.TablesWarm`), from big arguments at the parameters that it drops or passes to a call of
the module.

It is `countedDropsTablesWarmOn_of` at the locals `countedCallIds` and the precondition
`countedBigArguments` (`countedBigArguments_dropsPre`), whose `let`s are
`warmBigLetsModule_bigLet` at the names of the entries (`Closing.exists_mem_of_tablesStored`). It
holds for every program, runtime and ghost.
-/
theorem countedDropsTablesWarm_of {base : MpzGhost → Runtime.Interface}
    {ghostOf : BlockAllocation → CertiLean.Runtime.Heap → MpzGhost}
    (framed : ∀ entry entryHeap, (ghostOf entry entryHeap).Framed) {members : List Input}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {drops : Bool} {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {functions baseMap : Name → Option Clight.Function}
    (functions_eq :
      ∀ name, functions name =
        if pointers.any (·.1 == name) then none
        else if cells.any (·.1 == name) then none else baseMap name)
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ pointer ∈ pointers, d.name ≠ pointer.1) ∧ ∀ cellEntry ∈ cells, d.name ≠ cellEntry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                (ghostOf entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              functions d.name = some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
                  (ghostOf entry entryHeap).headed) projectionIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                functions callee true pointers cells false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (bigLets :
      warmBigLetsModule (members.map Input.declaration)
        (pointers.map (·.1) ++ cells.map (·.1)) = true)
    (primitives :
      ∀ entry entryHeap,
        CallsRefineAt (WithCounts 0 (MpzTied (ghostOf entry entryHeap).headed entry))
          input.program
          (ContractLayer.extend (base (ghostOf entry entryHeap).headed)
            (ghostOf entry entryHeap).headed)
          projectionIds (members.map Input.declaration) baseMap Source.Model.prims.call)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    CountedDropsWarmModuleCallRefinesAtPrims
      (Source.Model.prims.withWarmCells (tablesStored pointers cells value)) base ghostOf
      input.program projectionIds (TablesWarm members input.program.input pointers cells value)
      (members.map Input.declaration) function declaration code :=
  countedDropsTablesWarmOn_of framed functions_eq undeclared callees notExtern lines value
    (warmBigLetsModule_bigLet bigLets fun name found => by
      rcases exists_mem_of_tablesStored found with
        ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
      · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨pointer, pointerMember, rfl⟩))
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨cellEntry, cellMember, rfl⟩)))
    (countedBigArguments_dropsPre _) primitives valueTyped member isCode mapped

/--
**The members of a module with checked drops, ground statics and once reads refine from the calls
of a precondition of the drops, over the placed statics and the warm cells (claim level 1 under
the contract scope).**

For an input whose `CalleeEntryReady` holds, links `links` of extern names with Clight functions,
the slices of the selected contracts, a module `members` none of whose names is a modeled extern
(`notExtern`), a table of ground statics `pointers` and a table of once cells `cells`, none of
whose names is a declaration of the module (`undeclared`): if at the headed ghost of
`MpzGhost.withWord entry entryHeap` of every entry world and entry heap every declaration `d` of
the module has a generated callee at `ContractLayer.extend (dispatcher input.program) ghost`,
emitted in the context of the function section of `input`, whose lowered function
`input.contractModuleTableFunctions … pointers cells` maps the name of `d` to, whose direct context
is that of an input of `members`, whose context calls no name of the tables as a standard extern,
with a body certified at `counted = true`, with the ground reads of `pointers`, the once reads of
`cells` and at `drops` over the top-half primitives with the partial applications at the arities
of the module (`callees`), every body passes `ContractLine.checkCountedWith drops excluded checked`
(`lines`), the `let`s of the module are `BigLet`s at the dropped locals and the locals `ids code`
over the stored values of the tables (`bigLets`) and `pre` is a precondition of the drops at `ids`
(`dropsPre`), then for every value `value` of the generated type of each cell (`valueTyped`) every
member refines under the closed calls of the module and the contracts over the stored values of
the tables, from the caller worlds where the statics are placed with the values `value` and the
cells are warm with them, from the calls of `pre` (`CountedDropsTablesModuleCallRefinesOn pre`).

It is `countedDropsTablesWarmOn_of` at the base runtime `dispatcher input.program`, the frame law
`MpzGhost.withWord_framed` and the primitive calls of
`CalleeEntryReady.countedModulePrimitivesRefineAt`. It holds for every program.
-/
theorem CalleeEntryReady.countedDropsTablesModuleCallRefinesOn_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {drops : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ pointer ∈ pointers, d.name ≠ pointer.1) ∧ ∀ cellEntry ∈ cells, d.name ≠ cellEntry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (dispatcher input.program)
                (MpzGhost.withWord entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleTableFunctions members links selection false intIds pointers
                  cells d.name = some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend (dispatcher input.program)
                  (MpzGhost.withWord entry entryHeap).headed) dispatcherIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleTableFunctions members links selection false intIds pointers
                  cells)
                callee true pointers cells false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (value : Name → SourceValue) {ids : Code .impure → List FVarId}
    {pre : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    (bigLets :
      ∀ R : Source.CallRel (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells (tablesStored pointers cells value)).withPartialApply
            (GlobalInfo.ofDecls (members.map Input.declaration)))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              ((Source.Model.prims.withWarmCells
                  (tablesStored pointers cells value)).withPartialApply
                (GlobalInfo.ofDecls (members.map Input.declaration))))
            (members.map Input.declaration)
            ((Source.Model.prims.withWarmCells (tablesStored pointers cells value)).withPartialApply
              (GlobalInfo.ofDecls (members.map Input.declaration))).call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
          ∀ declaration ∈ ContractLine.countedLets code,
            CertiLean.Runtime.BigLet
              { (Source.Model.prims.withWarmCells
                    (tablesStored pointers cells value)).withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)) with call := R }
              (countedDecIds code ++ ids code) declaration)
    (dropsPre : DropsPre (members.map Input.declaration) ids pre)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctions members links selection false intIds pointers cells
        declaration.name = some function) :
    CountedDropsTablesModuleCallRefinesOn pre input.program members pointers cells value
      (members.map Input.declaration) function declaration code :=
  countedDropsTablesWarmOn_of (base := fun _ => dispatcher input.program) MpzGhost.withWord_framed
    (functions := input.contractModuleTableFunctions members links selection false intIds pointers
      cells)
    (fun _ => rfl) undeclared callees notExtern lines value bigLets dropsPre
    (fun entry entryHeap =>
      ready.countedModulePrimitivesRefineAt notExtern links linked
        (dataRuntimeIncludes_dispatcher input.program).isScalar sliced
        (MpzGhost.withWord_framed entry entryHeap).headed)
    valueTyped member isCode mapped

/--
**The members of a module with checked drops, ground statics and once reads refine from big
arguments at the dropped parameters, over the placed statics and the warm cells (claim level 1
under the contract scope).**

For an input whose `CalleeEntryReady` holds, links `links` of extern names with Clight functions,
the slices of the selected contracts, a module `members` none of whose names is a modeled extern
(`notExtern`), a table of ground statics `pointers` and a table of once cells `cells`, none of
whose names is a declaration of the module (`undeclared`): if at the headed ghost of
`MpzGhost.withWord entry entryHeap` of every entry world and entry heap every declaration `d` of
the module has a generated callee at `ContractLayer.extend (dispatcher input.program) ghost`,
emitted in the context of the function section of `input`, whose lowered function
`input.contractModuleTableFunctions … pointers cells` maps the name of `d` to, whose direct context
is that of an input of `members`, whose context calls no name of the tables as a standard extern,
with a body certified at `counted = true`, with the ground reads of `pointers`, the once reads of
`cells` and at `drops` over the top-half primitives with the partial applications at the arities
of the module (`callees`), every body passes `ContractLine.checkCountedWith drops excluded checked`
(`lines`) and the `let`s of the module pass `warmBigLetsModule` at the names of the tables
(`bigLets`), then for every value `value` of the generated type of each cell (`valueTyped`) every
member refines under the closed calls of the module and the contracts over the stored values of
the tables, from the caller worlds where the statics are placed with the values `value` and the
cells are warm with them, from big arguments at the parameters that it drops or passes to a call
of the module (`CountedDropsTablesModuleCallRefines`).

It is `CalleeEntryReady.countedDropsTablesModuleCallRefinesOn_linked` at the locals
`countedCallIds` and the precondition `countedBigArguments` (`countedBigArguments_dropsPre`),
whose `let`s are `warmBigLetsModule_bigLet` at the names of the entries
(`Closing.exists_mem_of_tablesStored`). It holds for every program.
-/
theorem CalleeEntryReady.countedDropsTablesModuleCallRefines_linked
    (ready : input.CalleeEntryReady) {members : List Input} (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {drops : Bool}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (undeclared :
      ∀ d ∈ members.map Input.declaration,
        (∀ pointer ∈ pointers, d.name ≠ pointer.1) ∧ ∀ cellEntry ∈ cells, d.name ≠ cellEntry.1)
    (callees :
      ∀ (entry : BlockAllocation) (entryHeap : CertiLean.Runtime.Heap),
        ∀ d ∈ members.map Input.declaration,
          ∃ callee : GeneratedCallee input.program
              (ContractLayer.extend (dispatcher input.program)
                (MpzGhost.withWord entry entryHeap).headed),
            callee.declaration = d ∧ callee.baseContext = input.resolved.context input.runtime ∧
              input.contractModuleTableFunctions members links selection false intIds pointers
                  cells d.name = some callee.lowered.function ∧
              (∃ holder ∈ members, callee.directContext = holder.directContext) ∧
              (∀ pointer ∈ pointers, ∀ info cName,
                Direct.requireFunction callee.directContext pointer.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              (∀ cellEntry ∈ cells, ∀ info cName,
                Direct.requireFunction callee.directContext cellEntry.1 = .ok info →
                  info.callMode ≠ .standardExtern cName) ∧
              CalleeBodyReadyWith input.programCertificate input.program
                (ContractLayer.extend (dispatcher input.program)
                  (MpzGhost.withWord entry entryHeap).headed) dispatcherIds
                (members.map Input.declaration)
                (Source.Model.prims.withPartialApply
                  (GlobalInfo.ofDecls (members.map Input.declaration)))
                (input.contractModuleTableFunctions members links selection false intIds pointers
                  cells)
                callee true pointers cells false drops callee.code)
    (notExtern : ∀ member ∈ members, member.declaration.name ∉ Source.primNames)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ members.map Input.declaration, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (bigLets :
      warmBigLetsModule (members.map Input.declaration)
        (pointers.map (·.1) ++ cells.map (·.1)) = true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    {declaration : Decl .impure} (member : declaration ∈ members.map Input.declaration)
    {code : Code .impure} (isCode : declaration.value = .code code) {function : Clight.Function}
    (mapped :
      input.contractModuleTableFunctions members links selection false intIds pointers cells
        declaration.name = some function) :
    CountedDropsTablesModuleCallRefines input.program members pointers cells value
      (members.map Input.declaration) function declaration code :=
  ready.countedDropsTablesModuleCallRefinesOn_linked links linked sliced undeclared callees
    notExtern lines value
    (warmBigLetsModule_bigLet bigLets fun name found => by
      rcases exists_mem_of_tablesStored found with
        ⟨pointer, pointerMember, rfl⟩ | ⟨cellEntry, cellMember, rfl⟩
      · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨pointer, pointerMember, rfl⟩))
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨cellEntry, cellMember, rfl⟩)))
    (countedBigArguments_dropsPre _) valueTyped member isCode mapped

end Closing.Input

end CertiLean.EndToEnd

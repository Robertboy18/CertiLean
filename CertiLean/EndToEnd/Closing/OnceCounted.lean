/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.Closing.Once
import CertiLean.Simulation.Concrete.Heap.CountedSteps
import CertiLean.Simulation.Concrete.Heap.HeaderCalls

/-!
# The counted claim of a body that reads once cells and statics

The claim of `EndToEnd/Closing/StaticOnce.lean` for the bodies that also change reference counts:
a body that reads extracted closed terms through their once cells and statics through their
globals, and increments a nonpersistent object, refines from the caller worlds whose statics are
placed, whose once cells are warm and whose memory has the counts of the source state
(`CountsReady 0`, which asks no room beyond the encoding: a count without room saturates to
`RefCount.stuck`). It holds for every program, every table of statics, every once read and every
stored value of the types of the cells:

* `WarmCountedRefinesAt`: `WarmCallRefines` at a runtime interface and projection identifiers,
  from the callers with `CountsReady 0`; `WarmCountedRefines` is it at `EndToEnd.dispatcher`;
* `Closing.Input.CalleeEntryReady.countedCallsRefine_warmLinks`: the closed calls over primitives
  with stored values are counted runs over header links whose names have no stored value;
* `Closing.Input.CalleeEntryReady.onceCellsCountedRefines`: the claim for a body certified with
  the header links `links`, the table `pointers` of the statics and the table `cells` of the once
  cells it reads (`CalleeBodyReadyWith … counted pointers cells false`), for either value of
  `counted`, at every runtime interface and projection identifiers, through
  the counted simulation of the body (`CalleeBodyReadyWith.countedReturnRecursive`, whose
  `groundRead`, `scalarGroundRead` and `onceRead` steps are
  `LocatedEntryRelation.countedGroundReadLetRecursive`, `.countedScalarGroundReadLetRecursive`
  and `.countedOnceReadLetRecursive`) at the root frame of one caller world
  (`GeneratedCallee.returning_of_bodyRecursiveAt`). At the empty table of statics the premise
  `StaticValues.PlacedAt` holds at every caller world.
-/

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
open CertiLean.EmitC.RuntimeRefinement

/--
`WarmCountedRefinesAt program runtime projectionIds stored premise function declaration code`:
`WarmCallRefines` at the runtime interface `runtime` and the projection identifiers `projectionIds`,
from the callers whose memory has the counts of the source state. In the model of the top-half
primitives whose calls of the names with a stored value in `stored` return it
(`Primitives.withWarmCells stored`) and whose calls of `declaration` run its body, every terminating
run of `code` entered with arguments of the parameter types of `declaration`, bound in the frame
`Source.Model.enter state`, to `result` in `bodyState` gives the conclusion of a `ClightCallRun` of
`function` in `clightModel program runtime` at the projection identifiers `projectionIds`, from
`state` to `Source.Model.leave state bodyState` with `result` of the generated type of the result
type of `declaration`, for every caller world at `reserved` blocks whose allocation and memory
satisfy `premise` and whose memory has the counts of `state` in writable count words, stuck counts
accepted (`CountsReady 0`).
-/
def WarmCountedRefinesAt (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (stored : Name → Option SourceValue)
    (premise : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  ∀ arguments state entryState result bodyState,
    ParametersTyped declaration.params.toList arguments →
    bindParams
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCalls [declaration]))
        declaration.params.toList arguments (Source.Model.enter state) = some entryState →
    Exec
        (CertiLean.Runtime.model
          ((Source.Model.prims.withWarmCells stored).closeCalls [declaration]))
        .empty entryState code (.returned result bodyState) →
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value) (caller : Clight.Function)
      (callerLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
      (callerTemps : ClightSemantics.TempEnvironment (clightModel program runtime))
      (continuation : ClightSemantics.Continuation (clightModel program runtime))
      (temporary : Clight.Ident),
      AllocationStateRelation projectionIds reserved allocation state memory →
      CountsReady 0 allocation state memory →
      (∀ block, reserved block → memory.validBlock block) →
      premise reserved allocation memory →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program runtime memory (function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime)
          (Clight1FunctionEntry program runtime)
          (.calling (.internal function) argumentValues
            (.call (some temporary) caller callerLocals callerTemps continuation) memory)
          traces
          (.executing caller .skip continuation callerLocals
            (callerTemps.set temporary resultValue) finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result declaration.type

/-- `WarmCountedRefines program stored premise function declaration code`: `WarmCountedRefinesAt`
at the runtime `EndToEnd.dispatcher program` and the projection identifiers `dispatcherIds`. -/
def WarmCountedRefines (program : CheckedProgram) (stored : Name → Option SourceValue)
    (premise : (Block → Prop) → BlockAllocation → Memory.State → Prop)
    (function : Clight.Function) (declaration : Decl .impure) (code : Code .impure) : Prop :=
  WarmCountedRefinesAt program (dispatcher program) dispatcherIds stored premise function
    declaration code

namespace Closing.Input

variable {input : Input}

/-- **The closed calls of a declaration that reads stored values are counted runs over header
links.** For an input whose `CalleeEntryReady` holds and a list `links` of header-row and conversion
links (`Header.ExternLink`), at every runtime interface `runtime`, projection identifiers
`projectionIds` and `headroom`, the closed calls of the module `[input.declaration]` over the
top-half primitives with the partial applications at the arities of the declaration that read the
stored values `stored` (`Primitives.withWarmCells`) are `CountedCallsRefine` over the lookup of
`links`, when no name with a stored value is a name of `links` (`unlinked`): a linked name has no
stored value, so its call is a call of the source model (`Primitives.withWarmCells_call_other`), a
counted run that keeps the counts of the caller (`Header.countedCallsRefine_externLinks` at the
literal header of the configuration, `Closing.Input.headerCertificates`); it is no call of the
declaration, which is no modeled extern (`CalleeEntryReady.undeclared`). -/
theorem CalleeEntryReady.countedCallsRefine_warmLinks (ready : input.CalleeEntryReady)
    {links : List (Name × Clight.Function)}
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    (runtime : Concrete.Runtime.Interface) (projectionIds : ProjectionHeaderClight.Identifiers)
    {headroom : Nat} {stored : Name → Option SourceValue}
    (unlinked : ∀ name, (stored name).isSome = true → links.lookup name = none) :
    CountedCallsRefine input.program runtime projectionIds [input.declaration]
      (fun name => links.lookup name) headroom
      (Source.closedCall
        (rt := CertiLean.Runtime.model
          ((Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls [input.declaration])).withWarmCells
              stored))
        [input.declaration]
        ((Source.Model.prims.withPartialApply
          (GlobalInfo.ofDecls [input.declaration])).withWarmCells
            stored).call
        Source.Model.enter Source.Model.leave) := by
  obtain ⟨header⟩ := input.headerCertificates.2
  intro name arguments state finalState result call function mapped
  change links.lookup name = some function at mapped
  rcases Source.closedCall_cases call.2 with primitive | ⟨d, member, named, -⟩
  · have unstored : stored name = none := by
      cases found : stored name with
      | none => rfl
      | some _ =>
        rw [unlinked name (by rw [found]; rfl)] at mapped
        cases mapped
    rw [CertiLean.Runtime.Primitives.withWarmCells_call_other unstored] at primitive
    exact Header.countedCallsRefine_externLinks input.programCertificate input.program rfl header
      runtime projectionIds (functions := fun _ => none) (calls := Source.Model.Prim) linked
      ready.undeclared (fun _ _ _ _ _ call => call) (fun _ _ _ _ _ _ => rfl)
      name arguments state finalState result ⟨call.1, primitive⟩ function mapped
  · obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.1 mapped
    have extern :=
      (linked (name, function) (List.mem_append_right before List.mem_cons_self)).mem_primNames
    rw [← named] at extern
    exact absurd extern (ready.undeclared d member)

/--
**The body of a declaration that reads statics and once cells, changes counts and calls header-table
functions refines under its closed calls (claim level 1 under the premises `StaticValues.PlacedAt`,
`OnceStatics.Warm` and `CountsReady 0` of the caller world).**

For an input whose `CalleeEntryReady` holds, the facts `body` of its body (`CalleeBody`), a list
`links` of extern names with Clight functions with `Header.ExternLink` of each (a table body of a
header-row extern over an injective naming, a narrow conversion, the header's `lean_usize_to_nat` or
the body of `lean_uint64_to_nat`), a table `pointers` of statics that passes `staticTableCheck`, and
a table `cells` of entries `(c, type, slot, cell)`, none of whose names is the declaration of the
input (`notOwn`) or is called by the emitter context of the input as a standard extern (`externs`),
when no name of `cells` (`apart`) or of `pointers` (`staticsApart`) is a name of `links` and the
body `input.code` is certified over the generated callee `ready.callee body` of the declaration for
the top-half primitives with the partial applications at the arities of the declaration, the
function map of the lookup of `links`, the statics `pointers` and the once cells `cells`
(`CalleeBodyReadyWith … counted`, for either value of `counted`; at `counted = true` the body
passes the setter check, `guarded`), at a runtime `runtime` and
projection identifiers `projectionIds`, then for all source values `value` whose value at the name
of each entry of `cells` has the IR type of the entry (`GeneratedValueType`), the Clight function
`input.function` refines the body over the stored values of both tables with the values `value`
(`StaticValues.storedWithCells`), from the callers in which the statics are placed at the signatures
of the context of the declaration (`StaticValues.PlacedAt`), the cells are warm (`OnceStatics.Warm`)
and the memory is `CountsReady 0`, at `runtime` and `projectionIds` (`WarmCountedRefinesAt`;
`WarmCountedRefines` at `EndToEnd.dispatcher input.program`). This covers every ground read, every
scalar ground read and every once read at every `let` of the body, in every arm of its `cases`, next
to its increments and its calls of linked header functions (such as the call of `Int32.add` in a sum
of `Int32`s), and, at the empty list of links, every such body with no header call. The certificate
holds over the primitives that read both tables (`CalleeBodyReadyWith.withWarmCells`); its counted
simulation at headroom `0` is `CalleeBodyReadyWith.countedReturnRecursive` at the root frame of the
caller's world, where the statics are placed (`StaticValues.PlacedAt.transport`), every cell is
filled (`RootFrame.OnceFilled.of_warm`) and every read of a name of a table returns its stored value
(`Primitives.withWarmCells_call_eq`; the name is not the declaration, so its closed call is the
primitive call); the calls of the linked names are counted runs that keep the counts of the caller
(`CalleeEntryReady.countedCallsRefine_warmLinks`).
-/
theorem CalleeEntryReady.onceCellsCountedRefines (ready : input.CalleeEntryReady)
    (body : input.CalleeBody) (links : List (Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2)
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (checked : input.staticTableCheck pointers = true)
    (notOwn : ∀ entry ∈ cells, entry.1 ≠ input.declaration.name)
    (externs :
      ∀ entry ∈ cells, ∀ info cName,
        Direct.requireFunction input.directContext entry.1 = .ok info →
          info.callMode ≠ .standardExtern cName)
    (apart : (cells.all fun entry => (links.lookup entry.1).isNone) = true)
    (staticsApart : (pointers.all fun entry => (links.lookup entry.1).isNone) = true)
    {counted : Bool} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (bodyReady :
      CalleeBodyReadyWith input.programCertificate input.program runtime projectionIds
        [input.declaration]
        (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls [input.declaration]))
        (fun name => links.lookup name) (ready.callee body input.program runtime) counted
        pointers cells false false input.code)
    (guarded : counted = true → CertiLean.Runtime.setsGuarded true [] [] input.code = true :=
      by exact fun allowed => absurd allowed Bool.false_ne_true)
    (value : Name → SourceValue)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1) :
    WarmCountedRefinesAt input.program runtime projectionIds
      ((StaticValues.mk pointers value).storedWithCells
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value))
      (fun reserved allocation memory =>
        (StaticValues.mk pointers value).PlacedAt input.directContext input.program.input reserved
            allocation memory ∧
          (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value).Warm
            input.program.input reserved allocation memory)
      input.function input.declaration input.code := by
  obtain ⟨own, staticExterns⟩ := of_staticTableCheck checked
  have unlinked :
      ∀ other, ((StaticValues.mk pointers value).storedWithCells
        (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value) other).isSome = true →
        links.lookup other = none := fun other found => by
    rcases StaticValues.exists_mem_of_storedWithCells found with
      ⟨_, member⟩ | ⟨_, _, member⟩
    · exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp staticsApart _ member)
    · obtain ⟨entry, entryMember, same⟩ := List.mem_map.mp member
      have : entry.1 = other := congrArg Prod.fst same
      subst this
      exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp apart entry entryMember)
  have warmReady := CalleeBodyReadyWith.withWarmCells
    (stored := (StaticValues.mk pointers value).storedWithCells
      (OnceStatics.mk (cells.map fun entry => (entry.1, entry.2.2)) value))
    (fun other otherInfo cName found otherRequired => by
      rcases StaticValues.exists_mem_of_storedWithCells found with
        ⟨_, member⟩ | ⟨_, _, member⟩
      · exact staticExterns _ member otherInfo cName otherRequired
      · obtain ⟨entry, entryMember, same⟩ := List.mem_map.mp member
        have : entry.1 = other := congrArg Prod.fst same
        subst this
        exact externs entry entryMember otherInfo cName otherRequired)
    unlinked bodyReady
  have refined := ready.countedCallsRefine_warmLinks linked runtime projectionIds (headroom := 0)
    unlinked
  have entries :
      CountedCallsRefineEntries input.program runtime projectionIds [input.declaration]
        (fun name => List.lookup name links) 0 _ :=
    CallsRefineWith.entries_of_unmapped
      (run := fun function resultTyped arguments state finalState result =>
        CountedClightCallRun input.program runtime projectionIds function resultTyped 0 0
          arguments state finalState result)
      (Header.lookup_eq_none_of_externLinks linked ready.undeclared) refined
  have returns := (ready.callee body input.program runtime).returnTypesReady
  change ReturnTypeReadiness.CodeReady input.directContext input.declaration.type input.code
    at returns
  intro arguments state entryState result bodyState typed bound execution reserved allocation
    memory argumentValues caller callerLocals callerTemps continuation temporary relation counts
    reservedValid premise related casted
  obtain ⟨placed, warm⟩ := premise
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame,
      finalRelation, -, valueRelated, resultTyped⟩ :=
    (ready.callee body input.program runtime).returning_of_bodyRecursiveAt
      (final := fun finalAllocation finalMemory =>
        CountsReady 0 finalAllocation (Source.Model.leave state bodyState) finalMemory)
      (fun _ _ rootAllocation rootExtension =>
        CalleeBodyReadyWith.countedReturnRecursive (calls := true) rfl rfl
          (fun _ _ _ _ _ call => call)
          refined (fun _ _ => entries) (by decide) (Nat.le_refl 0) (fun _ => rfl) warmReady
          (fun _ =>
            ((Source.Model.prims_keepsCounted.withPartialApply _).withWarmCells _).closedCall
              fun _ _ _ _ _ call => call)
          guarded returns
          (statics := StaticValues.mk pointers value) (value := value) valueTyped
          (fun member => fun initSymbol =>
            RootFrame.OnceFilled.of_warm
              (warm.transport rootExtension (Memory.State.PreservesReservedBlocks.refl _ _))
              (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member)
              reservedValid initSymbol)
          (fun entry member => fun call => by
            obtain ⟨name, type, slot, cell⟩ := entry
            rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
            · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
                (StaticValues.storedWithCells_of_cell
                  (List.mem_map_of_mem (f := fun entry => (entry.1, entry.2.2)) member)) prim
            · rw [List.mem_singleton] at dMember
              subst dMember
              exact absurd named.symm (notOwn _ member))
          (placed.transport rootExtension (Memory.State.PreservesReservedBlocks.refl _ _))
          (fun entry member => fun call => by
            obtain ⟨name, identifier⟩ := entry
            rcases Source.closedCall_cases call with prim | ⟨d, dMember, named, -⟩
            · exact CertiLean.Runtime.Primitives.withWarmCells_call_eq
                (StaticValues.storedWithCells_of_static member) prim
            · rw [List.mem_singleton] at dMember
              subst dMember
              exact absurd named.symm (own _ member)))
      (fun _ _ target resultRelated => by
        cases target with
        | returning resultValue returnContinuation finalMemory =>
            obtain ⟨rfl, finalAllocation, extension, finalRelation, finalCounts, valueRelated⟩ :=
              resultRelated
            exact
              ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation,
                fun address object lookup => finalCounts address object lookup, valueRelated⟩
        | _ => cases resultRelated)
      bound
      (SourceStateTyped.of_bindParams
        (ready.callee body input.program runtime).parameterTypes typed
        (SourceStateTyped.enter _ state) bound)
      trivial execution relation (fun _ _ => counts.of_bindParams relation bound) reservedValid
      (related.nonvoid (bindParams_length_eq_of_some bound)
        (ready.callee body input.program (dispatcher input.program)).parameters_length casted)
      casted
  exact ⟨resultValue, finalMemory, finalAllocation, _,
    steps.callReturn (some temporary) caller callerLocals callerTemps continuation, extension,
    frame, finalRelation, valueRelated, resultTyped⟩

end Closing.Input

end CertiLean.EndToEnd

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Base.ListEntries
public import CertiLean.Contract.Closure.Compare
public import CertiLean.Contract.Rows.Nat.ArithCounted
public import CertiLean.Runtime.Literal
public import CertiLean.Simulation.Concrete.Closure.Counts
public import CertiLean.Simulation.Concrete.Closure.RefCountWith
public import CertiLean.Source.Model
public import CertiLean.Source.Program

import all CertiLean.Source.Extern
import all Init.Meta.Defs
import all Init.Prelude

/-!
# The calls of the Nat arithmetic beside the closure heap relation

The calls of the Nat arithmetic of `lean.h` other than `Nat.mod` (every kind of
`NatArithClight.Kind` but `.mod`) in a body that also applies closures refine under the counts of
the heap, the closure heap relation and every further tie of the closure route.

* `EmbeddedClosureHeapRelation.allocateMPZ`: the closure heap relation survives the allocation of
  a big number beside a memory that keeps every existing block.
* `NatArithRun.closureHeapAnd_grows`: so does `ClosureHeapAnd code extra` when every member of
  `extra` does.
* `NatArithRun.callsRefineAt_selected_closureHeapAnd`: the calls of every selection of kinds
  without `.mod` refine under `WithCounts 0` of the closure heap relation and
  `MpzTied ghost entry :: extra`; `callsRefineAt_sub_closureHeap` is its instance at `[.sub]` and
  no further premise.
* `Input.CalleeEntryReady.closureNatSubRefineAt`: the contract calls of the closure route and the
  calls of `Nat.sub` refine together, over the union of their function tables.
* `CertiLean.Runtime.Prim.natSub_object`: a source step of `Nat.sub` gives an object, keeping
  the state with a scalar result or allocating one big number (`LiteralEvaluation.natObject` for
  the literals); `Prim.natSub_generatedValueType`: so its result has every object-emitted type.
* `ClightCallRunAt.countedRunAbove`: a call run at `WithCounts headroom good` is a counted call
  run from every caller world (the converse of `CountedClightCallRunAbove.clightCallRunAt`).
* `CallLetTarget.countedRunAbove`: the closed calls of a call `let` of a primitive that a call map
  sends to the let's C function are such counted runs when the primitive calls refine at that
  map: the premise `runs` of `ClosureOwnedBodyReady.natArithApply`.

`Nat.mod` is left out: its result retains its first argument, and the closure heap relation does
not survive the count write of that retain at every memory (`Memory.State.AgreesAt` keeps no
frontier). Every statement holds for every program, every code map and every further tie with
the stated laws.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The closure heap relation survives the allocation of a big number (`HeapObject.initialMPZ`)
beside a memory that keeps every existing block, at a world that extends the world: the new object
is no closure, and every old closure keeps its block (`EmbeddedClosureHeapRelation.transport`). -/
theorem EmbeddedClosureHeapRelation.allocateMPZ (code : Name → Value) (n : Nat)
    {ids : ProjectionHeaderClight.Identifiers} {reserved : Block → Prop}
    {allocation laterAllocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory later : Memory.State}
    (closures : EmbeddedClosureHeapRelation allocation.embedding code state.heap memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preserved : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation) :
    EmbeddedClosureHeapRelation laterAllocation.embedding code
      (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1.heap later := by
  have moved := EmbeddedClosureHeapRelation.transport closures
    (fun _ _ found => relation.heapAddressBelow found) extension preserved
  intro candidate candidateObject function arity fixedArgs lookup payload
  by_cases same : candidate = state.next
  · subst same
    rw [CertiLean.Runtime.State.allocate_lookup] at lookup
    cases lookup
    cases payload
  · rw [state.allocate_preserves_lookup _ _ same] at lookup
    exact moved candidate candidateObject function arity fixedArgs lookup payload

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Tactic.Header.NatArithRun

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.Tactic.Header.NatArithBig

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The tie `ClosureHeapAnd code extra` survives the allocation of a big number when every member
of `extra` does. -/
theorem closureHeapAnd_grows (code : Lean.Name → Value)
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (grows : ∀ premise ∈ extra, ∀ (n : Nat) ⦃ids : ProjectionHeaderClight.Identifiers⦄
      ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory later : Memory.State⦄,
      premise allocation state memory →
        AllocationStateRelation ids reserved allocation state memory →
          memory.PreservesExistingBlocks later → allocation.Extends laterAllocation →
            premise laterAllocation
              (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 later)
    (n : Nat) ⦃ids : ProjectionHeaderClight.Identifiers⦄ ⦃reserved : Block → Prop⦄
    ⦃allocation laterAllocation : BlockAllocation⦄ ⦃state : CertiLean.Runtime.State⦄
    ⦃memory later : Memory.State⦄
    (held : ClosureHeapAnd code extra allocation state memory)
    (relation : AllocationStateRelation ids reserved allocation state memory)
    (preserved : memory.PreservesExistingBlocks later)
    (extension : allocation.Extends laterAllocation) :
    ClosureHeapAnd code extra laterAllocation
      (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 later :=
  ⟨EmbeddedClosureHeapRelation.allocateMPZ code n held.1 relation preserved extension,
    fun premise member => grows premise member n (held.2 premise member) relation preserved
      extension⟩

/-- The calls of a selection without `.mod` refine under the counts, the closure heap relation and
every premise of `MpzTied ghost entry :: extra`, the invariant of the contract calls of the closure
route, when every member of `extra` survives target activity and the allocation of a big
number. -/
theorem callsRefineAt_selected_closureHeapAnd (code : Lean.Name → Value)
    {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry] {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost)
    (contracts :
      ContractLayer.IncludesOf Contract.NatArith.family.entries runtime
        ghost)
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (grows : ∀ premise ∈ extra, ∀ (n : Nat) ⦃ids : ProjectionHeaderClight.Identifiers⦄
      ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory later : Memory.State⦄,
      premise allocation state memory →
        AllocationStateRelation ids reserved allocation state memory →
          memory.PreservesExistingBlocks later → allocation.Extends laterAllocation →
            premise laterAllocation
              (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 later) :
    ∀ {selected : List NatArithClight.Kind}, .mod ∉ selected →
      (∀ kind ∈ selected, Slice program kind) →
      (∀ d ∈ P, ∀ kind ∈ selected, Source.canonical d.name ≠ (kindOp kind).source) →
      CallsRefineAt
        (WithCounts 0 fun allocation state memory =>
          EmbeddedClosureHeapRelation allocation.embedding code state.heap memory ∧
            ∀ premise ∈ MpzTied ghost entry :: extra, premise allocation state memory)
        program runtime projectionIds P (selectedFunctions selected) Source.Model.prim := by
  intro selected noMod sliced undeclared
  have same : (fun allocation state memory =>
      MpzTied ghost entry allocation state memory ∧
        ClosureHeapAnd code extra allocation state memory) =
      fun allocation state memory =>
        EmbeddedClosureHeapRelation allocation.embedding code state.heap memory ∧
          ∀ premise ∈ MpzTied ghost entry :: extra, premise allocation state memory := by
    funext allocation state memory
    simp only [ClosureHeapAnd, List.forall_mem_cons]
    exact propext ⟨fun ⟨tied, closures, rest⟩ => ⟨closures, tied, rest⟩,
      fun ⟨closures, tied, rest⟩ => ⟨tied, closures, rest⟩⟩
  rw [← same]
  refine callsRefineAt_selectedMap fun kind selected => ?_
  have framed := route.framed
  cases kind
  case mod => exact absurd selected noMod
  all_goals
    exact callsRefineAt_prim_of (kindOp_stepped (by decide))
      (clightCallRunAt_withCountsAnd (kindOp_stepped (by decide))
        ((sliced _ selected).returnsApply isScalar layer contracts framed (by decide))
        (by decide) (ClosureHeapAnd.keepsPreserveTarget code preserves)
        (closureHeapAnd_grows code grows))
      fun d member => undeclared d member _ selected

/-- The non-vacuity instance: at no further premise the selection `[.sub]` refines under the
counts, the closure heap relation and `MpzTied`. -/
theorem callsRefineAt_sub_closureHeap (code : Lean.Name → Value)
    {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry] {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Lean.Compiler.LCNF.Decl .impure)}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    (layer : ContractLayer.Includes runtime ghost)
    (contracts :
      ContractLayer.IncludesOf Contract.NatArith.family.entries runtime
        ghost)
    (sliced : Slice program .sub)
    (undeclared : ∀ d ∈ P, Source.canonical d.name ≠ (kindOp .sub).source) :
    CallsRefineAt
      (WithCounts 0 fun allocation state memory =>
        EmbeddedClosureHeapRelation allocation.embedding code state.heap memory ∧
          ∀ premise ∈ [MpzTied ghost entry], premise allocation state memory)
      program runtime projectionIds P (selectedFunctions [.sub]) Source.Model.prim :=
  callsRefineAt_selected_closureHeapAnd code isScalar layer contracts (extra := [])
    (fun _ member => nomatch member) (fun _ member => nomatch member) (by decide)
    (fun kind member => by rw [List.mem_singleton.mp member]; exact sliced)
    (fun d member kind kindMember => by
      rw [List.mem_singleton.mp kindMember]; exact undeclared d member)

end CertiLean.Tactic.Header.NatArithRun

namespace CertiLean.EndToEnd.Closing.Input

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.GeneratedMain
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Header.NatArithBig
open CertiLean.Tactic.Header.NatArithRun

variable {input : Input}

/-- The contract calls of the closure route and the calls of `Nat.sub` refine together, over the
union of their function tables, under the invariant of the counted closure runs. -/
theorem CalleeEntryReady.closureNatSubRefineAt (ready : input.CalleeEntryReady)
    (links : List (Lean.Name × Clight.Function))
    (linked : ∀ link ∈ links, Header.ExternLink link.1 link.2) {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (isScalar : IsScalarRuntimeLayer.Includes runtime)
    {selection : ContractSelection} (sliced : selection.Slices input.program)
    {intIds : NatToIntClight.Identifiers} {ghost : MpzGhost} {entry : BlockAllocation}
    [route : ghost.Route entry] {code : Lean.Name → Value}
    {extra : List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)}
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (grows : ∀ premise ∈ extra, ∀ (n : Nat) ⦃ids : ProjectionHeaderClight.Identifiers⦄
      ⦃reserved : Block → Prop⦄ ⦃allocation laterAllocation : BlockAllocation⦄
      ⦃state : CertiLean.Runtime.State⦄ ⦃memory later : Memory.State⦄,
      premise allocation state memory →
        AllocationStateRelation ids reserved allocation state memory →
          memory.PreservesExistingBlocks later → allocation.Extends laterAllocation →
            premise laterAllocation
              (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 later)
    (contracts : ContractLayer.IncludesOf Contract.NatArith.family.entries
      (ContractLayer.extend runtime ghost) ghost)
    (natSliced : Slice input.program .sub) :
    CallsRefineAt (WithCounts 0 fun allocation state memory =>
        EmbeddedClosureHeapRelation allocation.embedding code state.heap memory ∧
          ∀ premise ∈ MpzTied ghost entry :: extra, premise allocation state memory)
      input.program (ContractLayer.extend runtime ghost) projectionIds [input.declaration]
      (fun name => (input.contractFunctionsTied links selection false intIds name).or
        (selectedFunctions [.sub] name)) Source.Model.prims.call :=
  (ready.closurePrimitivesRefineAt links linked isScalar sliced route.framed preserves).or
    (callsRefineAt_selected_closureHeapAnd code (isScalar.lift _)
      (ContractLayer.includes_extend _ _) contracts preserves grows (by decide)
      (fun kind member => by rw [List.mem_singleton.mp member]; exact natSliced)
      fun d member kind kindMember => by
        rw [List.mem_singleton.mp kindMember]
        exact ready.canonical_ne (f := (kindOp .sub).source) (by decide +kernel) d member)

end CertiLean.EndToEnd.Closing.Input

namespace CertiLean.Runtime

/-- A natural literal evaluates to an object, a scalar in the same state or one fresh big
number. -/
theorem LiteralEvaluation.natObject {limits : RuntimeLimits} {k : Nat} {state later : State}
    {value : Value} (evaluation : LiteralEvaluation limits (.nat k) state later value) :
    value.IsObject ∧ ((later = state ∧ ∀ address, value ≠ .heap address) ∨
      ∃ n, (later, value) = state.allocate (HeapObject.initialMPZ n)) := by
  cases evaluation with
  | natImmediate => exact ⟨trivial, .inl ⟨rfl, fun _ equation => nomatch equation⟩⟩
  | natMPZ => exact ⟨trivial, .inr ⟨k, rfl⟩⟩

attribute [local instance high] CertiLean.EmitC.Utf8.Name.bytesDecEq
  CertiLean.EmitC.Utf8.Name.bytesBEq in
/-- Every source step of `Nat.sub` gives an object, keeping the state with a scalar result or
allocating one big number: every other constructor of the primitive steps names another
function. -/
theorem Prim.natSub_object {arguments : List Value} {state later : State} {value : Value}
    (step : Source.Model.Prim ``Nat.sub arguments state later value) :
    value.IsObject ∧ ((later = state ∧ ∀ address, value ≠ .heap address) ∨
      ∃ n, (later, value) = state.allocate (HeapObject.initialMPZ n)) := by
  generalize named : ``Nat.sub = name at step
  cases step
  all_goals first
    | exact absurd named (by decide)
    | exact LiteralEvaluation.natObject (by assumption)
    | skip
  case intArith op _ _ _ _ _ => cases op <;> exact absurd named (by decide)
  case row call =>
    subst named
    exact absurd (Source.Model.rowCall?_mem call)
      (Source.not_mem_rowNames_of_mem_externNames _ (by mem_by_index))
  case cAlias canonicalNamed ne _ =>
    subst named canonicalNamed
    exact absurd (by decide +kernel) ne
  case uintToNat kind _ _ _ named' =>
    subst named; cases kind <;> exact absurd named' (by first | decide | decide +kernel)
  case uintOfNat kind _ signed _ named' =>
    subst named
    cases kind <;> cases signed <;> exact absurd named' (by first | decide | decide +kernel)
  case intOfInt kind _ _ named' =>
    subst named; cases kind <;> exact absurd named' (by first | decide | decide +kernel)
  case uintOfBitVec kind _ _ named' =>
    subst named; cases kind <;> exact absurd named' (by first | decide | decide +kernel)

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A `ClightCallRunAt` at the counts at `headroom` and `good` (`WithCounts headroom good`) is a
`CountedClightCallRunAbove` from every caller world from `headroom` to `headroom` at `good`, at
every result predicate that the result's one gives: the converse of
`CountedClightCallRunAbove.clightCallRunAt`. -/
theorem ClightCallRunAt.countedRunAbove
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped weaker : CertiLean.Runtime.Value → Prop} {headroom : Nat}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run :
      ClightCallRunAt (WithCounts headroom good) program runtime projectionIds function
        resultTyped arguments state finalState result)
    (weaken : resultTyped result → weaker result) :
    CountedClightCallRunAbove (fun _ _ _ => True) good program runtime projectionIds function
      weaker headroom headroom arguments state finalState result := by
  intro reserved allocation memory argumentValues caller callerLocals callerTemps continuation
    temporary _ relation counts held valid related casted
  obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
      ⟨finalCounts, finalGood⟩, valueRelated, typed⟩ :=
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation ⟨counts, held⟩ valid related casted
  exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, frame, final,
    finalCounts, finalGood, valueRelated, weaken typed⟩

/-- **The runs of a call `let` of a primitive (compiler IR → C refinement).** For a call `let` `call` (its
`CallLetTarget`) of a name that no declaration of the module `P` has (`undeclared`) and that the
call map `nats` maps to the let's C function (`mapped`), whose primitive calls have the generated
type of the let's type (`resultTyped`): when the typed calls of the primitives refine at `nats` from
the worlds of `WithCounts 0 good` (`refines`), every closed call of the let keeps the caller's reads
and is a `CountedClightCallRunAbove` of its C function from every caller world from headroom 0 to
headroom 0 at `good`. At `good := ClosureHeapAnd code extra` this is the premise `runs` of
`ClosureOwnedBodyReady.natArithApply`. -/
theorem CallLetTarget.countedRunAbove {program : CheckedProgram}
    {directContext : Direct.Context} {caller : Clight.Function}
    {targets : Name → Option Clight.Function} {declaration : LetDecl .impure}
    (call : CallLetTarget program directContext caller targets declaration)
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)} {primitives : CertiLean.Runtime.Primitives}
    {nats : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (undeclared : ∀ d ∈ P, d.name ≠ call.name)
    (mapped : nats call.name = some call.function)
    (resultTyped :
      ∀ {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
        {result : CertiLean.Runtime.Value},
        primitives.call call.name values state finalState result →
          GeneratedValueType result declaration.type)
    (refines :
      CallsRefineAt (WithCounts 0 good) program runtime projectionIds P nats primitives.call)
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (called :
      Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave call.name values state finalState result) :
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      CountedClightCallRunAbove (fun _ _ _ => True) good program runtime projectionIds
        call.function (fun value => GeneratedValueType value declaration.type) 0 0 values state
        finalState result := by
  have primitive : primitives.call call.name values state finalState result := by
    rcases Source.closedCall_cases called with primitive | ⟨d, member, named, -⟩
    · exact primitive
    · exact absurd named (undeclared d member)
  obtain ⟨reads, run⟩ :=
    refines call.name values state finalState result
      ⟨fun d member named => absurd named (undeclared d member), primitive⟩ call.function mapped
  exact ⟨reads, run.countedRunAbove fun _ => resultTyped primitive⟩

/-- The premise `resultTyped` of `CallLetTarget.countedRunAbove` at `Nat.sub` of the source
model: the result of every step has the generated type of every object-emitted type. -/
theorem Prim.natSub_generatedValueType {type : Lean.Expr}
    (emission : Direct.ofImpureType type = .ok Surface.CType.leanObjectPointer)
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (step : Source.Model.prims.call ``Nat.sub values state finalState result) :
    GeneratedValueType result type :=
  GeneratedValueType.of_isObject (CertiLean.Runtime.Prim.natSub_object step).1 emission

end CertiLean.CompCert.V318.Concrete.Runtime

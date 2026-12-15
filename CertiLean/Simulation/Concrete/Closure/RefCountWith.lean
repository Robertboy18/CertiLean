/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.ApplicationLet
import CertiLean.Simulation.Concrete.Heap.DecrementCall
import CertiLean.Simulation.Concrete.Heap.DecrementKnown

/-!
# Reference-count steps in the closure simulations at further entry premises

The closure simulations at further entry premises `extra` (`ClosureCountedRecursiveWith`) take,
at every entry, the counts, the fact, the closure blocks and every member of `extra`. The counted
steps of `Heap/` take one further premise; this module bundles the closure blocks with every
member of `extra` into that one premise and gives the reference-count steps at `extra`:

* `LocatedRecursiveWith.of_entryPremises_imp`: a located simulation under the entry premises
  `entryPremises` is one under every list `stronger` of entry premises whose members together
  give every member of `entryPremises` on each world, source state and target memory, at every
  frame, invariant, code and result relation; appending, reordering and bundling entry premises
  into one conjunction are its instances.
* `ClosureHeapAnd code extra`: the closure blocks related by `code` and every member of `extra`.
  It survives each step class of the heap (`KeepsIncrementZero`, `KeepsDecrement`,
  `KeepsRelease`, `KeepsErase`, `KeepsFree`, `KeepsPreserveTarget`) whose law every member of
  `extra` has (`ClosureHeapAnd.keepsIncrementZero` and the others), since the closure blocks have
  all six (`EmbeddedClosureHeapRelation.keepsIncrementZero` and the others).
* `ClosureCountedRecursiveWith.iff_bundled`: a closure simulation at `extra` is a located
  simulation under `CountsReady headroom`, the fact and `ClosureHeapAnd code extra`, and
  conversely.
* `ClosureCountedRecursiveWith.decCall`: the nonpersistent single decrement
  `dec x 1 check false none` (`lean_dec(x)` or `lean_dec_ref(x)`), at every `closures` and held-out
  cells, from `LocatedEntryRelation.countedDecCallRecursiveWith`.
* `ClosureCountedRecursiveWith.decKnownCall`: the decrement `dec x 1 check false (some objects)` of
  an object with `objects` object fields (`lean_dec_ref_known`), from
  `LocatedEntryRelation.countedDecKnownCallRecursiveWith`.
* `ClosureCountedRecursiveWith.incZero`: the nonpersistent increment `inc x n check false` by any
  `n ≤ LEAN_RC_INC_MAX` at headroom 0, from `LocatedEntryRelation.countedIncRecursiveWith_zero`.

Each step extends a closure simulation of the continuation at `extra` to one of the step at the
same `extra`, when every member of `extra` has the laws of the step's classes. All hold for every
program, runtime with the reference-count layer, primitives, continuation, closure code, fact
and list `extra` with those laws; they are operational refinement statements (claim level (1)).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- **Stronger entry premises.** A located simulation under the entry premises `entryPremises`
is one under the entry premises `stronger` when, on every world, source state and target memory,
the members of `stronger` together give every member of `entryPremises` (`implies`). -/
theorem LocatedRecursiveWith.of_entryPremises_imp
    {frame : Option RootFrame} {invariant : Option (Runtime.State → Prop)}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {entryPremises stronger : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (implies :
      ∀ allocation sourceState targetMemory,
        (∀ premise ∈ stronger, premise allocation sourceState targetMemory) →
          ∀ premise ∈ entryPremises, premise allocation sourceState targetMemory)
    (recursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation code clightTail root entryPremises) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation code clightTail root stronger := by
  rcases frame with _ | ⟨reserved, rootMemory, returnType⟩
  · exact fun located =>
      withEntryPremises_iff.mpr fun held =>
        withEntryPremises_iff.mp (recursive located) (implies _ _ _ held)
  · intro valid avoids below unreserved _ _ _ _ _ located
    exact withEntryPremises_iff.mpr fun held =>
      withEntryPremises_iff.mp (recursive valid avoids below unreserved located)
        (implies _ _ _ held)

/-- `ClosureHeapAnd code extra`, the single further entry premise that bundles the closure blocks
with further premises: the closure objects of the source heap are related to their blocks by `code`
(`EmbeddedClosureHeapRelation`), and every member of `extra` holds, on the world, the source state
and the target memory. -/
abbrev ClosureHeapAnd (code : Name → Value)
    (extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)) :
    BlockAllocation → Runtime.State → Memory.State → Prop :=
  fun allocation sourceState targetMemory =>
    EmbeddedClosureHeapRelation allocation.embedding code sourceState.heap targetMemory ∧
      ∀ premise ∈ extra, premise allocation sourceState targetMemory

/-- `ClosureHeapAnd code extra` survives a source increment by `n ≤ LEAN_RC_INC_MAX` and its
target effect when every member of `extra` does. -/
theorem ClosureHeapAnd.keepsIncrementZero (code : Name → Value)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (keeps : ∀ premise ∈ extra, KeepsIncrementZero premise) :
    KeepsIncrementZero (ClosureHeapAnd code extra) :=
  fun relation small step effect held =>
    ⟨EmbeddedClosureHeapRelation.keepsIncrementZero code relation small step effect held.1,
      fun premise member => keeps premise member relation small step effect (held.2 _ member)⟩

/-- `ClosureHeapAnd code extra` survives a non-final source decrement and its count write when
every member of `extra` does. -/
theorem ClosureHeapAnd.keepsDecrement (code : Name → Value)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (keeps : ∀ premise ∈ extra, KeepsDecrement premise) :
    KeepsDecrement (ClosureHeapAnd code extra) :=
  fun relation step written held =>
    ⟨EmbeddedClosureHeapRelation.keepsDecrement code relation step written held.1,
      fun premise member => keeps premise member relation step written (held.2 _ member)⟩

/-- `ClosureHeapAnd code extra` survives the source erasure of a heap object and the free of a
range of its block when every member of `extra` does. -/
theorem ClosureHeapAnd.keepsRelease (code : Name → Value)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (keeps : ∀ premise ∈ extra, KeepsRelease premise) :
    KeepsRelease (ClosureHeapAnd code extra) :=
  fun relation found freed held =>
    ⟨EmbeddedClosureHeapRelation.keepsRelease code relation found freed held.1,
      fun premise member => keeps premise member relation found freed (held.2 _ member)⟩

/-- `ClosureHeapAnd code extra` survives the source erasure of a heap object with no target write
when every member of `extra` does. -/
theorem ClosureHeapAnd.keepsErase (code : Name → Value)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (keeps : ∀ premise ∈ extra, KeepsErase premise) :
    KeepsErase (ClosureHeapAnd code extra) :=
  fun relation found held =>
    ⟨EmbeddedClosureHeapRelation.keepsErase code relation found held.1,
      fun premise member => keeps premise member relation found (held.2 _ member)⟩

/-- `ClosureHeapAnd code extra` survives the free of a range of a block that holds no live source
object when every member of `extra` does. -/
theorem ClosureHeapAnd.keepsFree (code : Name → Value)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (keeps : ∀ premise ∈ extra, KeepsFree premise) :
    KeepsFree (ClosureHeapAnd code extra) :=
  fun relation avoids freed held =>
    ⟨EmbeddedClosureHeapRelation.keepsFree code relation avoids freed held.1,
      fun premise member => keeps premise member relation avoids freed (held.2 _ member)⟩

/-- `ClosureHeapAnd code extra` survives target-only activity that preserves every existing
block when every member of `extra` does. -/
theorem ClosureHeapAnd.keepsPreserveTarget (code : Name → Value)
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (keeps : ∀ premise ∈ extra, KeepsPreserveTarget premise) :
    KeepsPreserveTarget (ClosureHeapAnd code extra) :=
  fun relation extension preservation held =>
    ⟨EmbeddedClosureHeapRelation.keepsPreserveTarget code relation extension preservation held.1,
      fun premise member => keeps premise member relation extension preservation (held.2 _ member)⟩

/-- **Bundled closure premises.** A closure simulation at the further entry premises `extra`
(`ClosureCountedRecursiveWith`) is a located simulation under the entry premises
`CountsReady headroom`, `fact` and the single bundle `ClosureHeapAnd code extra`, and conversely:
both lists hold together at the same worlds, source states and target memories
(`LocatedRecursiveWith.of_entryPremises_imp`, both ways). -/
theorem ClosureCountedRecursiveWith.iff_bundled
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Name → Value}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {body : Code .impure} :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact extra
      body ↔
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        body
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => fact sourceState,
            ClosureHeapAnd code extra]) := by
  constructor
  · refine LocatedRecursiveWith.of_entryPremises_imp ?_
    intro _ _ _ held premise member
    have bundled := held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
      (List.mem_singleton.mpr rfl)))))
    rcases List.mem_cons.mp member with rfl | member
    · exact held _ (List.mem_cons.mpr (.inl rfl))
    rcases List.mem_cons.mp member with rfl | member
    · exact held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
    rcases List.mem_cons.mp member with rfl | member
    · exact bundled.1
    · exact bundled.2 premise member
  · refine LocatedRecursiveWith.of_entryPremises_imp ?_
    intro _ _ _ held premise member
    rcases List.mem_cons.mp member with rfl | member
    · exact held _ (List.mem_cons.mpr (.inl rfl))
    rcases List.mem_cons.mp member with rfl | member
    · exact held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
    rcases List.mem_singleton.mp member with rfl
    exact ⟨held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr
        (.inl rfl)))))),
      fun premise member => held premise (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr
        (List.mem_cons.mpr (.inr member))))))⟩

/--
**A decrement in the closure simulations at further entry premises.** The nonpersistent single
decrement `dec x 1 check false none`, emitted as `lean_dec(x)` (`check = true`) or
`lean_dec_ref(x)` (`check = false`) and lowered to the external declarations `header` of the
runtime header, extends a closure simulation of its continuation `next` at `code`, `headroom`,
`nextFact` and the further entry premises `extra` to one of `dec x 1 check false none; next` at
`fact` and the same premises, under any runtime that includes the reference-count layer
(`includes`), and at every list `cells` of held-out reuse cells and every `closures`, when every
state with `fact` is `DecrementReady x closures cells` (`live`), every source decrement of the value
of `x` from a state with `fact` reaches a state with `nextFact` (`transport`), and every member of
`extra` survives the count write (`decrements`), the release cascade (`releases`) and target-only
activity that preserves every existing block (`preserves`). The other premises are those of
`LocatedEntryRelation.countedDecCallRecursiveWith`.
-/
theorem ClosureCountedRecursiveWith.decCall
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Name → Value}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {check : Bool}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {closures : Bool}
    {cells : List CertiLean.Runtime.Address}
    (live : ∀ {source : Runtime.State}, fact source → DecrementReady objectId source closures cells)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false none source later →
            nextFact later)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom nextFact extra
        next) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact extra
      (.dec objectId 1 check false none next) :=
  ClosureCountedRecursiveWith.iff_bundled.mpr
    (LocatedEntryRelation.countedDecCallRecursiveWith (certified := certified) includes
      decrementRefinement checkedProgramInput header functionNames live transport
      (ClosureHeapAnd.keepsDecrement code decrements) (ClosureHeapAnd.keepsRelease code releases)
      (ClosureHeapAnd.keepsPreserveTarget code preserves) (fun _ => fun held => ⟨code, held.1⟩)
      (ClosureCountedRecursiveWith.iff_bundled.mp nextRecursive))

/--
**A known decrement in the closure simulations at further entry premises.** The decrement
`dec x 1 check false (some objects)` of an object with `objects < 2^32` object fields, emitted as
`lean_dec_ref_known` with the field count and lowered to the external declarations `header` of the
runtime header, extends a closure simulation of its continuation `next` at `code`, `headroom`,
`nextFact` and the further entry premises `extra` to one of the decrement at `fact` and the same
premises, under any runtime that includes the reference-count layer (`includes`) and at every
`closures`, when at every state with `fact` where `x` names a heap object its worklist is
`ReleaseReady` (`live`), every source decrement of the value of `x` from a state with `fact`
reaches a state with `nextFact` (`transport`), and every member of `extra` survives count writes
(`decrements`), releases (`releases`), the erasure of a live source object (`erases`), the free of
a block that no live source object embeds into (`frees`) and target-only activity that preserves
every existing block (`preserves`). The other premises are those of
`LocatedEntryRelation.countedDecKnownCallRecursiveWith`.
-/
theorem ClosureCountedRecursiveWith.decKnownCall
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Name → Value}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {check : Bool}
    {objects : Nat}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {closures : Bool}
    (fit : objects < 2 ^ 32)
    (live :
      ∀ {source : Runtime.State} {address : SourceAddress}, fact source →
        source.read objectId = some (.heap address) →
          CertiLean.Runtime.ReleaseReady source [.heap address] closures)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.ReferenceDecrement value 1 check false (some objects) source
            later →
            nextFact later)
    (decrements : ∀ premise ∈ extra, KeepsDecrement premise)
    (releases : ∀ premise ∈ extra, KeepsRelease premise)
    (erases : ∀ premise ∈ extra, KeepsErase premise)
    (frees : ∀ premise ∈ extra, KeepsFree premise)
    (preserves : ∀ premise ∈ extra, KeepsPreserveTarget premise)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code headroom nextFact extra
        next) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code headroom fact extra
      (.dec objectId 1 check false (some objects) next) :=
  ClosureCountedRecursiveWith.iff_bundled.mpr
    (LocatedEntryRelation.countedDecKnownCallRecursiveWith (certified := certified) includes
      decrementRefinement checkedProgramInput header directTarget functionNames fit live transport
      (ClosureHeapAnd.keepsDecrement code decrements) (ClosureHeapAnd.keepsRelease code releases)
      (ClosureHeapAnd.keepsErase code erases) (ClosureHeapAnd.keepsFree code frees)
      (ClosureHeapAnd.keepsPreserveTarget code preserves) (fun _ => fun held => ⟨code, held.1⟩)
      (ClosureCountedRecursiveWith.iff_bundled.mp nextRecursive))

/--
**An increment in the closure simulations at further entry premises.** The nonpersistent
increment `inc x n check false` by any `n ≤ LEAN_RC_INC_MAX` (`small`), emitted as `lean_inc_n` or
`lean_inc_ref_n` and lowered to the external declarations `header` of the runtime header, extends
a closure simulation of its continuation `next` at `code`, headroom 0, `nextFact` and the further
entry premises `extra` to one of the increment at `fact` and the same premises, for every count of
the object, under any runtime that includes the reference-count layer (`includes`), when every
source increment of the value of `x` from a state with `fact` reaches a state with `nextFact`
(`transport`) and every member of `extra` survives a source increment and its target effect
(`increments`). The other premises are those of
`LocatedEntryRelation.countedIncRecursiveWith_zero`.
-/
theorem ClosureCountedRecursiveWith.incZero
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {code : Name → Value}
    {extra : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {fact nextFact : Runtime.State → Prop}
    (small : count ≤ 0x10000)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.Increment value count check false source later → nextFact later)
    (increments : ∀ premise ∈ extra, KeepsIncrementZero premise)
    (nextRecursive :
      ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation code 0 nextFact extra
        next) :
    ClosureCountedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation code 0 fact extra
      (.inc objectId count check false next) :=
  ClosureCountedRecursiveWith.iff_bundled.mpr
    (LocatedEntryRelation.countedIncRecursiveWith_zero (certified := certified) includes
      checkedProgramInput header directTarget functionNames small transport
      (ClosureHeapAnd.keepsIncrementZero code increments)
      (ClosureCountedRecursiveWith.iff_bundled.mp nextRecursive))

end CertiLean.CompCert.V318.Concrete.Runtime

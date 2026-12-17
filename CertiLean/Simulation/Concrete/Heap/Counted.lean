/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Call.Framed
import CertiLean.Simulation.Concrete.Data.Decrement

/-!
# Framed counted steps: increments by any count, non-final and persistent decrements

The counted simulations of `Data/RefCount.lean` (`FactLocatedRecursive`) carry the count group of
the shared heap invariant: the entry premise `CountsReady headroom world sourceState memory` (the
`m_rc` field of every heap object, of any kind, encodes its count, which has room for increments by
`headroom` in total, and is writable) and a source fact such as `CountsAbove floor`. The framed
simulations of `Call/Framed.lean` (`FramedLocatedRecursive`) carry the memory frame of a callee:
the blocks the caller reserves keep their contents. This module puts the two together and proves
the increment and decrement steps in that form.

* `CountedLocatedRecursiveWith … reserved rootMemory … resultRelation headroom fact code`: a
  counted simulation at the root frame `reserved`, `rootMemory` and the result relation
  `resultRelation`, with the entry premises `CountsReady headroom` and `fact`;
  `CountedFramedLocatedRecursive … headroom fact code` is its case at the framed result relation
  of `FramedLocatedRecursive … code`. `CountedFramedLocatedRecursive.of_framed` starts a chain
  from a framed simulation, and `CountedFramedLocatedRecursive.mono` raises the headroom and
  strengthens the fact. The unframed `FactLocatedRecursive` of `Data/RefCount.lean` is the case of
  no reserved block at `ResultRelation` (`FactLocatedRecursive.countedLocatedRecursiveWith`,
  `FactLocatedRecursive.of_countedLocatedRecursiveWith`).
* `LocatedEntryRelation.countedIncRecursive`: `inc x n c false; next` for every
  `n ≤ LEAN_RC_INC_MAX` extends a counted simulation of `next` at `headroom` to one of the `inc`
  at `headroom + n`, at every root frame and result relation. The step is `exists_incrementStep` of
  `Data/RefCount.lean`, whose call writes only the count of a heap object and so keeps the
  reserved blocks of the frame.
* The same step at headroom 0, whose count premise is `CountsReady 0`, for every count, is
  `LocatedEntryRelation.countedIncRecursive_zero` of `Heap/Run.lean`: a count without room becomes
  `RefCount.stuck` (`CountsReady.increment_zero`), so its transport asks no `CountsFit`.
* `LocatedEntryRelation.countedDecRecursive` and `countedCheckedDecRecursive`:
  `dec x 1 false false none` (`lean_dec_ref`) and `dec x 1 true false none` (`lean_dec`, on the
  runtime `IsScalarRuntimeLayer.extend base`) extend a counted simulation of `next` at the fact
  `nextFact` to one of the `dec` at the fact `fact`, at every root frame and result relation, when
  `0 < floor x`, every state with `fact` has `CountsAbove floor`, and every non-final source
  decrement of `x` takes `fact` to `nextFact`; the steps are `exists_nonfinalDecRefStep` and
  `exists_nonfinalDecStep` of `Data/Decrement.lean`, and the source step is non-final by
  `CountsAbove.decrementNonfinal_of_referenceDecrement` (through
  `SynchronousRelease.decrementNonfinal_of_not_final`).
* `LocatedEntryRelation.persistentIncRecursiveWith` and `persistentDecRecursiveWith`: a
  persistent `inc x n c true` and, when the source decrement is the concrete reference decrement,
  a persistent `dec x n c true k`, for every count, extend a simulation of `next`
  (`LocatedRecursiveWith`, at every root frame, invariant, result relation, Clight tail, lexical
  root and list of entry premises) to one of the instruction, since the emitter prints nothing for
  them and their source step keeps the state; `persistentIncRecursive` and
  `persistentDecRecursive` are their cases at no root and no entry premise, and
  `countedPersistentIncRecursive` and `countedPersistentDecRecursive` (`Heap/Run.lean`) their
  cases at the counted entry premises.

Amounts above `LEAN_RC_INC_MAX` take the saturating path of `lean_inc_ref_n`, which the
reference-count layer does not model.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.OwnershipIncrement
open CertiLean.EmitC.OwnershipIncrementExecution
open CertiLean.EmitC.OwnershipIncrementFunctionNames
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
A single reference decrement `dec x 1 c false none` of the value of a local `x` with
`0 < floor x`, from a state with `CountsAbove floor`, is non-final: a tagged value is kept, and a
heap object has a single-threaded count above `floor x ≥ 1`
(`SynchronousRelease.decrementNonfinal_of_not_final`).
-/
theorem CountsAbove.decrementNonfinal_of_referenceDecrement
    {floor : FVarId → Nat} {objectId : FVarId} {value : Runtime.Value} {check : Bool}
    {source later : Runtime.State}
    (above : CountsAbove floor source) (positive : 0 < floor objectId)
    (read : source.read objectId = some value)
    (decrement :
      CertiLean.Runtime.ReferenceDecrement value 1 check false none source later) :
    CertiLean.Runtime.DecrementNonfinal value check false none source later := by
  cases decrement with
  | taggedChecked payload => exact .taggedChecked payload none source
  | genericHeap _ release =>
      obtain ⟨object, references, lookup, single, gt⟩ := above objectId _ positive read
      exact release.decrementNonfinal_of_not_final lookup
        (by rw [single]; intro final; cases final; omega) check none

/--
`CountedLocatedRecursiveWith … reserved rootMemory sourceJoins sourceResult resultRelation headroom
fact code` holds when, under the root premises on `reserved`, `rootMemory` and `rootAllocation`
(the `reserved` blocks are valid in `rootMemory`, `rootAllocation` avoids them, the frontier of
`rootMemory` is at most the target frontier of `rootAllocation`, and no local of `targetLocals` has a
`reserved` block), from every located entry of `code` with `CountsReady headroom` on the entry
allocation, source state and target memory, `fact` on the source state, a source state typed by
`directContext`, a world that `rootAllocation` extends and a memory that preserves the `reserved`
blocks of `rootMemory`, every source run of `code` to `sourceResult` has a recursive simulation
whose result relation is `resultRelation` pinned to `sourceResult`. It is `LocatedRecursiveWith`
at the root frame `⟨reserved, rootMemory, default⟩` (whose root premises and preservation premise
do not read the return type), no invariant, the Clight tail `clightTail` (`[]` unless given: the
statements after the lowered block, such as the lowered join points of a function body), the
lexical root `root` (`none` unless given: located entries anchored at no root), and the entry
premises of
`FactLocatedRecursive`. The unframed `FactLocatedRecursive` is the case of no reserved block at
`ResultRelation` at the root `none`
(`FactLocatedRecursive.countedLocatedRecursiveWith`,
`FactLocatedRecursive.of_countedLocatedRecursiveWith`).
-/
def CountedLocatedRecursiveWith
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop)
    (headroom : Nat)
    (fact : Runtime.State → Prop)
    (code : Code .impure)
    (root : Option LexicalRoot := none)
    (clightTail : List Clight.Statement := []) : Prop :=
  LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
    projectionIds directContext lowered functionContinuation executionContinuation targetLocals
    rootAllocation sourceJoins sourceResult resultRelation code clightTail root
    (entryPremises := [CountsReady headroom, fun _ sourceState _ => fact sourceState])

/--
`CountedFramedLocatedRecursive … reserved rootMemory returnType … headroom fact code` is
`CountedLocatedRecursiveWith … reserved rootMemory … headroom fact code` at the result relation
`FramedResultRelation reserved rootMemory returnType (ResultRelation …)`: the simulation of
`FramedLocatedRecursive … reserved rootMemory returnType … code` with the further entry premises
`CountsReady headroom world sourceState targetMemory` on the entry world, source state and target
memory, and `fact sourceState` on the source state (those of `FactLocatedRecursive`).
-/
def CountedFramedLocatedRecursive
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation)
    (reserved : Block → Prop)
    (rootMemory : Memory.State)
    (returnType : Expr)
    (sourceJoins : JoinEnv)
    (sourceResult : ExecResult (Runtime.model primitives))
    (headroom : Nat)
    (fact : Runtime.State → Prop)
    (code : Code .impure) : Prop :=
  CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
    functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
    sourceJoins sourceResult
    (FramedResultRelation reserved rootMemory returnType
      (ResultRelation program runtime primitives
        projectionIds executionContinuation.callContinuation targetLocals rootAllocation))
    headroom fact code

/--
An unframed counted simulation is one at every root frame `reserved`, `rootMemory`, at the result
relation `ResultRelation`: it ignores the root premises and the premise on the reserved blocks.
-/
theorem FactLocatedRecursive.countedLocatedRecursiveWith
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {code : Code .impure}
    (recursive :
      FactLocatedRecursive program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult headroom fact code)
    (reserved : Block → Prop)
    (rootMemory : Memory.State) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult
      (ResultRelation program runtime primitives
        projectionIds executionContinuation.callContinuation targetLocals rootAllocation)
      headroom fact code :=
  fun _ _ _ _ _ _ _ _ _ located counts holds typed extension _ execution =>
    recursive located counts holds typed extension execution

/--
A counted simulation at no reserved block, the root memory `Memory.empty` and the result relation
`ResultRelation` is an unframed one: its root premises hold, since no block is reserved and every
frontier is at least the first block, `Memory.empty.nextBlock`, and so does its premise on the
reserved blocks.
-/
theorem FactLocatedRecursive.of_countedLocatedRecursiveWith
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {headroom : Nat}
    {fact : Runtime.State → Prop}
    {code : Code .impure}
    (recursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation (fun _ => False)
        Memory.empty sourceJoins sourceResult
        (ResultRelation program runtime primitives
          projectionIds executionContinuation.callContinuation targetLocals rootAllocation)
        headroom fact code) :
    FactLocatedRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult headroom fact code :=
  fun located counts holds typed extension execution =>
    recursive (fun _ absurd => absurd.elim) (fun _ _ absurd => absurd)
      (Clight.Positive.toNat_pos _) (fun _ absurd => absurd) located counts holds typed extension
      ⟨Clight.Positive.toNat_pos _, fun _ absurd => absurd.elim⟩ execution

/--
A framed recursive simulation of `code` is a counted one at every headroom and fact: it ignores
the `CountsReady` and fact premises.
-/
theorem CountedFramedLocatedRecursive.of_framed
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
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {code : Code .impure}
    (headroom : Nat)
    (fact : Runtime.State → Prop)
    (recursive :
      FramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult code) :
    CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult headroom fact code :=
  LocatedRecursiveWith.append_entryPremises
    [CountsReady headroom, fun _ sourceState _ => fact sourceState] @recursive

/--
A counted framed simulation of `code` at `headroom` and `fact` is one at every larger headroom
`larger` and every stronger fact `stronger` (`CountsReady.mono`).
-/
theorem CountedFramedLocatedRecursive.mono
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
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {code : Code .impure}
    {headroom larger : Nat}
    {fact stronger : Runtime.State → Prop}
    (le : headroom ≤ larger)
    (imp : ∀ source, stronger source → fact source)
    (recursive :
      CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
        rootMemory returnType sourceJoins sourceResult headroom fact code) :
    CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory returnType sourceJoins sourceResult larger stronger code := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts holds
    sourceTyped rootExtension rootFrame sourceExecution
  exact recursive reservedValid rootAvoids rootBelow localsUnreserved located (counts.mono le)
    (imp _ holds) sourceTyped rootExtension rootFrame sourceExecution

/--
A framed simulation of `code` on the source states of `invariant` (`FramedLocatedRecursiveOn`) is
a counted one at every headroom and every fact that implies `invariant`: it ignores the
`CountsReady` premise. A counted body can therefore end in a step that is framed on an invariant.
-/
theorem CountedFramedLocatedRecursive.of_framedOn
    {invariant fact : Runtime.State → Prop}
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
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {code : Code .impure}
    (headroom : Nat)
    (imp : ∀ source, fact source → invariant source)
    (recursive :
      FramedLocatedRecursiveOn invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory returnType sourceJoins sourceResult code) :
    CountedFramedLocatedRecursive program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory returnType sourceJoins sourceResult headroom fact code := by
  intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located _ holds
    sourceTyped rootExtension rootFrame sourceExecution
  exact recursive reservedValid rootAvoids rootBelow localsUnreserved located sourceTyped
    (imp _ holds) rootExtension rootFrame sourceExecution

namespace LocatedEntryRelation

/--
A nonpersistent increment `inc x n c false` by any `n ≤ LEAN_RC_INC_MAX` extends a counted
simulation of its continuation `next` at `headroom` and the fact `nextFact` to one of
`inc x n c false; next` at `headroom + n` and the fact `fact`, at every root frame and result
relation, under any runtime that includes the reference-count layer, when every source increment
by `n` of the value of `x` from a state satisfying `fact` and `CountsFit n` reaches a state
satisfying `nextFact` (`transport`; `CountsFit n` comes from `CountsReady (headroom + n)`). The
emitted statement calls the selected `lean_inc` or `lean_inc_ref` for `n = 1` and `lean_inc_n` or
`lean_inc_ref_n` otherwise (`exists_incrementStep`); the call writes only the count of a heap
object, so the reserved blocks of the frame keep their contents. `checkedProgramInput` fixes the
checked program, `header` the ownership declarations of the runtime header, `directTarget` the
emitter target and `functionNames` the function's emitted names. At the fact `CountsAbove floor`
for `fact` and `nextFact`, `transport` is `CountsAbove.increment`.
-/
theorem countedIncRecursive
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
    (includes : RefCountRuntimeLayer.Includes runtime)
    (checkedProgramInput : program.input = certified.program)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (small : count ≤ 0x10000)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.Increment value count check false source later →
            CountsFit count source → nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation (headroom + count) fact
      (.inc objectId count check false next) root clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨sourceValue, laterState, valueRead, incrementStep, nextExecution⟩ :=
    (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp sourceExecution
  have step :
      CertiLean.Runtime.Increment sourceValue count check false sourceState
        laterState :=
    incrementStep
  obtain ⟨_, childLocated, laterZero, laterTyped, callFrame, _, extend⟩ :=
    exists_incrementStep (certified := certified)
      (executionContinuation := executionContinuation) includes checkedProgramInput header
      directTarget functionNames small located (counts.mono (Nat.zero_le _)) sourceTyped valueRead
      step
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      (laterZero.of_zero ((CountsFit.of_countsReady counts).increment step))
      (transport holds valueRead step
        ((CountsFit.of_countsReady counts).mono (Nat.le_add_left count headroom)))
      laterTyped rootExtension
      (rootFrame.trans (callFrame reserved allocationAvoids)) nextExecution
  exact extend child

/--
A nonpersistent single decrement `dec x 1 false false none`, emitted as `lean_dec_ref(x)`, extends a
counted simulation of its continuation `next` at `headroom` and the fact `nextFact` to one of
`dec x 1 false false none; next` at `headroom` and the fact `fact`, at every root frame, lexical
root, Clight tail and result relation, when `0 < floor x`, every state with `fact` has
`CountsAbove floor` (`above`), and every non-final source decrement of the value of `x` from a state
with `fact` reaches a state with `nextFact` (`transport`). The primitive decrement refines the
concrete one (`decrementRefinement`) and the runtime header of the checked program carries the
Clight1 release chain `release`. `CountsAbove floor` puts the count of the object above 1, so the
source step is non-final (`CountsAbove.decrementNonfinal_of_referenceDecrement`) and `lean_dec_ref`
takes its non-final path: it writes the count of a heap object, which the reserved blocks of the
frame avoid, and otherwise preserves every existing block (`exists_nonfinalDecRefStep`).
`checkedProgramInput` fixes the checked program, `objectLayout` the `lean_object` composite,
`namesNodup` the distinct global names and `functionNames` the function's emitted names. At the fact
`CountsAbove floor` and the next fact `CountsAbove (fun y => floor y - 1)`, `above` is the identity
and `transport` is `CountsAbove.decrementNonfinal`.
-/
theorem countedDecRecursive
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
    {ids : CtorReleaseHeaderClight.Identifiers}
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
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {fact nextFact : Runtime.State → Prop}
    (positive : 0 < floor objectId)
    (above : ∀ source, fact source → CountsAbove floor source)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.DecrementNonfinal value false false none source later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        reserved rootMemory sourceJoins sourceResult resultRelation headroom nextFact next root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives ids.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      reserved rootMemory sourceJoins sourceResult resultRelation headroom fact
      (.dec objectId 1 false false none next) root clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  have countsAbove := above sourceState holds
  have step :=
    countsAbove.decrementNonfinal_of_referenceDecrement positive valueRead
      (decrementRefinement.decrement decrementStep)
  obtain
      ⟨_, _, extension, childLocated, laterCounts, _, laterTyped, callFrame, _, extend⟩ :=
    exists_nonfinalDecRefStep (certified := certified)
      (executionContinuation := executionContinuation) decrementRefinement
      checkedProgramInput release objectLayout namesNodup functionNames positive located
      counts countsAbove sourceTyped valueRead decrementStep
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      laterCounts (transport holds valueRead step) laterTyped (rootExtension.trans extension)
      (rootFrame.trans
        (callFrame reserved
          (fun block member => rootFrame.validBlock (reservedValid block member))
          allocationAvoids))
      nextExecution
  exact extend child

/--
A nonpersistent single decrement `dec x 1 true false none`, emitted as `lean_dec(x)`, extends a
counted simulation of its continuation `next` at `headroom` and the fact `nextFact` to one of
`dec x 1 true false none; next` at `headroom` and the fact `fact`, at every root frame, lexical
root, Clight tail and result relation, when `0 < floor x`, every state with `fact` has
`CountsAbove floor` (`above`), and every non-final source decrement of the value of `x` from a state
with `fact` reaches a state with `nextFact` (`transport`), on the concrete model whose runtime
includes the adapted `lean_is_scalar` (`IsScalarRuntimeLayer.extend base`). On a tagged value
`lean_dec` returns at once; on a heap object `CountsAbove floor` puts its count above 1, so the
source step is non-final (`CountsAbove.decrementNonfinal_of_referenceDecrement`) and the inner
`lean_dec_ref` writes the count of a heap object, which the reserved blocks of the frame avoid
(`exists_nonfinalDecStep`). The premises `decrementRefinement`, `checkedProgramInput`, `release`,
`objectLayout`, `namesNodup` and `functionNames` are those of `countedDecRecursive`; at the fact
`CountsAbove floor` and the next fact `CountsAbove (fun y => floor y - 1)`, `above` is the identity
and `transport` is `CountsAbove.decrementNonfinal`.
-/
theorem countedCheckedDecRecursive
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
    {base : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program (IsScalarRuntimeLayer.extend base))}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program (IsScalarRuntimeLayer.extend base))}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program (IsScalarRuntimeLayer.extend base)) → Prop}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some ids.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program (IsScalarRuntimeLayer.extend base))
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId : FVarId}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat}
    {floor : FVarId → Nat}
    {fact nextFact : Runtime.State → Prop}
    (positive : 0 < floor objectId)
    (above : ∀ source, fact source → CountsAbove floor source)
    (transport :
      ∀ {source later : Runtime.State} {value : Runtime.Value},
        fact source → source.read objectId = some value →
          CertiLean.Runtime.DecrementNonfinal value true false none source later →
            nextFact later)
    (nextRecursive :
      CountedLocatedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
        ids.projection directContext lowered functionContinuation executionContinuation
        targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom
        nextFact next root clightTail) :
    CountedLocatedRecursiveWith program (IsScalarRuntimeLayer.extend base) primitives
      ids.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation headroom
      fact (.dec objectId 1 true false none next) root clightTail := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds sourceTyped rootExtension rootFrame
    sourceExecution
  obtain ⟨value, laterState, valueRead, decrementStep, nextExecution⟩ :=
    (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp sourceExecution
  have countsAbove := above sourceState holds
  have step :=
    countsAbove.decrementNonfinal_of_referenceDecrement positive valueRead
      (decrementRefinement.decrement decrementStep)
  obtain
      ⟨_, _, extension, childLocated, laterCounts, _, laterTyped, callFrame, _, extend⟩ :=
    exists_nonfinalDecStep (certified := certified)
      (executionContinuation := executionContinuation) decrementRefinement
      checkedProgramInput release objectLayout namesNodup functionNames positive located
      counts countsAbove sourceTyped valueRead decrementStep
  have allocationAvoids : allocation.embedding.Avoids reserved :=
    rootExtension.avoids rootAvoids fun block isReserved =>
      Nat.lt_of_lt_of_le (reservedValid block isReserved) rootBelow
  obtain ⟨child⟩ :=
    nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
      laterCounts (transport holds valueRead step) laterTyped (rootExtension.trans extension)
      (rootFrame.trans
        (callFrame reserved
          (fun block member => rootFrame.validBlock (reservedValid block member))
          allocationAvoids))
      nextExecution
  exact extend child

section Persistent

variable
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {entryPremises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}

/--
A persistent increment `inc x n c true` extends a recursive simulation of its continuation `next`
to one of `inc x n c true; next`, at every root frame, invariant, result relation, Clight tail,
lexical root and list of entry premises, for every count and check flag, under every runtime: the
emitter prints no statement for it and the source step keeps the world, the source state and the
memory, so the located entry (`afterPersistent`), every entry premise, the frame and the source
typing carry over (`RecursiveBasicBlockSimulation.persistentIncrement`).
-/
theorem persistentIncRecursiveWith
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root entryPremises) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.inc objectId count check true next) clightTail root
      entryPremises :=
  LocatedRecursiveWith.introWith fun premises located held typed holds extension preserved
      execution => by
    obtain ⟨value, laterState, valueRead, step, nextExecution⟩ :=
      (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
    obtain rfl := CertiLean.Runtime.model_persistent_increment_state_eq primitives step
    obtain ⟨child⟩ := nextRecursive.elimWith premises
      (located.afterPersistent (.inl ⟨objectId, count, check, rfl⟩)) held typed holds extension
      preserved nextExecution
    exact ⟨child.persistentIncrement valueRead step⟩

/--
A persistent increment `inc x n c true` extends a recursive simulation of its continuation `next`
to one of `inc x n c true; next`, at every root frame, invariant, result relation and Clight tail,
for every count and check flag, under every runtime: the emitter prints no statement for it and
the source step keeps the state, so the located entry (`afterPersistent`), the frame and
the source typing carry over (`RecursiveBasicBlockSimulation.persistentIncrement`). The framed
simulations `FramedLocatedRecursive` and `FramedLocatedRecursiveOn` are instances; the counted
form is `countedPersistentIncRecursive` (`Heap/Run.lean`). It is
`persistentIncRecursiveWith` at no root and no entry premise.
-/
theorem persistentIncRecursive
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {next : Code .impure}
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.inc objectId count check true next) clightTail :=
  persistentIncRecursiveWith nextRecursive

/--
A persistent decrement `dec x n c true k` extends a recursive simulation of its continuation
`next` to one of `dec x n c true k; next`, at every root frame, invariant, result relation, Clight
tail, lexical root and list of entry premises, for every count, check flag and object count `k`,
under every runtime, when the source decrement is the concrete reference decrement
(`decrementRefinement`), whose persistent step keeps the state: the emitter prints no statement
for it, so the located entry (`afterPersistent`), every entry premise, the frame and the source
typing carry over (`RecursiveBasicBlockSimulation.persistentDecrement`).
-/
theorem persistentDecRecursiveWith
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root entryPremises) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.dec objectId count check true objects next) clightTail root
      entryPremises :=
  LocatedRecursiveWith.introWith fun premises located held typed holds extension preserved
      execution => by
    obtain ⟨value, laterState, valueRead, step, nextExecution⟩ :=
      (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
    obtain rfl := decrementRefinement.persistent_state_eq step
    obtain ⟨child⟩ := nextRecursive.elimWith premises
      (located.afterPersistent (.inr ⟨objectId, count, check, objects, rfl⟩)) held typed holds
      extension preserved nextExecution
    exact ⟨child.persistentDecrement valueRead step⟩

/--
A persistent decrement `dec x n c true k` extends a recursive simulation of its continuation
`next` to one of `dec x n c true k; next`, at every root frame, invariant, result relation and
Clight tail, for every count, check flag and object count `k`, under every runtime, when the
source decrement is the concrete reference decrement (`decrementRefinement`), whose persistent
step keeps the state: the emitter prints no statement for it, so the located entry
(`afterPersistent`), the frame and the source typing carry over
(`RecursiveBasicBlockSimulation.persistentDecrement`). The framed simulations
`FramedLocatedRecursive` and `FramedLocatedRecursiveOn` are instances; the counted form is
`countedPersistentDecRecursive` (`Heap/Run.lean`). It is
`persistentDecRecursiveWith` at no root and no entry premise.
-/
theorem persistentDecRecursive
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    {objectId : FVarId}
    {count : Nat}
    {check : Bool}
    {objects : Option Nat}
    {next : Code .impure}
    (nextRecursive :
      LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.dec objectId count check true objects next) clightTail :=
  persistentDecRecursiveWith decrementRefinement nextRecursive

end Persistent

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime

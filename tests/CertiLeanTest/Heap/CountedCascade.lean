/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.EndToEnd.FirstExport.Execution
import CertiLean.EndToEnd.ToneOf.Callee
import CertiLean.EndToEnd.Dispatcher
import CertiLean.Simulation.Concrete.Body.RunValidate
import CertiLeanTest.Heap.CountedRelease
import CertiLean.EndToEnd.KeepOpt.Certificate
import CertiLean.Simulation.Concrete.Body.Counted

/-!
# A counted `lean_dec_ref` whose release cascades

`releaseReturnBody x y` is `dec x; return y` (`CertiLeanTest.Heap.CountedRelease`).

* `releaseReturnBody_cascade`: at every state where `x` reads, if a heap object, one of
  single-threaded count 1 and the locals `[x]` are `LocalsReady` (`ReadyCell x`), the body
  returns with `CountsReady` at the entry headroom (`countedDecCascadeRecursive`,
  `countedReturnRecursive`). Unlike `releaseReturnBody_counted`, the fields of `x` may reach
  count zero.
* `parentChild_readyCell`: `ReadyCell x` holds of the two-object heap `State.parentChild` where
  `x` holds the parent, whose release frees the child.
* `pair_releaseReady`, `pair_release`: at the entry state `entryState (some m) n` of the pair
  argument `(some m, n)` (the `Option.some` cell at address 0, the pair at address 1, both of
  count 1, `p` bound to the pair), the worklist `[.heap 1]` is `ReleaseReady`
  (`ReleaseReady.of_allocated`), and its release frees the pair and then the cell
  (`pairFreed m n`).
* `dropExport_cascade`: all premises of `DecRef.exists_decRefCascadeExecution` at once, on one
  concrete program and entry. `dropExport` (`dec p; return 7`, whose result does not depend on
  `p`) is entered by `FunctionEntry1` on the memory of the heap image of `(some m, n)`, with
  real constructor blocks (`GeneratedFunctionStateRelation.ofHeapImage`); there the entry state
  is related with `CountsReady 1`, the call `lean_dec_ref(p)` runs to completion, the source
  release frees both objects, and the state after it is related to a memory that the final
  memory of the call preserves, with `CountsReady 1`. It holds for every base runtime, `m`, `n`
  and initial memory; it is one program, not all programs.
* `releaseReturnBody_route`, `projectReleaseBody_route`: `dec x; return y` and
  `let y := x.0; inc y; dec x; return y` are counted runs on the owned locals `[x]`
  (`LocalsRunReady`), so they return with `CountsReady` from every state with
  `OwnedLocalsReady [x] []`, at every count of `x` (`LocalsRunReady.countedReturnRecursive`).
* `constructReturn_route`: `let q := ctor x; return q` is a counted run on `[x]` through the
  constructor step, in which `q` takes the place of `x`.
* `literalReleaseReturn_route`: `let k := l; dec x; return k` of an unboxed scalar literal `l`
  is a counted run on `[x]` through the scalar-literal step, which keeps the owned locals.
* `byteIfRelease_route`: `cases b` on a `UInt8` local with two alternatives, each `dec x; return y`,
  lowers to a C `if` and is a counted run on `[x]` through the `if` step.
* `tone_localsRunReady`, `tone_countedClightCallReturn`: the body of `tone` of
  `EndToEnd.ToneOf`, a switch on its byte parameter `c` whose alternatives bind and return a
  `UInt32` literal, is a counted run on the owned locals `[c]`, every premise discharged on its
  certified program (`LocalsRunReady.scalarSwitch`, `.scalarLiteral`); so its call on `v < 3`
  from the empty heap is a `CountedClightCallReturn` (`LocalsRunReady.countedClightCallReturn`),
  with all premises at once.
* `firstExportCallee`, `firstExport_localsRunReady`, `firstExport_countedClightCallReturn`: the
  body `let fst := p.0; inc fst; dec p; return fst` of `firstExport` of `EndToEnd.FirstExport` is
  a counted run on its owned parameter `[p]` through the projection, increment and release
  steps, every premise discharged on its certified program; so its call on the pair of the heap
  image of `(some m, n)` is a `CountedClightCallReturn` from `headroom + 1` to `headroom`, the
  release of the owned parameter included.
* `firstExportProfile`, `firstExport_release`, `firstExport_checkRun`,
  `firstExport_argumentsCountedRefines`, `firstExport_argumentsReady`, `firstExport_checkedCall`:
  the same body passes the run check `BodyProfile.checkRun` from headroom 1 to 0 with `p` owned,
  evaluated by the kernel; so its function has the claim `ArgumentsCountedRefines` by
  `BodyProfile.checkRun_argumentsCountedRefines`, its premise `ArgumentsReady` holds on the pair of
  the heap image of `(some m, n)`, and the call on that pair is a `CountedClightCallReturn`, with no
  hand proof of the run. `lp64InlineClosure_releaseFacts`: the header of the inline-closure LP64
  configuration declares the decrement functions as external functions, so the release facts of
  the external `decCall` node hold there for every program.
  `firstExportExternalProfile`, `firstExport_checkRun_external`,
  `firstExport_checkRun_external_none`, `firstExport_checkRun_decHeader`: against that header the
  same body passes the check through the `decCall` node, the release of `p` by the external
  `lean_dec_ref`, with the release facts or with the header certificate of the external decrement
  declarations, and fails with neither. The claim
  `BodyProfile.checkRun_argumentsCountedRefines` takes the header of the program certificate, and
  the certificate of `firstExport` is at `DropExport.header`, so the claim is not drawn there.
  `firstExport_checkRun_borrowed`, `checkRun_checkedDec`: the check rejects the `dec p` of that body
  when `p` is borrowed, and rejects every `lean_dec` (`dec x 1 true false none`) without the
  header certificate of the external decrement declarations.
* `pair_ownedLocalsReady`: that entry fact holds at the entry on `(some m, n)`, where the pair has
  count 1, by the heap-image theorem `HeapImage.argumentsReady`. `pair_increment`,
  `pairShared_release`: after `inc p` the pair has count 2 and the release of one `p` is the
  nonfinal step, which keeps `OwnedLocalsReady [p] []`.
  `pair_ownedRun`: the source run of `let c := p.0; inc c; dec p` from the entry keeps
  `OwnedLocalsReady` after each step; the release of `p` frees the pair and leaves the cell at
  count 1, owned by `c`.
* `pair_bindParams`: the same fact after binding `p` to the pair on the source heap of the
  image (`OwnedLocalsReady.of_bindParams`).
* `pair_allocateConstructor`: a constructor `q := ctor p` allocated at that entry leaves
  `OwnedLocalsReady [q] []` (`OwnedLocalsReady.allocateConstructor`), and a scalar `k := 7`
  written there keeps `OwnedLocalsReady [p] []` (`pair_writeScalar`, `OwnedLocalsReady.write`).

The cold path of `lean_dec_ref` is the external contract `RefCountRuntimeLayer.ColdRelease` of
`lean_dec_ref_cold`, a model of the loop of Lean 4.35 `object.cpp`, not a verified C++
implementation.

The counted result is a level (1) operational refinement.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLeanTest.Heap.CountedRelease (releaseReturnBody)

namespace CertiLeanTest.Heap.CountedCascade

/-- `x` reads, if a heap object, one of single-threaded count 1, and the locals `[x]` are
`LocalsReady`. -/
def ReadyCell (objectId : FVarId) (source : CertiLean.Runtime.State) : Prop :=
  CertiLean.Runtime.LocalsReady source [objectId] ∧
    ∀ address, source.read objectId = some (.heap address) →
      ∃ object, source.heap address = some object ∧
        object.header.references = .singleThreaded 1

/--
`releaseReturnBody x y` returns with `CountsReady headroom` from every state with
`ReadyCell x` (`countedDecCascadeRecursive`, `countedReturnRecursive`), when `y` has the
representation of `returnType`, on a runtime that includes the reference-count layer.
-/
theorem releaseReturnBody_cascade
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom (ReadyCell objectId)
      (releaseReturnBody objectId resultId) :=
  LocatedEntryRelation.countedDecCascadeRecursive (certified := certified)
    (nextFact := fun _ => True) decrementRefinement checkedProgramInput release objectLayout
    namesNodup functionNames
    (fun holds read =>
      let ⟨object, lookup, single⟩ := holds.2 _ read
      ⟨object, lookup, single, holds.1.releaseReady (List.mem_singleton_self _) read⟩)
    includes (fun _ _ _ => trivial)
    (LocatedEntryRelation.countedReturnRecursive resultId ready (Nat.le_refl headroom))

/-- `ReadyCell x` holds where `x` holds the parent of `State.parentChild`. -/
theorem parentChild_readyCell (objectId : FVarId) :
    ReadyCell objectId (CertiLean.Runtime.State.parentChild fun _ => some (.heap 0)) :=
  ⟨CertiLean.Runtime.State.parentChild_localsReady rfl, fun address read => by
    simp only [CertiLean.Runtime.State.read, CertiLean.Runtime.State.parentChild,
      Option.some.injEq, CertiLean.Runtime.Value.heap.injEq] at read
    subst read
    exact ⟨_, rfl, rfl⟩⟩

open CertiLean.EndToEnd in
/-- The pair `(some m, n)` of the heap image `FirstExport.argumentImage (some m) n`. -/
def pairObject (n : UInt32) : CertiLean.Runtime.HeapObject :=
  CertiLean.Runtime.HeapObject.initialConstructor
    (ConstructorImage.info ⟨0, [.ref 0, .tagged n.toNat]⟩) [.heap 0, .tagged n.toNat]

/-- The `Option.some` cell of `m` of the heap image `FirstExport.argumentImage (some m) n`. -/
def cellObject (m : UInt32) : CertiLean.Runtime.HeapObject :=
  CertiLean.Runtime.HeapObject.initialConstructor
    (ConstructorImage.info ⟨1, [.tagged m.toNat]⟩) [.tagged m.toNat]

open CertiLean.EndToEnd in
/-- The heap at the entry on `(some m, n)`: the pair at address 1 and the cell at address 0. -/
theorem pairState_heap (m n : UInt32) :
    (FirstExport.entryState (some m) n).heap = fun address =>
      if address = 1 then some (pairObject n)
      else if address = 0 then some (cellObject m) else none :=
  rfl

open CertiLean.EndToEnd in
/-- The state after the release of the pair: both objects erased. -/
def pairFreed (m n : UInt32) : CertiLean.Runtime.State :=
  ((FirstExport.entryState (some m) n).eraseObject 1).eraseObject 0

open CertiLean.EndToEnd in
/-- Every address that an object of the heap at the entry on `(some m, n)` names
(`Payload.refsTo`) is allocated: the pair names the cell, and the cell names nothing. -/
theorem pairState_fields (m n : UInt32) :
    ∀ {holder address : CertiLean.Runtime.Address} {object : CertiLean.Runtime.HeapObject},
      (FirstExport.entryState (some m) n).heap holder = some object →
        0 < object.payload.refsTo address →
          ((FirstExport.entryState (some m) n).heap address).isSome := by
  intro holder address object lookup named
  rw [pairState_heap] at lookup
  by_cases one : holder = 1
  · simp only [one, ↓reduceIte, Option.some.injEq] at lookup
    subst lookup
    obtain ⟨_, ⟨⟩, member⟩ := CertiLean.Runtime.Payload.refsTo_pos named
    simp only [List.mem_cons, CertiLean.Runtime.Value.heap.injEq, reduceCtorEq,
      List.not_mem_nil, or_false] at member
    subst member
    rfl
  · by_cases zero : holder = 0
    · simp only [zero, Nat.zero_ne_one, ↓reduceIte, Option.some.injEq] at lookup
      subst lookup
      obtain ⟨_, ⟨⟩, member⟩ := CertiLean.Runtime.Payload.refsTo_pos named
      simp at member
    · simp [one, zero] at lookup

open CertiLean.EndToEnd in
/-- At the entry on `(some m, n)`, `p` reads the pair. -/
theorem pairState_read (m n : UInt32) :
    (FirstExport.entryState (some m) n).read (uniqFVarId 1) = some (.heap 1) :=
  rfl

open CertiLean.EndToEnd in
/--
At the entry on `(some m, n)`, the worklist `[.heap 1]` of the pair is `ReleaseReady`: the pair
is named once (by the worklist) and the cell once (by the pair), each of count 1
(`ReleaseReady.of_allocated`).
-/
theorem pair_releaseReady (m n : UInt32) :
    CertiLean.Runtime.ReleaseReady (FirstExport.entryState (some m) n) [.heap 1] := by
  refine CertiLean.Runtime.ReleaseReady.of_allocated ?_ ?_ ?_
  · intro address member
    rw [List.mem_singleton, CertiLean.Runtime.Value.heap.injEq] at member
    subst member
    rfl
  · exact fun lookup named => pairState_fields m n lookup named
  · intro address object lookup
    rw [pairState_heap] at lookup
    by_cases one : address = 1
    · simp only [one, ↓reduceIte, Option.some.injEq] at lookup
      subst lookup one
      exact .inr ⟨1, rfl, .inl ⟨_, _, _, rfl⟩, Nat.le_of_eq rfl⟩
    · by_cases zero : address = 0
      · simp only [zero, Nat.zero_ne_one, ↓reduceIte, Option.some.injEq] at lookup
        subst lookup zero
        exact .inr ⟨1, rfl, .inl ⟨_, _, _, rfl⟩, Nat.le_of_eq rfl⟩
      · simp [one, zero] at lookup

open CertiLean.EndToEnd in
/-- The release of the pair at the entry on `(some m, n)` frees the pair, then the cell, and
drops the two scalar fields. -/
theorem pair_release (m n : UInt32) :
    CertiLean.Runtime.SynchronousRelease [.heap 1] (FirstExport.entryState (some m) n) []
      (pairFreed m n) :=
  .tail (.final (object := pairObject n) rfl .singleThreaded rfl)
    (.tail (.final (object := cellObject m) rfl .singleThreaded rfl)
      (.tail (.tagged _ _ _) (.tail (.tagged _ _ _) (.refl _ _))))

open CertiLean.EndToEnd in
/-- The C parameter list of `dropExport` is the `lean_object *` local `v_p_1_`. -/
theorem dropExport_parameters :
    DropExport.lowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier "v_p_1_", objectType)] := by
  kernel_rfl

open CertiLean.EndToEnd in
/--
**A cascade of `lean_dec_ref` at a concrete generated-function entry.** For every base runtime
`base`, every `m n : UInt32` and every initial memory: `dropExport`, whose body is `dec p;
return 7` (`DropExport.lowered_body`: the call `lean_dec_ref(v_p_1_)`, then `v___x_2_ = 7;
return v___x_2_`, a result that does not depend on the freed objects), entered by
`FunctionEntry1` over `RefCountRuntimeLayer.extend base` with the C argument of the pair
`(some m, n)` on the memory of its heap image, has at once:

* a release certificate `ids` of its runtime header and the entry of its C function;
* the state relation of the generated function between `entryState (some m) n` (the cell at
  address 0 and the pair at address 1, real constructor blocks with their size words, headers
  and fields) and the entry memory, `CountsReady 1`, and the C argument representing `p`;
* the premises `ReleaseReady` and the release of `p` to `pairFreed m n`, where the pair and the
  cell are both erased;
* a complete Clight1 call `lean_dec_ref(p)` from the entry memory, whose `lean_dec_ref_cold`
  frees both blocks, and a memory `cascadeMemory`, related to `pairFreed m n` with
  `CountsReady 1`, whose blocks the final memory of the call preserves.

This is the instance of `DecRef.exists_decRefCascadeExecution` (through
`DecRef.exists_decRefCascadeExecution_of_certificate`) with every premise discharged on one
program; it covers this example, not all programs.
-/
theorem dropExport_cascade (base : Concrete.Runtime.Interface) (m n : UInt32)
    (initialMemory : Memory.State) :
    ∃ (ids : CtorReleaseHeaderClight.Identifiers)
      (locals :
        ClightSemantics.LocalEnvironment
          (clightModel DropExport.checked (RefCountRuntimeLayer.extend base)))
      (temps :
        ClightSemantics.TempEnvironment
          (clightModel DropExport.checked (RefCountRuntimeLayer.extend base)))
      (entryMemory : Memory.State) (allocation : BlockAllocation)
      (cascadeMemory finalMemory : Memory.State),
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
          LP64ClightContext.context DropExport.header ids ∧
        ClightSemantics.FunctionEntry1
          (clightModel DropExport.checked (RefCountRuntimeLayer.extend base))
          (allocator DropExport.checked (RefCountRuntimeLayer.extend base))
          DropExport.lowered.function
          [(FirstExport.argumentImage (some m) n).2.target
            ((FirstExport.argumentImage (some m) n).1.target initialMemory).2]
          ((FirstExport.argumentImage (some m) n).1.target initialMemory).1 locals temps
          entryMemory ∧
        GeneratedFunctionStateRelation ids.projection DropExport.checked.composites locals
          allocation (FirstExport.entryState (some m) n) entryMemory ∧
        CountsReady 1 allocation (FirstExport.entryState (some m) n) entryMemory ∧
        (FirstExport.entryState (some m) n).read (uniqFVarId 1) = some (.heap 1) ∧
        allocation.ValueRelation (.heap 1)
          ((FirstExport.argumentImage (some m) n).2.target
            ((FirstExport.argumentImage (some m) n).1.target initialMemory).2) ∧
        CertiLean.Runtime.ReleaseReady (FirstExport.entryState (some m) n) [.heap 1] ∧
        CertiLean.Runtime.SynchronousRelease [.heap 1] (FirstExport.entryState (some m) n) []
          (pairFreed m n) ∧
        (pairFreed m n).heap 0 = none ∧ (pairFreed m n).heap 1 = none ∧
        GeneratedFunctionStateRelation ids.projection DropExport.checked.composites locals
          allocation (pairFreed m n) cascadeMemory ∧
        CountsReady 1 allocation (pairFreed m n) cascadeMemory ∧
        Nonempty
          (Σ entryCallMemory, Σ countMemory, Σ innerCountMemory, Σ callMemory,
            GeneratedMain.Clight1Execution.RefCount.DecRefColdExecution
              (clightModel DropExport.checked (RefCountRuntimeLayer.extend base))
              (Laws.Clight1FunctionEntry DropExport.checked (RefCountRuntimeLayer.extend base))
              ids
              (ToClight.externalFunction LP64ClightContext.context "lean_dec_ref_cold"
                (ToClight.externalSignature [CtorReleaseHeaderClight.objectPointerType ids]
                  .void Clight.defaultCallingConvention))
              (.pointer (allocation.embedding 1) Offset.zero) (.int (1 : Int32).toUInt32)
              (Scalar.valueOfBool false) (.int (1 : Int32).toUInt32)
              (Scalar.valueOfBool true) .undefined entryMemory entryCallMemory countMemory
              innerCountMemory callMemory finalMemory) ∧
        cascadeMemory.PreservesExistingBlocks finalMemory := by
  obtain ⟨ids, release, -⟩ := DropExport.releaseHeader
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    Laws.functionEntry_nonempty DropExport.checked (RefCountRuntimeLayer.extend base)
      DropExport.lowered.function
      [(FirstExport.argumentImage (some m) n).2.target
        ((FirstExport.argumentImage (some m) n).1.target initialMemory).2]
      ((FirstExport.argumentImage (some m) n).1.target initialMemory).1
      (by decide +kernel)
      (by
        rw [dropExport_parameters]
        intro parameter member
        simp only [List.mem_singleton] at member
        subst member
        exact .pointer _ _)
      (by rw [dropExport_parameters]; rfl)
  obtain ⟨allocation, relation, represented, counts, -⟩ :=
    FirstExport.exists_entryRelation ids.projection (some m) n entry
  obtain ⟨cascadeMemory, finalMemory, laterRelation, laterCounts, -, -, -, -, execution,
      preservation⟩ :=
    DecRef.exists_decRefCascadeExecution_of_certificate (certified := DropExport.programCertificate)
      DropExport.checked_input release (RefCountRuntimeLayer.includes_extend base)
      (FirstExport.objectLayout_eq release) DropExport.programCertificate.definitionNamesNodup
      relation counts (address := 1) (object := pairObject n) rfl rfl (pair_releaseReady m n)
      (pair_release m n) (fun freed => nomatch freed)
  exact ⟨ids, locals, temps, entryMemory, allocation, cascadeMemory, finalMemory, release, entry,
    relation, counts, rfl, represented, pair_releaseReady m n, pair_release m n, rfl, rfl,
    laterRelation, laterCounts, execution, preservation⟩

/--
`releaseReturnBody x y` (`dec x; return y`) is a counted run on the owned locals `[x]`
(`LocalsRunReady.dec`, `LocalsRunReady.return`), so it returns with `CountsReady headroom` from
every state with `OwnedLocalsReady [x] []`, at every count of `x`
(`LocalsRunReady.countedReturnRecursive`).
-/
theorem releaseReturnBody_route
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom
      (CertiLean.Runtime.OwnedLocalsReady [objectId] [])
      (releaseReturnBody objectId resultId) :=
  LocalsRunReady.countedReturnRecursive (strict := false)
    (.dec (owned := []) decrementRefinement release rfl includes objectLayout
      (.return resultId ready (Nat.le_refl headroom) nofun))
    checkedProgramInput directTarget functionNames compatibility callsNotLocal

/-- `let y := x.0; inc y; dec x; return y`: the field `y` of `x` is borrowed, then owned by the
increment, and survives the release of `x`. -/
def projectReleaseBody (declaration : LetDecl .impure) (objectId : FVarId) : Code .impure :=
  .let declaration
    (.inc declaration.fvarId 1 true false
      (.dec objectId 1 false false none (.return declaration.fvarId)))

/--
`projectReleaseBody` is a counted run on the owned locals `[x]` through all three counted steps
(`LocalsRunReady.projection`, `.inc`, `.perm`, `.dec`, `.return`), so it returns with
`CountsReady headroom` from every state with `OwnedLocalsReady [x] []` at headroom
`headroom + 1`, when `y` is not `x` and the projection identifiers of the release header are those
of the generated-main inline header.
-/
theorem projectReleaseBody_route
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (inlineIds : ids.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (header :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (certificate : Laws.GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = Laws.GeneratedMain.Clight1Execution.Layout.composites)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    {declaration : LetDecl .impure} {objectId : FVarId} {headroom : Nat}
    (valueShape : declaration.value = .oproj 0 objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    (fresh : objectId.name ≠ declaration.fvarId.name)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType declaration.fvarId) :
    CountedReturnRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult (headroom + 1) headroom
      (CertiLean.Runtime.OwnedLocalsReady [objectId] [])
      (projectReleaseBody declaration objectId) :=
  LocalsRunReady.countedReturnRecursive (strict := false)
    (.projection inlineIds certificate composites_eq valueShape objectType
      (.inl (List.mem_singleton_self _))
      (fun other member => by
        rw [List.mem_singleton] at member
        subst member
        exact fresh)
      (.inc (count := 1) includes header (by decide) (.inr (List.mem_cons_self ..))
        (.perm (List.Perm.swap objectId declaration.fvarId [])
          (.dec decrementRefinement release rfl includes objectLayout
            (.return declaration.fvarId ready (Nat.le_refl headroom) nofun)))))
    checkedProgramInput directTarget functionNames compatibility callsNotLocal

/--
`let q := ctor x; return q`, a constructor of the owned `x` with an object, `usize` or scalar
field, is a counted run on the owned locals `[x]` (`LocalsRunReady.constructor`, `.return`): `q`
takes the place of `x`, and the body returns with `CountsReady headroom` from every state with
`OwnedLocalsReady [x] []`, when the count `1` of `q` has room for increments by `headroom`.
-/
theorem constructReturn_route
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    {functionDeclaration : Decl .impure}
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    {declaration : LetDecl .impure} {info : CtorInfo} {objectId : FVarId} {headroom : Nat}
    (valueShape : declaration.value = .ctor info #[.fvar objectId])
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType declaration.fvarId) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom
      (CertiLean.Runtime.OwnedLocalsReady [objectId] [])
      (.let declaration (.return declaration.fvarId)) :=
  LocalsRunReady.countedReturnRecursive (strict := false)
    (.constructor (owned := []) (argumentIds := [objectId]) includes directContext_eq
      setterHeader valueShape reference rfl room (fun _ member => nomatch member)
      (.return declaration.fvarId ready (Nat.le_refl headroom) nofun))
    checkedProgramInput directTarget functionNames compatibility callsNotLocal

/--
`let k := l; dec x; return k`, an unboxed scalar literal `l` bound before the release of the owned
`x`, is a counted run on the owned locals `[x]` (`LocalsRunReady.scalarLiteral`, `.dec`,
`.return`): the literal keeps the owned locals, and the body returns with `CountsReady headroom`
from every state with `OwnedLocalsReady [x] []`, at every count of `x`.
-/
theorem literalReleaseReturn_route
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (checkedProgramInput : program.input = certified.program)
    {functionDeclaration : Decl .impure}
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    {declaration : LetDecl .impure} {literal : LitValue} {objectId : FVarId} {headroom : Nat}
    (valueShape : declaration.value = .lit literal)
    (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
    (fresh : objectId.name ≠ declaration.fvarId.name)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType declaration.fvarId) :
    CountedReturnRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom
      (CertiLean.Runtime.OwnedLocalsReady [objectId] [])
      (.let declaration (.dec objectId 1 false false none (.return declaration.fvarId))) :=
  LocalsRunReady.countedReturnRecursive (strict := false)
    (.scalarLiteral directContext_eq literalRefinement valueShape scalarLiteral
      (fun other member => by
        rw [List.mem_singleton] at member
        subst member
        exact fresh)
      (.dec (owned := []) decrementRefinement release rfl includes objectLayout
        (.return declaration.fvarId ready (Nat.le_refl headroom) nofun)))
    checkedProgramInput directTarget functionNames compatibility callsNotLocal

/--
`cases b` on a `UInt8` local `b` with a constructor alternative and a default, each
`dec x; return y`, lowers to a C `if` and is a counted run on the owned locals `[x]`
(`LocalsRunReady.scalarIf`, `.dec`, `.return`): both alternatives release the same owned `x`, and
the body returns with `CountsReady headroom` from every state with `OwnedLocalsReady [x] []`.
-/
theorem byteIfRelease_route
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {ids : CtorReleaseHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (release :
      GeneratedMain.DataRuntimeHeaderClight.ReleaseBoundaryCertificate
        LP64ClightContext.context runtimeHeader ids)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (objectLayout :
      program.composites ids.projection.objectComposite =
        some (ConcreteTypeLayout.Projection.objectLayout ids.projection))
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    {typeName : Name} {resultType : Expr} {info : CtorInfo}
    {byteId objectId resultId : FVarId} {headroom : Nat}
    (byteType : directContext.localType byteId = some ImpureType.uint8)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CountedReturnRecursive program runtime primitives ids.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom
      (CertiLean.Runtime.OwnedLocalsReady [objectId] [])
      (.cases (.mk typeName resultType byteId
        ⟨[.ctorAlt info (releaseReturnBody objectId resultId),
          .default (releaseReturnBody objectId resultId)]⟩)) :=
  LocalsRunReady.countedReturnRecursive (strict := false)
    (.scalarIf byteType rfl
      (fun alternative member => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;>
          (simp only [releaseReturnBody, Alt.getCode]
           rw [Direct.emitJoinPoints, Direct.emitJoinPoints]
           rfl))
      (fun alternative member => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;>
          exact .dec (owned := []) decrementRefinement release rfl includes objectLayout
            (.return resultId ready (Nat.le_refl headroom) nofun)))
    checkedProgramInput directTarget functionNames compatibility callsNotLocal

open CertiLean.EndToEnd.ToneOf in
/--
The body of `tone` of `EndToEnd.ToneOf` (`cases c` on its `uint8_t` parameter `c`, each
alternative `let x := w; return x` of a `UInt32` literal `w`) is a counted run on the owned
locals `[c]` with no borrowed local (`LocalsRunReady.scalarSwitch`, `.scalarLiteral`, `.return`),
from `headroom` to every `finalHeadroom ≤ headroom`, with every premise of the route discharged
on its certified program, for every primitive set whose literal steps are concrete literal steps.
-/
theorem tone_localsRunReady
    (runtime : Concrete.Runtime.Interface)
    {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {headroom finalHeadroom : Nat}
    (le : finalHeadroom ≤ headroom) :
    LocalsRunReady programCertificate checked runtime projectionIds primitives toneContext
      internalToneDeclaration.type finalHeadroom [] [] false headroom
      [internalToneParameter.fvarId] [] toneCode := by
  have arms :
      ∀ alternative ∈ internalAlternatives,
        LocalsRunReady programCertificate checked runtime projectionIds primitives toneContext
          internalToneDeclaration.type finalHeadroom [] [] false headroom
          [internalToneParameter.fvarId] [] alternative.getCode := by
    intro alternative member
    simp only [internalAlternatives, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      exact .scalarLiteral (functionDeclaration := internalToneDeclaration) rfl
        literalRefinement rfl (.uint32 _)
        (fun other member => by
          rw [List.mem_singleton] at member
          subst member
          decide)
        (.return _ ⟨ImpureType.uint32, .uint32, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
          le nofun)
  exact
    .scalarSwitch (alternatives := internalAlternatives) (by decide +kernel)
      toneContext_localType (by kernel_rfl)
      (fun alternative member => by
        simp only [internalAlternatives, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl <;> kernel_rfl)
      arms

open CertiLean.EndToEnd.ToneOf in
/--
The call of `tone` on a byte `v < 3` from the empty caller heap, under every call relation `R`
of the source primitives, is a `CountedClightCallReturn` from `headroom` to `headroom` to the
word `toneWord v` (`LocalsRunReady.countedClightCallReturn` on `tone_localsRunReady`): all
premises at once, with the entry fact supplied by the empty heap image.
-/
theorem tone_countedClightCallReturn
    (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {R : Source.CallRel (CertiLean.Runtime.model Source.Model.prims)}
    {v : UInt8} (index : v.toNat < 3) (headroom : Nat) :
    ∃ bodyState,
      CountedClightCallReturn checked runtime projectionIds toneLowered.function
        (GeneratedValueType · internalToneDeclaration.type) headroom headroom
        [.scalar (.uint8 v)] CertiLean.Runtime.State.empty
        (Source.Model.leave CertiLean.Runtime.State.empty bodyState)
        (.scalar (.uint32 (toneWord v))) := by
  obtain ⟨bodyState, execution⟩ :=
    toneBody_run (R := R) (Source.Model.enter CertiLean.Runtime.State.empty) index
  exact
    ⟨bodyState,
      LocalsRunReady.countedClightCallReturn (toneCallee runtime)
        (primitives := { Source.Model.prims with call := R })
        (tone_localsRunReady runtime (fun _ _ _ _ evaluation => evaluation) projectionIds
          (Nat.le_refl headroom))
        checked_input rfl
        (HeapImage.argumentsReady (image := []) trivial rfl rfl (fun _ member => nomatch member)
          (fun _ => by simp [HeapImage.fieldRefs]))
        (show [internalToneParameter.fvarId.name].Nodup by simp) (.cons (.scalar _) .nil) rfl
        execution (globalsAbsent_sound (program := checked)
          (function := toneLowered.function) (by decide +kernel))⟩

open CertiLean.EndToEnd in
/-- The pair `.heap 1` is an object of the image of `(some m, n)`. -/
theorem pair_roots (m n : UInt32) :
    ∀ address, CertiLean.Runtime.Value.heap address ∈ [CertiLean.Runtime.Value.heap 1] →
      address < (FirstExport.argumentImage (some m) n).1.length := by
  intro address member
  rw [List.mem_singleton, CertiLean.Runtime.Value.heap.injEq] at member
  subst member
  exact Nat.one_lt_two

open CertiLean.EndToEnd in
/-- In the image of `(some m, n)` with the worklist `[.heap 1]`, every object is named at most
once: the pair by the worklist, the cell by the pair. -/
theorem pair_once (m n : UInt32) :
    ∀ address, [CertiLean.Runtime.Value.heap 1].count (.heap address) +
      (FirstExport.argumentImage (some m) n).1.fieldRefs address ≤ 1 := by
  intro address
  by_cases one : address = 1
  · subst one
    simp [HeapImage.fieldRefs, FirstExport.argumentImage, objectImage, ImageValue.source]
  · by_cases zero : address = 0
    · subst zero
      simp [HeapImage.fieldRefs, FirstExport.argumentImage, objectImage, ImageValue.source]
    · simp [HeapImage.fieldRefs, FirstExport.argumentImage, objectImage, ImageValue.source,
        Ne.symm one, Ne.symm zero]

open CertiLean.EndToEnd in
/-- `OwnedLocalsReady [p] []` holds at the entry on `(some m, n)`, where the pair has count 1:
the pair is named once, by `p`, and the cell once, by the pair (`HeapImage.argumentsReady`).
The entry fact of `releaseReturnBody_route` and `projectReleaseBody_route` is inhabited. -/
theorem pair_ownedLocalsReady (m n : UInt32) :
    CertiLean.Runtime.OwnedLocalsReady [uniqFVarId 1] [] (FirstExport.entryState (some m) n) := by
  have params :
      [uniqFVarId 1].filterMap (FirstExport.entryState (some m) n).read = [.heap 1] := by
    rw [List.filterMap_cons_some (pairState_read m n), List.filterMap_nil]
  apply CertiLean.Runtime.OwnedLocalsReady.of_arguments
  rw [params]
  exact HeapImage.argumentsReady (FirstExport.argumentImage_wellFormed (some m) n).1 rfl rfl
    (pair_roots m n) (pair_once m n)

open CertiLean.EndToEnd in
/-- Binding the parameter `p` to the pair on the source heap of the image of `(some m, n)` gives
`OwnedLocalsReady [p] []`, for every primitive set (`OwnedLocalsReady.of_bindParams`). -/
theorem pair_bindParams (primitives : CertiLean.Runtime.Primitives) (m n : UInt32) :
    ∃ bound,
      bindParams (CertiLean.Runtime.model primitives)
          [{ fvarId := uniqFVarId 1, binderName := `p, type := default, borrow := false }]
          [.heap 1] (FirstExport.argumentImage (some m) n).1.source = some bound ∧
        CertiLean.Runtime.OwnedLocalsReady [uniqFVarId 1] [] bound := by
  have binding :
      bindParams (CertiLean.Runtime.model primitives)
          [{ fvarId := uniqFVarId 1, binderName := `p, type := default, borrow := false }]
          [.heap 1] (FirstExport.argumentImage (some m) n).1.source =
        some (FirstExport.entryState (some m) n) :=
    rfl
  refine ⟨_, binding, CertiLean.Runtime.OwnedLocalsReady.of_bindParams (by simp) binding
    (HeapImage.argumentsReady (FirstExport.argumentImage_wellFormed (some m) n).1 rfl rfl
      (pair_roots m n) (pair_once m n))⟩

open CertiLean.EndToEnd in
/-- A constructor `q := ctor p` allocated at the entry on `(some m, n)` takes the place of `p`:
`OwnedLocalsReady [q] []` holds after it (`OwnedLocalsReady.allocateConstructor`), with the new
object at the frontier `2`. -/
theorem pair_allocateConstructor (m n : UInt32) :
    CertiLean.Runtime.OwnedLocalsReady [uniqFVarId 3] []
      (((FirstExport.entryState (some m) n).allocateConstructor
          (ConstructorImage.info ⟨0, [.ref 0]⟩) [.heap 1]).1.write (uniqFVarId 3)
        ((FirstExport.entryState (some m) n).allocateConstructor
          (ConstructorImage.info ⟨0, [.ref 0]⟩) [.heap 1]).2) :=
  CertiLean.Runtime.OwnedLocalsReady.allocateConstructor (arguments := [uniqFVarId 1])
    (owned := []) (pair_ownedLocalsReady m n)
    (by rw [List.filterMap_cons_some (pairState_read m n), List.filterMap_nil])
    (fun _ member => nomatch member)

open CertiLean.EndToEnd in
/-- A scalar `k := 7` written at the entry on `(some m, n)` keeps `OwnedLocalsReady [p] []`
(`OwnedLocalsReady.write`). -/
theorem pair_writeScalar (m n : UInt32) :
    CertiLean.Runtime.OwnedLocalsReady [uniqFVarId 1] []
      ((FirstExport.entryState (some m) n).write (uniqFVarId 2) (.scalar (.uint8 7))) :=
  (pair_ownedLocalsReady m n).write
    (fun other member => by
      rw [List.mem_singleton] at member
      subst member
      simp)
    nofun

open CertiLean.EndToEnd in
/-- The state after `inc p` at the entry on `(some m, n)`: the pair has count 2. -/
def pairShared (m n : UInt32) : CertiLean.Runtime.State :=
  (FirstExport.entryState (some m) n).replaceObject 1
    ((pairObject n).withReferences ((pairObject n).header.references.increment 1))

open CertiLean.EndToEnd in
/-- `inc p` at the entry on `(some m, n)` keeps `OwnedLocalsReady`, with the owned locals now
`[p, p]` (`OwnedLocalsReady.increment`). -/
theorem pair_increment (m n : UInt32) :
    CertiLean.Runtime.Increment (.heap 1) 1 false false (FirstExport.entryState (some m) n)
        (pairShared m n) ∧
      CertiLean.Runtime.OwnedLocalsReady [uniqFVarId 1, uniqFVarId 1] [] (pairShared m n) := by
  have step :
      CertiLean.Runtime.Increment (.heap 1) 1 false false (FirstExport.entryState (some m) n)
        (pairShared m n) :=
    .heap (object := pairObject n) rfl
  refine ⟨step, (pair_ownedLocalsReady m n).increment (.inl (List.mem_singleton_self _))
    (pairState_read m n) ?_ step⟩
  intro address object references same lookup single
  rw [CertiLean.Runtime.Value.heap.injEq] at same
  subst same
  rw [pairState_heap] at lookup
  simp only [↓reduceIte, Option.some.injEq] at lookup
  subst lookup
  obtain rfl : references = 1 := (CertiLean.Runtime.RefCount.singleThreaded.inj single).symm
  decide

open CertiLean.EndToEnd in
/-- After `inc p`, the source release of one `p` is the nonfinal step to count 1, and it leaves
`OwnedLocalsReady [p] []` (`OwnedLocalsReady.release`): the decrement at a count above 1 is
inhabited. -/
theorem pairShared_release (m n : UInt32) :
    ∃ later, CertiLean.Runtime.SynchronousRelease [.heap 1] (pairShared m n) [] later ∧
      CertiLean.Runtime.OwnedLocalsReady [uniqFVarId 1] [] later := by
  have release :
      CertiLean.Runtime.SynchronousRelease [.heap 1] (pairShared m n) []
        ((pairShared m n).replaceObject 1
          ((((pairObject n).withReferences ((pairObject n).header.references.increment 1))
            ).withReferences (.singleThreaded 1))) :=
    .tail (.nonfinal rfl rfl) (.refl _ _)
  exact ⟨_, release, (pair_increment m n).2.release rfl release⟩

open CertiLean.EndToEnd in
/-- The run of `let c := p.0; inc c; dec p` from the entry on `(some m, n)`, step by step, with
`OwnedLocalsReady` after each (`OwnedLocalsReady.projection`, `.increment`, `.perm`,
`.release`): `c` is borrowed after the projection, owned after the increment, and the release of
`p` frees the pair and lowers the cell to count 1, owned by `c`. -/
theorem pair_ownedRun (m n : UInt32) :
    ∃ incremented released,
      CertiLean.Runtime.OwnedLocalsReady [uniqFVarId 1] [uniqFVarId 2]
          ((FirstExport.entryState (some m) n).write (uniqFVarId 2) (.heap 0)) ∧
        CertiLean.Runtime.Increment (.heap 0) 1 true false
          ((FirstExport.entryState (some m) n).write (uniqFVarId 2) (.heap 0)) incremented ∧
        CertiLean.Runtime.OwnedLocalsReady [uniqFVarId 1, uniqFVarId 2] [uniqFVarId 2]
          incremented ∧
        CertiLean.Runtime.SynchronousRelease [.heap 1] incremented [] released ∧
        CertiLean.Runtime.OwnedLocalsReady [uniqFVarId 2] [] released ∧
        released.heap 1 = none ∧
        released.heap 0 = some ((cellObject m).withReferences (.singleThreaded 1)) := by
  have projected :=
    (pair_ownedLocalsReady m n).projection (resultId := uniqFVarId 2) (index := 0)
      (result := .heap 0) (.inl (List.mem_singleton_self _)) (pairState_read m n)
      (.constructor (object := pairObject n) rfl rfl rfl)
      (fun other member => by
        rw [List.mem_singleton] at member
        subst member
        simp)
  have cell :
      ((FirstExport.entryState (some m) n).write (uniqFVarId 2) (.heap 0)).heap 0 =
        some (cellObject m) :=
    rfl
  have step :=
    CertiLean.Runtime.Increment.heap (count := 1) (check := true) cell
  have incremented :=
    projected.increment (.inr (List.mem_singleton_self _))
      (by simp [CertiLean.Runtime.State.read_write])
      (fun address object references same lookup single => by
        rw [CertiLean.Runtime.Value.heap.injEq] at same
        subst same
        rw [cell, Option.some.injEq] at lookup
        subst lookup
        obtain rfl : references = 1 :=
          (CertiLean.Runtime.RefCount.singleThreaded.inj single).symm
        decide)
      step
  have swapped := incremented.perm (List.Perm.swap (uniqFVarId 1) (uniqFVarId 2) [])
  have release :
      CertiLean.Runtime.SynchronousRelease [.heap 1]
        (((FirstExport.entryState (some m) n).write (uniqFVarId 2) (.heap 0)).replaceObject 0
          ((cellObject m).withReferences ((cellObject m).header.references.increment 1))) []
        ((((FirstExport.entryState (some m) n).write (uniqFVarId 2) (.heap 0)).replaceObject 0
          ((cellObject m).withReferences ((cellObject m).header.references.increment 1))
            ).eraseObject 1 |>.replaceObject 0
          (((cellObject m).withReferences ((cellObject m).header.references.increment 1)
            ).withReferences (.singleThreaded 1))) :=
    .tail (.final (object := pairObject n) rfl .singleThreaded rfl)
      (.tail (.nonfinal rfl rfl) (.tail (.tagged _ _ _) (.refl _ _)))
  exact ⟨_, _, projected, step, swapped, release, swapped.release rfl release, rfl, rfl⟩

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport CertiLean.EmitC.Simulation in
/-- `firstExport` of `EndToEnd.FirstExport` as a generated callee of its certified program: its
emitted placement, readiness facts and parameter origin, each computed by the kernel. -/
def firstExportCallee (runtime : Concrete.Runtime.Interface) : GeneratedCallee checked runtime where
  baseContext := resolved.context EndToEnd.FirstExport.runtime
  directContext := directContext
  declaration := internalDeclaration
  code := internalCode
  info := information
  lowered := lowered
  placement := placement runtime .stop
  outerEmpty := rfl
  joinPoints := emitJoinPoints_eq
  context_eq := rfl
  functionInfo := requireFunction_eq
  active := by decide +kernel
  value := value_eq
  functionEmission := definition_eq
  parametersReady := functionSectionCertificate.functionParametersCNamesReady declaration_mem
  boxedParametersReady := functionSectionCertificate.boxedEntryParametersReady declaration_mem
  labelsUnique := functionSectionCertificate.codeGeneratedLabelsUnique declaration_mem value_eq
  cNamesReady := functionSectionCertificate.codeCNamesReady declaration_mem value_eq
  joinResolutionReady := functionSectionCertificate.codeJoinResolutionReady declaration_mem value_eq
  jumpTypesReady := functionSectionCertificate.codeJumpTypesReady declaration_mem value_eq
  selfCallsReady := selfCallsReady
  partialApplicationsReady := ⟨programPartialApplicationsReady _⟩
  objectRepresentationsReady :=
    functionSectionCertificate.codeObjectRepresentationsReady declaration_mem value_eq
  scalarBoxingReady := functionSectionCertificate.codeScalarBoxingReady declaration_mem value_eq
  returnTypesReady := functionSectionCertificate.codeReturnTypesReady declaration_mem value_eq
  partialApplicationLocalsReady :=
    PartialApplicationLocalReadiness.Environment.empty ⟨partialApplicationsReady⟩
  globals := { functionArity := fun _ => none, constructorTags := fun _ => [] }
  globalsCovered := { function := fun _ _ found => by simp at found }
  ready := codeReady _
  origins := .cons parameterOrigin .nil
  parameters_eq := lowered_parameters
  namesNodup := by
    rw [lowered_parameters, lowered_variables]
    simp [sourceIdentifier_eq_iff]
  parametersByValue := by
    rw [lowered_parameters]
    intro parameter member
    simp only [List.mem_singleton] at member
    subst member
    exact .pointer _ _
  loweringIdentifiers := by
    show parameterLowering.2.SourceIdentifiersAgree LP64ClightContext.context
    intro name binding found
    rw [parameterLowering_locals] at found
    simp only [ToClight.findLocal?] at found
    split at found
    · next sameName =>
        cases found
        rw [← sameName]
        rfl
    · cases found
  localNamesInjective :=
    localNamesInjective_forDeclaration
      (by decide +kernel)
  parametersNodup := by decide +kernel
  parameterTypes := by
    intro param member
    have members : internalDeclaration.params.toList = [parameter 1 (.num `p 1) obj] := rfl
    rw [members, List.mem_singleton] at member
    subst member
    exact directContext_localType

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport CertiLean.EmitC.Simulation in
/--
The body `let fst := p.0; inc fst; dec p; return fst` of `firstExport` is a counted run on the
owned locals `[p]` with no borrowed local, from `headroom + 1` to `headroom`, under the concrete
reference effects of every primitive set and every base runtime, at the projection identifiers
of the generated-main inline header (`LocalsRunReady.projection`, `.inc`, `.perm`, `.dec`,
`.return`): every premise is discharged on its certified program, the release header by
`DropExport.releaseHeader`.
-/
theorem firstExport_localsRunReady (base : Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) (headroom : Nat) :
    LocalsRunReady programCertificate checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection
      primitives.withConcreteReferenceEffects directContext internalDeclaration.type headroom
      [] [] false (headroom + 1) [uniqFVarId 1] [] internalCode := by
  obtain ⟨ids, release, inlineIds⟩ := DropExport.releaseHeader
  obtain ⟨header⟩ := ownershipHeader
  exact
    .projection rfl emittedProgram rfl rfl rfl (.inl (List.mem_singleton_self _))
      (fun other member => by
        rw [List.mem_singleton] at member
        subst member
        decide)
      (.inc (count := 1) (RefCountRuntimeLayer.includes_extend base) header (by decide)
        (.inr (List.mem_cons_self ..))
        (.perm (List.Perm.swap (uniqFVarId 1) (uniqFVarId 2) [])
          (.dec (CertiLean.Runtime.withConcreteReferenceEffects_refines primitives) release
            inlineIds.symm (RefCountRuntimeLayer.includes_extend base) (objectLayout_eq release)
            (.return (uniqFVarId 2)
              ⟨tobj, Surface.CType.leanObjectPointer, by kernel_rfl, by kernel_rfl,
                by kernel_rfl⟩
              (Nat.le_refl headroom) nofun))))

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport CertiLean.EmitC.Simulation in
/--
The call of `firstExport` on the pair `.heap 1` of the heap image of `(some m, n)`, under the
concrete reference effects of every primitive set and every base runtime, is a
`CountedClightCallReturn` from `headroom + 1` to `headroom` to the first field of the pair
(`LocalsRunReady.countedClightCallReturn` on `firstExport_localsRunReady`): a call whose body
projects, increments and releases its owned parameter, with all premises at once and the entry
fact supplied by the heap image (`pair_roots`, `pair_once`).
-/
theorem firstExport_countedClightCallReturn (base : Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) (m n : UInt32) (headroom : Nat) :
    ∃ bodyState,
      CountedClightCallReturn checked (RefCountRuntimeLayer.extend base)
        Program.GeneratedMainInlineHeader.identifiers.projection lowered.function
        (GeneratedValueType · internalDeclaration.type) (headroom + 1) headroom
        [.heap 1] (argumentImage (some m) n).1.source
        (Source.Model.leave (argumentImage (some m) n).1.source bodyState)
        (objectImage (some m)).2.source := by
  obtain ⟨bodyState, execution⟩ := exists_sourceExecution primitives (some m) n
  exact
    ⟨bodyState,
      LocalsRunReady.countedClightCallReturn (firstExportCallee (RefCountRuntimeLayer.extend base))
        (primitives := primitives.withConcreteReferenceEffects)
        (firstExport_localsRunReady base primitives headroom) checked_input rfl
        (HeapImage.argumentsReady (argumentImage_wellFormed (some m) n).1 rfl rfl (pair_roots m n)
          (pair_once m n))
        (show [(uniqFVarId 1).name].Nodup by simp) (.cons (.heap 1 obj obj_emission) .nil) rfl
        execution (globalsAbsent_sound (program := checked)
          (function := lowered.function) (by decide +kernel))⟩

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport in
/-- The release facts of `FirstExport`: the release header of `DropExport.header` at the
projection identifiers of the generated-main inline header, and the object layout of `checked`. -/
theorem firstExport_release :
    ReleaseFacts checked Program.GeneratedMainInlineHeader.identifiers.projection
      DropExport.header := by
  obtain ⟨ids, release, inlineIds⟩ := DropExport.releaseHeader
  exact .inl ⟨ids, release, inlineIds.symm, objectLayout_eq release⟩

open CertiLean.EndToEnd in
/-- The release facts of the external decrement header hold at `lp64InlineClosureHeader`, the
header of the inline-closure LP64 configuration, for every program and projection identifiers
(`ReleaseFacts.of_inlineBuild`): there the run check takes a nonpersistent `dec` to the `decCall`
node. -/
theorem lp64InlineClosure_releaseFacts (program : CheckedProgram)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    ReleaseFacts program projectionIds lp64InlineClosureHeader :=
  ReleaseFacts.of_inlineBuild lp64InlineClosureHeader_eq

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport in
/-- The profile of the run check of `firstExport`, on the reference-count layer over `base` and
the concrete reference effects of `primitives`: projections, increments and decrements. -/
noncomputable def firstExportProfile (base : Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) :
    BodyProfile checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection DropExport.header
      primitives.withConcreteReferenceEffects where
  projectionHeader := some ⟨rfl⟩
  emittedProgram := some ⟨emittedProgram⟩
  composites := some ⟨rfl⟩
  decrement := some ⟨CertiLean.Runtime.withConcreteReferenceEffects_refines primitives⟩
  counts := some ⟨⟨RefCountRuntimeLayer.includes_extend base, ownershipHeader⟩⟩

open CertiLean.EndToEnd in
/-- The body of `firstExport` passes the run check from headroom 1 to 0 with its parameter `p`
owned: `let fst := p.0` borrows `fst`, `inc fst` makes it owned, `dec p` releases `p`, and
`return fst` ends at headroom 0. The kernel evaluates the check. -/
theorem firstExport_checkRun :
    (firstExportProfile Interface.empty Source.Model.prims).checkRun (some ⟨firstExport_release⟩)
        none (firstExportCallee (RefCountRuntimeLayer.extend Interface.empty)) [] [] [] false
        0
        (.value (.rc (.rc .leaf))) 1
        ((firstExportCallee
            (RefCountRuntimeLayer.extend Interface.empty)).declaration.params.toList.map
          Param.fvarId) []
        (firstExportCallee (RefCountRuntimeLayer.extend Interface.empty)).code = true := by
  kernel_rfl

open CertiLean.EndToEnd in
/-- The same body with `p` borrowed instead of owned fails the check: `dec p` releases only an
owned local. -/
theorem firstExport_checkRun_borrowed :
    (firstExportProfile Interface.empty Source.Model.prims).checkRun (some ⟨firstExport_release⟩)
        none (firstExportCallee (RefCountRuntimeLayer.extend Interface.empty)) [] [] [] false
        0
        (.value (.rc (.rc .leaf))) 1 []
        ((firstExportCallee
            (RefCountRuntimeLayer.extend Interface.empty)).declaration.params.toList.map
          Param.fvarId)
        (firstExportCallee (RefCountRuntimeLayer.extend Interface.empty)).code = false := by
  kernel_rfl

/-- Without the header certificate of the external decrement declarations the run check rejects
every `lean_dec` (`dec x 1 true false none`, the decrement that tests for a scalar first), at
every profile, release facts, callee, strictness, headroom and locals: `lean_dec` has only the
external `decCall` node. -/
theorem checkRun_checkedDec {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
    {primitives : CertiLean.Runtime.Primitives}
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (release : Option (PLift (ReleaseFacts program projectionIds runtimeHeader)))
    (callee : GeneratedCallee program runtime) (strict : Bool) (finalHeadroom headroom : Nat)
    (owned borrowed : List FVarId) (next : BodyWitness) (objectId : FVarId)
    (rest : Code .impure) :
    profile.checkRun release none callee [] [] [] strict finalHeadroom (.rc next) headroom owned
      borrowed (.dec objectId 1 true false none rest) = false := by
  cases taken : OwnedLocals.take objectId owned <;> simp [BodyProfile.checkRun, taken]

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport in
/-- The premise of `ArgumentsCountedRefines` holds on a real argument state: the pair `.heap 1`
of the heap image of `(some m, n)`, of count 1, whose cell is its only field, is
`ArgumentsReady` (`HeapImage.argumentsReady`). -/
theorem firstExport_argumentsReady (m n : UInt32) :
    CertiLean.Runtime.ArgumentsReady [.heap 1] (argumentImage (some m) n).1.source :=
  HeapImage.argumentsReady (argumentImage_wellFormed (some m) n).1 rfl rfl (pair_roots m n)
    (pair_once m n)

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport in
/-- The claim of the run check on `firstExport`: from the run check `firstExport_checkRun`, its
function refines its body from headroom 1 to 0 from every caller whose arguments are
`ArgumentsReady` (`BodyProfile.checkRun_argumentsCountedRefines`). -/
theorem firstExport_argumentsCountedRefines :
    ArgumentsCountedRefines checked (RefCountRuntimeLayer.extend Interface.empty)
      Program.GeneratedMainInlineHeader.identifiers.projection
      Source.Model.prims.withConcreteReferenceEffects lowered.function internalDeclaration
      internalCode 1 0 :=
  BodyProfile.checkRun_argumentsCountedRefines (certified := programCertificate)
    firstExport_checkRun checked_input rfl (show [(uniqFVarId 1).name].Nodup by simp)
    (by decide +kernel)

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport CertiLean.EmitC.Simulation in
/-- The call of `firstExport` on the pair `.heap 1` of the heap image of `(some m, n)` is a
`CountedClightCallReturn` from headroom 1 to 0: the claim `firstExport_argumentsCountedRefines`
at the entry fact `firstExport_argumentsReady`, with no hand-made run proof. -/
theorem firstExport_checkedCall (m n : UInt32) :
    ∃ bodyState,
      CountedClightCallReturn checked (RefCountRuntimeLayer.extend Interface.empty)
        Program.GeneratedMainInlineHeader.identifiers.projection lowered.function
        (GeneratedValueType · internalDeclaration.type) 1 0
        [.heap 1] (argumentImage (some m) n).1.source
        (Source.Model.leave (argumentImage (some m) n).1.source bodyState)
        (objectImage (some m)).2.source := by
  obtain ⟨bodyState, execution⟩ := exists_sourceExecution Source.Model.prims (some m) n
  exact
    ⟨bodyState,
      firstExport_argumentsCountedRefines _ _ _ _ _ (firstExport_argumentsReady m n)
        (.cons (.heap 1 obj obj_emission) .nil) rfl execution⟩

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport in
/-- The profile of the run check of `firstExport` against the header `lp64InlineClosureHeader`,
where the increment and decrement functions are external: projections, increments, and
decrements through the external `lean_dec_ref`. -/
noncomputable def firstExportExternalProfile (base : Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) :
    BodyProfile checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection lp64InlineClosureHeader
      primitives.withConcreteReferenceEffects where
  projectionHeader := some ⟨rfl⟩
  emittedProgram := some ⟨emittedProgram⟩
  composites := some ⟨rfl⟩
  decrement := some ⟨CertiLean.Runtime.withConcreteReferenceEffects_refines primitives⟩
  counts :=
    some ⟨⟨RefCountRuntimeLayer.includes_extend base, CertiLean.EndToEnd.KeepOpt.ownershipHeader⟩⟩

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport in
/-- The body of `firstExport` passes the run check against `lp64InlineClosureHeader` with the
release facts `lp64InlineClosure_releaseFacts`: there `dec p` is the external `decCall` node, the
call of `lean_dec_ref` whose final case is the cold cascade. The kernel evaluates the check. -/
theorem firstExport_checkRun_external :
    (firstExportExternalProfile Interface.empty Source.Model.prims).checkRun
        (some ⟨lp64InlineClosure_releaseFacts _ _⟩) none
        (firstExportCallee (RefCountRuntimeLayer.extend Interface.empty)) [] [] [] false
        0
        (.value (.rc (.rc .leaf))) 1
        ((firstExportCallee
            (RefCountRuntimeLayer.extend Interface.empty)).declaration.params.toList.map
          Param.fvarId) []
        (firstExportCallee (RefCountRuntimeLayer.extend Interface.empty)).code = true := by
  kernel_rfl

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport in
/-- Without release facts and without the header certificate of the external decrement
declarations the same check rejects the body: `dec p` needs one of them. -/
theorem firstExport_checkRun_external_none :
    (firstExportExternalProfile Interface.empty Source.Model.prims).checkRun none none
        (firstExportCallee (RefCountRuntimeLayer.extend Interface.empty)) [] [] [] false
        0
        (.value (.rc (.rc .leaf))) 1
        ((firstExportCallee
            (RefCountRuntimeLayer.extend Interface.empty)).declaration.params.toList.map
          Param.fvarId) []
        (firstExportCallee (RefCountRuntimeLayer.extend Interface.empty)).code = false := by
  kernel_rfl

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport in
/-- With the header certificate of the external decrement declarations of
`lp64InlineClosureHeader` (`inlineDecrementHeader`) and no release facts the same check passes
the body: `dec p` is the external `decCall` node, which takes `lean_dec` and `lean_dec_ref`. The
kernel evaluates the check. -/
theorem firstExport_checkRun_decHeader :
    (firstExportExternalProfile Interface.empty Source.Model.prims).checkRun none
        (some ⟨inlineDecrementHeader lp64InlineClosureHeader_eq⟩)
        (firstExportCallee (RefCountRuntimeLayer.extend Interface.empty)) [] [] [] false
        0
        (.value (.rc (.rc .leaf))) 1
        ((firstExportCallee
            (RefCountRuntimeLayer.extend Interface.empty)).declaration.params.toList.map
          Param.fvarId) []
        (firstExportCallee (RefCountRuntimeLayer.extend Interface.empty)).code = true := by
  kernel_rfl

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport in
/-- A counted run of `dec p 1 c false none; return fst` (`lean_dec` at `check = true`,
`lean_dec_ref` at `check = false`) in a program certified at `lp64InlineClosureHeader`, whose
decrement declarations are external (`inlineDecrementHeader`), at the floor `2` of every local:
the decrement is the external call `decCall` of a shared object, on the reference-count layer over
`base` and the concrete reference effects of `primitives`. The return is the one of `firstExport`
in its emitter context. -/
theorem keepOpt_decCall (base : Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) (headroom : Nat) (check : Bool) :
    CountedRunReady KeepOpt.programCertificate checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection
      primitives.withConcreteReferenceEffects directContext internalDeclaration.type headroom
      headroom (fun _ => 2) (.dec (uniqFVarId 1) 1 check false none (.return (uniqFVarId 2))) := by
  obtain ⟨header⟩ := inlineDecrementHeader KeepOpt.header_eq
  exact
    .decCall (CertiLean.Runtime.withConcreteReferenceEffects_refines primitives) header
      (RefCountRuntimeLayer.includes_extend base) (by decide)
      (.return (uniqFVarId 2)
        (functionSectionCertificate.codeReturnTypesReady declaration_mem
          value_eq).letDecl_next.increment_next.decrement_next.returned
        (Nat.le_refl _))

open CertiLean.EndToEnd CertiLean.EndToEnd.FirstExport in
/-- At the floor `1` the same decrement has no counted run: the object of `p` may be at its final
count, and every decrement node of `CountedRunReady` asks `1 < floor p`. -/
theorem keepOpt_dec_floorOne (base : Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) (headroom : Nat) (check : Bool) :
    ¬ CountedRunReady KeepOpt.programCertificate checked (RefCountRuntimeLayer.extend base)
      Program.GeneratedMainInlineHeader.identifiers.projection
      primitives.withConcreteReferenceEffects directContext internalDeclaration.type headroom
      headroom (fun _ => 1) (.dec (uniqFVarId 1) 1 check false none (.return (uniqFVarId 2))) := by
  intro ready
  cases ready <;> rename_i shared _ <;> exact absurd shared (by decide)

end CertiLeanTest.Heap.CountedCascade

#print axioms CertiLeanTest.Heap.CountedCascade.releaseReturnBody_cascade
#print axioms CertiLeanTest.Heap.CountedCascade.parentChild_readyCell
#print axioms CertiLeanTest.Heap.CountedCascade.pair_releaseReady
#print axioms CertiLeanTest.Heap.CountedCascade.pair_release
#print axioms CertiLeanTest.Heap.CountedCascade.dropExport_cascade
#print axioms CertiLeanTest.Heap.CountedCascade.releaseReturnBody_route
#print axioms CertiLeanTest.Heap.CountedCascade.projectReleaseBody_route
#print axioms CertiLeanTest.Heap.CountedCascade.constructReturn_route
#print axioms CertiLeanTest.Heap.CountedCascade.literalReleaseReturn_route
#print axioms CertiLeanTest.Heap.CountedCascade.byteIfRelease_route
#print axioms CertiLeanTest.Heap.CountedCascade.tone_localsRunReady
#print axioms CertiLeanTest.Heap.CountedCascade.tone_countedClightCallReturn
#print axioms CertiLeanTest.Heap.CountedCascade.firstExport_localsRunReady
#print axioms CertiLeanTest.Heap.CountedCascade.firstExport_countedClightCallReturn
#print axioms CertiLeanTest.Heap.CountedCascade.pair_ownedLocalsReady
#print axioms CertiLeanTest.Heap.CountedCascade.pair_bindParams
#print axioms CertiLeanTest.Heap.CountedCascade.pair_allocateConstructor
#print axioms CertiLeanTest.Heap.CountedCascade.pair_writeScalar
#print axioms CertiLeanTest.Heap.CountedCascade.pair_increment
#print axioms CertiLeanTest.Heap.CountedCascade.pairShared_release
#print axioms CertiLeanTest.Heap.CountedCascade.pair_ownedRun
#print axioms CertiLeanTest.Heap.CountedCascade.firstExport_checkRun
#print axioms CertiLeanTest.Heap.CountedCascade.firstExport_checkRun_borrowed
#print axioms CertiLeanTest.Heap.CountedCascade.checkRun_checkedDec
#print axioms CertiLeanTest.Heap.CountedCascade.firstExport_argumentsReady
#print axioms CertiLeanTest.Heap.CountedCascade.firstExport_argumentsCountedRefines
#print axioms CertiLeanTest.Heap.CountedCascade.firstExport_checkedCall
#print axioms CertiLeanTest.Heap.CountedCascade.lp64InlineClosure_releaseFacts
#print axioms CertiLeanTest.Heap.CountedCascade.firstExport_checkRun_external
#print axioms CertiLeanTest.Heap.CountedCascade.firstExport_checkRun_external_none
#print axioms CertiLeanTest.Heap.CountedCascade.firstExport_checkRun_decHeader
#print axioms CertiLeanTest.Heap.CountedCascade.keepOpt_decCall
#print axioms CertiLeanTest.Heap.CountedCascade.keepOpt_dec_floorOne

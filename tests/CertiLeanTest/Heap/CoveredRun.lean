/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.EndToEnd.FirstExport.Certificate
import CertiLean.Simulation.Concrete.Heap.CoveredRun
import CertiLeanTest.Heap.CoveredLocals

/-!
# Tests for counted runs on owned locals covered by their counts

Instances of the premises of `OwnedLocalsCovered.call_frame`,
`CoveredRunReady.countedReturnRecursive` and `CoveredRunReady.returns` (`Heap/CoveredRun.lean`):

* `keepCall_contract`: a call relation whose runs keep the state and return `box(0)` keeps
  `CallContract` at every signature and object positions, from every count room.
* `noCalls_runs`: with no counted callees, the calls are `CoveredCallRuns`, the `runs` premise of
  `CoveredRunReady.countedReturnRecursive`.
* `pairState_fact`: the covered fact `CoveredFact [] [x]` holds at the two-constructor heap
  `pairState` of `CertiLeanTest.Heap.CoveredLocals`, where the final `dec x` frees both objects.
* `releaseBody_ready` and `releaseBody_route`: `dec x; return y` (`releaseBody`) is
  `CoveredRunReady` on the owned locals `[x, y]` (`CoveredRunReady.decCall`, `.return`), so it is
  a counted run from every state at `CoveredFact [] [x, y]`, at every count of `x`, the final one
  included, from every room below the largest count.
* `releaseBody_ready_keepCall`: the same body at the call relation `keepCall`
  (`CoveredRunReady.withCall`).
* `releaseBody_not_ready`, outside: on no owned locals, `dec x; return y` is not
  `CoveredRunReady`: the `dec` of a local that is not owned stays rejected.
* `releaseBody_borrowed_not_ready`, outside: on the owned locals `[x]`, `dec x; return y` is not
  `CoveredRunReady`: the return of a local that is not owned (a projection) stays rejected.
* `pairState_entry_fact`: a callee with the owned parameter `x`, called on the outer object of
  `pairState`, starts at `CoveredFact [] [x]` (`CoveredFact.bindParams`).
* `pairState_fits` and `pairState_decrement_fits`: every count of `pairState` has room for an
  increment by 1, and the final `dec x`, which frees both objects, keeps that room
  (`CountsFit.decrement`, `CountsFit.release`).
* `pairTagged_fact`, `pairTagged_boxed`, `releaseBody_run` and `releaseBody_returns`: at
  `pairState` with `y` bound to `box(0)`, the covered fact for `[x, y]` holds, no owned local holds
  an unboxed scalar, `dec x; return y` runs, freeing both objects, and
  `CoveredRunReady.returns` gives `Entry` for the result `box(0)` with the heap scope and the room,
  at the call relation `keepCall` and the concrete reference effects: one joint instance of every
  premise of `CoveredRunReady.returns`.
* `emptyModule_covered` and `emptyModule_coveredCallRuns`: the module `[]` with no signatures,
  at the certificate of `CertiLean.EndToEnd.FirstExport`, is a `CoveredModule` over every
  runtime interface and primitives, so its closed calls are `CoveredCallRuns`
  (`CoveredModule.coveredCallRuns`). This is an instance of the premises only: with no
  signatures, no call of the module is counted.
-/

open Lean Lean.Compiler.LCNF
open CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

namespace CertiLeanTest.Heap.CoveredRun

/-- A call relation whose runs keep the state and return the scalar `box(0)`. -/
def keepCall : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
    CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop :=
  fun _ _ state state' result => state' = state ∧ result = .tagged 0

/-- `keepCall` keeps the ownership contract at every signature and every object positions: it
keeps the reads and the heap, the counts that cover the owned arguments and the frame cover the
frame alone, and its result `box(0)` is no unboxed scalar. -/
theorem keepCall_contract (signature : Name → Option (List Bool × Nat))
    (objects : Name → List Bool × Bool) :
    CertiLean.Runtime.CallContract signature objects keepCall := by
  intro callee flags cost arguments state state' result frame headroom _ run entry scope fits _ _ _
  obtain ⟨rfl, rfl⟩ := run
  refine ⟨fun _ => rfl, ⟨Source.Ownership.Invariant.Rel.refl _, entry.below,
    fun address object references lookup count => ?_, fun address member => ?_⟩, scope.1,
    scope.2, fits.mono (Nat.le_add_right headroom cost), fun _ _ equal => nomatch equal⟩
  · have cover := entry.covers address object references lookup count
    simp only [CertiLean.Runtime.ownedAddressCount_cons,
      CertiLean.Runtime.ownedAddressCount_append,
      CertiLean.Runtime.Value.ownedAddressCount_tagged] at cover ⊢
    omega
  · rcases List.mem_cons.mp member with same | member
    · cases same
    · exact entry.live address (List.mem_append_right _ member)

/-- With no counted callees, the calls are `CoveredCallRuns`: both fields are about callees of
`signatures`. -/
theorem noCalls_runs
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} :
    CoveredCallRuns program runtime projectionIds primitives
      (fun _ => none : Name → Option (CountedSignature certified program runtime)) where
  run signature_eq := by cases signature_eq
  contract _ _ _ _ _ _ _ _ _ flags_eq := by simp [signatureFlagsCosts] at flags_eq

/-- The covered fact for the owned local `x` holds at `pairState`. -/
theorem pairState_fact :
    CoveredFact [] [⟨`x⟩] CertiLeanTest.Heap.CoveredLocals.pairState :=
  ⟨CertiLeanTest.Heap.CoveredLocals.pairState_covered,
    CertiLeanTest.Heap.CoveredLocals.pairState_children,
    CertiLeanTest.Heap.CoveredLocals.pairState_cascade⟩

/-- `dec x; return y`, the nonpersistent `lean_dec` of `x`. -/
def releaseBody (objectId resultId : FVarId) : Code .impure :=
  .dec objectId 1 false false none (.return resultId)

/-- `releaseBody x y` is `CoveredRunReady` on the owned locals `[x, y]`, for any counted
callees. -/
theorem releaseBody_ready
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CoveredRunReady certified program runtime projectionIds primitives directContext returnType
      caller signatures frame headroom headroom [objectId, resultId]
      (releaseBody objectId resultId) :=
  .decCall (kept := [resultId]) includes decrementRefinement header (List.Perm.refl _)
    (.return resultId ready (Nat.le_refl headroom) (List.mem_singleton_self _))

/--
`releaseBody x y` (`dec x; return y`) is a counted run at the covered fact
`CoveredFact [] [x, y]` from `headroom` to `headroom` (`CoveredRunReady.countedReturnRecursive`):
the `dec` runs at every count of `x`, the final one with its release cascade included.
-/
theorem releaseBody_route
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {returnType : Expr} {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId)
    (bounded : 1 + headroom < 2 ^ 31) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom headroom (CoveredFact [] [objectId, resultId])
      (releaseBody objectId resultId) :=
  CoveredRunReady.countedReturnRecursive checkedProgramInput directTarget functionNames
    compatibility noCalls_runs
    (releaseBody_ready (signatures := fun _ => none) includes decrementRefinement header ready)
    bounded

/-- `releaseBody x y` is `CoveredRunReady` at the call relation `keepCall` too. -/
theorem releaseBody_ready_keepCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    {objectId resultId : FVarId} {headroom : Nat}
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType resultId) :
    CoveredRunReady certified program runtime projectionIds { primitives with call := keepCall }
      directContext returnType caller signatures frame headroom headroom [objectId, resultId]
      (releaseBody objectId resultId) :=
  (releaseBody_ready (caller := caller) (signatures := signatures) (frame := frame) includes
    decrementRefinement header ready).withCall keepCall

/-- Outside: on no owned locals, `releaseBody x y` is not `CoveredRunReady`; the only constructor
of a nonpersistent `dec` needs `x` among the owned locals. -/
theorem releaseBody_not_ready
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {objectId resultId : FVarId} :
    ¬ CoveredRunReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom headroom []
      (releaseBody objectId resultId) := by
  intro ready
  generalize owned_eq : ([] : List FVarId) = owned at ready
  generalize code_eq : releaseBody objectId resultId = code at ready
  cases ready with
  | decCall _ _ _ reorder _ =>
      subst owned_eq
      have length := reorder.length_eq
      simp at length
  | _ => simp [releaseBody] at code_eq

/-- Outside: on the owned locals `[x]`, `releaseBody x y` is not `CoveredRunReady`:
after the `dec` no local is owned, and `return y` needs `y` among the owned locals. A local bound
by a projection is borrowed, so its return stays rejected. -/
theorem releaseBody_borrowed_not_ready
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {objectId resultId : FVarId} :
    ¬ CoveredRunReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom headroom [objectId]
      (releaseBody objectId resultId) := by
  intro ready
  generalize owned_eq : [objectId] = owned at ready
  generalize code_eq : releaseBody objectId resultId = code at ready
  cases ready with
  | @decCall _ _ kept _ _ _ _ _ _ reorder nextReady =>
      subst owned_eq
      simp only [releaseBody] at code_eq
      cases code_eq
      have empty : kept = [] := by
        have length := reorder.length_eq
        simp only [List.length_cons, List.length_nil] at length
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst empty
      generalize kept_eq : ([] : List FVarId) = kept at nextReady
      generalize next_eq : (Code.return resultId : Code .impure) = next at nextReady
      cases nextReady with
      | «return» _ _ _ owned_mem =>
          subst kept_eq
          cases owned_mem
      | _ => cases next_eq
  | _ => simp [releaseBody] at code_eq

/-- The owned parameter `x`. -/
def ownedParam : Param .impure where
  fvarId := ⟨`x⟩
  binderName := `x
  type := default
  borrow := false

/-- A callee with the owned parameter `x`, called from `pairState` on its outer object, starts at
the covered fact for `x`: `CoveredFact.bindParams` from the `Entry` of `pairState`. -/
theorem pairState_entry_fact {primitives : CertiLean.Runtime.Primitives} :
    CoveredFact [] [⟨`x⟩]
      ((Source.Model.enter CertiLeanTest.Heap.CoveredLocals.pairState).write ⟨`x⟩
        (.heap 0)) :=
  CoveredFact.bindParams (primitives := primitives) (params := [ownedParam])
    (arguments := [.heap 0]) (by simp) rfl
    CertiLeanTest.Heap.CoveredLocals.pairState_covered
    ⟨CertiLeanTest.Heap.CoveredLocals.pairState_children,
      CertiLeanTest.Heap.CoveredLocals.pairState_cascade⟩

/-- Every count of `pairState` has room for an increment by 1. -/
theorem pairState_fits : CountsFit 1 CertiLeanTest.Heap.CoveredLocals.pairState := by
  intro address object lookup
  rcases CertiLeanTest.Heap.CoveredLocals.pairState_heap lookup with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · show 1 + 1 < 2 ^ 31
    decide
  · show 1 + 1 < 2 ^ 31
    decide

/-- The final `dec x` at `pairState`, which frees both objects, keeps that room
(`CountsFit.decrement`, through `CountsFit.release`). -/
theorem pairState_decrement_fits :
    CountsFit 1 ((CertiLeanTest.Heap.CoveredLocals.pairState.eraseObject 0).eraseObject 1) :=
  pairState_fits.decrement (value := .heap 0) (count := 1) (check := false)
    (.genericHeap rfl CertiLeanTest.Heap.CoveredLocals.pairState_release)

/-- `pairState` with `y` bound to `box(0)`. -/
def pairTagged : CertiLean.Runtime.State :=
  CertiLeanTest.Heap.CoveredLocals.pairState.write ⟨`y⟩ (.tagged 0)

/-- The covered fact for the owned locals `[x, y]` holds at `pairTagged`: `y` holds the scalar
`box(0)`, which owns no address, and the rest is `pairState_fact`. -/
theorem pairTagged_fact : CoveredFact [] [⟨`x⟩, ⟨`y⟩] pairTagged := by
  have entry : Source.Ownership.Invariant.Entry [.heap 0] pairTagged pairTagged :=
    CertiLeanTest.Heap.CoveredLocals.pairState_covered.write (localId := ⟨`y⟩)
      (value := .tagged 0) fun other member => by
        cases List.mem_singleton.mp member
        decide
  have values : ([⟨`x⟩, ⟨`y⟩] : List FVarId).filterMap pairTagged.read =
      [.heap 0, .tagged 0] := rfl
  refine ⟨?_, CertiLeanTest.Heap.CoveredLocals.pairState_children.write _ _,
    CertiLeanTest.Heap.CoveredLocals.pairState_cascade.write _ _⟩
  show Source.Ownership.Invariant.Entry (_ ++ []) pairTagged pairTagged
  rw [values, List.append_nil]
  refine ⟨entry.rel, entry.below, fun address object references lookup count => ?_,
    fun address member => ?_⟩
  · have cover := entry.covers address object references lookup count
    simp only [CertiLean.Runtime.ownedAddressCount_cons,
      CertiLean.Runtime.Value.ownedAddressCount_tagged] at cover ⊢
    omega
  · rcases List.mem_cons.mp member with same | member
    · exact entry.live address (same ▸ List.mem_singleton_self _)
    · rw [List.mem_singleton] at member
      cases member

/-- No owned local of `pairTagged` holds an unboxed scalar: `x` holds the address of `outer` and
`y` the scalar `box(0)`. -/
theorem pairTagged_boxed (directContext : Direct.Context) :
    ObjectLocalsBoxed directContext [⟨`x⟩, ⟨`y⟩] pairTagged := by
  intro id scalar type member read _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · have value : pairTagged.read ⟨`x⟩ = some (.heap 0) := rfl
    rw [value] at read
    cases read
  · have value : pairTagged.read ⟨`y⟩ = some (.tagged 0) := rfl
    rw [value] at read
    cases read

/-- `dec x; return y` runs from `pairTagged` at the concrete reference effects: the final `dec x`
frees `outer` and then its field `inner`, and `y` returns `box(0)`. -/
theorem releaseBody_run {primitives : CertiLean.Runtime.Primitives} :
    Exec (Runtime.model { primitives.withConcreteReferenceEffects with call := keepCall }) .empty
      pairTagged (releaseBody ⟨`x⟩ ⟨`y⟩)
      (.returned (.tagged 0) ((pairTagged.eraseObject 0).eraseObject 1)) := by
  have release : CertiLean.Runtime.SynchronousRelease [.heap 0] pairTagged []
      ((pairTagged.eraseObject 0).eraseObject 1) :=
    .tail (.final (object := CertiLeanTest.Heap.CoveredLocals.outer) rfl .singleThreaded rfl)
      (.tail (.final (object := CertiLeanTest.Heap.CoveredLocals.inner) rfl .singleThreaded rfl)
        (.refl _ _))
  have step : CertiLean.Runtime.ReferenceDecrement (.heap 0) 1 false false none pairTagged
      ((pairTagged.eraseObject 0).eraseObject 1) :=
    .genericHeap rfl release
  have decrement : (Runtime.model { primitives.withConcreteReferenceEffects with
      call := keepCall }).decrement (.heap 0) 1 false false none pairTagged
      ((pairTagged.eraseObject 0).eraseObject 1) := step
  exact .decrement rfl decrement (.return rfl)

/--
`CoveredRunReady.returns` at one joint instance of all its premises: the contract of `keepCall`
(`keepCall_contract`), `dec x; return y` at the owned locals `[x, y]` (`releaseBody_ready_keepCall`
at the concrete reference effects), the covered fact `pairTagged_fact`, no unboxed scalar in an
owned local (`pairTagged_boxed`), the room `pairState_fits` below the largest count and the run
`releaseBody_run`. The run returns `box(0)` at `Entry [box(0)]` (at its final state),
in the heap scope, with room for 1.
-/
theorem releaseBody_returns
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (includes : RefCountRuntimeLayer.Includes runtime)
    (header :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (ready : ReturnTypeReadiness.ReturnReady directContext returnType ⟨`y⟩) :
    Source.Ownership.Invariant.Entry [.tagged 0] ((pairTagged.eraseObject 0).eraseObject 1)
        ((pairTagged.eraseObject 0).eraseObject 1) ∧
      Source.Ownership.Invariant.ChildrenPresent ((pairTagged.eraseObject 0).eraseObject 1) ∧
      ((pairTagged.eraseObject 0).eraseObject 1).CascadeHeap ∧
      CountsFit 1 ((pairTagged.eraseObject 0).eraseObject 1) :=
  let ⟨entry, children, cascade, room, _⟩ := CoveredRunReady.returns (keepCall_contract _ _)
    (releaseBody_ready_keepCall (projectionIds := projectionIds)
      (primitives := primitives.withConcreteReferenceEffects) (caller := caller)
      (signatures := signatures) (frame := []) (headroom := 1) includes
      (CertiLean.Runtime.withConcreteReferenceEffects_refines primitives) header ready)
    pairTagged_fact (pairTagged_boxed directContext) (pairState_fits.write _ _) (by decide)
    releaseBody_run
  ⟨entry, children, cascade, room⟩

/-- The module `[]` with no signatures, at the certificate of `CertiLean.EndToEnd.FirstExport`,
is a `CoveredModule` over every runtime interface and primitives: every field but `input_eq` is
about a signature. -/
theorem emptyModule_covered (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) :
    CoveredModule (certified := CertiLean.EndToEnd.FirstExport.programCertificate)
      (program := CertiLean.EndToEnd.FirstExport.checked) (runtime := runtime)
      Program.GeneratedMainInlineHeader.identifiers.projection primitives [] (fun _ => none) where
  input_eq := CertiLean.EndToEnd.FirstExport.checked_input
  declaration_eq := fun _ _ signature_eq => by cases signature_eq
  primitive := fun _ _ _ _ _ _ => rfl
  distinct := fun _ _ signature_eq => by cases signature_eq
  ready := fun _ _ signature_eq => by cases signature_eq

/-- The closed calls of the module `[]` are `CoveredCallRuns` at no signatures
(`CoveredModule.coveredCallRuns` of `emptyModule_covered`). -/
theorem emptyModule_coveredCallRuns
    (runtime : CertiLean.CompCert.V318.Concrete.Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) :
    CoveredCallRuns CertiLean.EndToEnd.FirstExport.checked runtime
      Program.GeneratedMainInlineHeader.identifiers.projection
      { primitives with
        call := CertiLean.Source.closedCall (rt := CertiLean.Runtime.model primitives) []
          primitives.call CertiLean.Source.Model.enter CertiLean.Source.Model.leave }
      (certified := CertiLean.EndToEnd.FirstExport.programCertificate) (fun _ => none) :=
  (emptyModule_covered runtime primitives).coveredCallRuns

end CertiLeanTest.Heap.CoveredRun

#print axioms CertiLeanTest.Heap.CoveredRun.keepCall_contract
#print axioms CertiLeanTest.Heap.CoveredRun.noCalls_runs
#print axioms CertiLeanTest.Heap.CoveredRun.releaseBody_route
#print axioms CertiLeanTest.Heap.CoveredRun.releaseBody_ready_keepCall
#print axioms CertiLeanTest.Heap.CoveredRun.releaseBody_not_ready
#print axioms CertiLeanTest.Heap.CoveredRun.releaseBody_borrowed_not_ready
#print axioms CertiLeanTest.Heap.CoveredRun.pairState_entry_fact
#print axioms CertiLeanTest.Heap.CoveredRun.pairState_decrement_fits
#print axioms CertiLeanTest.Heap.CoveredRun.pairTagged_boxed
#print axioms CertiLeanTest.Heap.CoveredRun.releaseBody_returns
#print axioms CertiLeanTest.Heap.CoveredRun.emptyModule_coveredCallRuns

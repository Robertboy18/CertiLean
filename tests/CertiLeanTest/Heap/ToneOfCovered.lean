/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.EndToEnd.ToneOf.Execution
import CertiLean.Simulation.Concrete.Body.Covered.Check
import CertiLean.Simulation.Concrete.Heap.Covered.Run

/-!
# A covered module with a call: `tone` and its caller `toneOf`

The recorded module `EndToEnd.ToneOf` on the covered route (`Heap/CoveredRun.lean`).

* `tone_coveredRunReady`: the body of `tone`, `cases c` on its `uint8_t` parameter on the switch
  route, each alternative `let x := w; return x` of a `UInt32` literal `w`, is `CoveredRunReady`
  on its owned parameter `c` (`.scalarSwitch`, `.scalarLiteral`, `.return`), at every caller,
  signatures, frame and headroom.
* `tone_coveredModule` and `tone_coveredCallRuns`: the module `[internalToneDeclaration]` with
  the signature of `tone` at cost 0 (`coveredSignatures`) is a `CoveredModule`, so its closed
  calls are `CoveredCallRuns` (`CoveredModule.coveredCallRuns`).
* `toneOf_coveredRunReady`: the body of `toneOf`, `let _x.6 := tone c; return _x.6`, is
  `CoveredRunReady` on its owned parameter `c`: the `call` constructor at the signature of `tone`,
  which consumes `c` (the remaining owned locals by `consumeOwned`, evaluated by the kernel), then
  the return of the owned result.
* `toneOf_countedReturnRecursive` and `toneOf_returns`: the two halves of the covered route for
  the body of `toneOf` over the closed calls of the module, with the calls of `tone` discharged by
  `tone_coveredCallRuns`: a counted simulation at the covered fact (target), and every run from
  the covered fact returns at `Entry` for the result and the frame, in the heap scope, with the
  room (source).
* `tone_checked`: the body of `tone` passes the check `checkCoveredBody`
  (`Body/CoveredCheck.lean`), at the call check that accepts no call,
  on the owned locals `[c]` in the direct context of `tone`, evaluated by the kernel: the switch
  on the `UInt8` parameter `c` and, in each alternative, the literal `let` and the return.

The parameters and results are scalars, so no body of this module makes an `inc` or a `dec`.
-/

namespace CertiLeanTest.Heap.ToneOfCovered

open Lean Lean.Compiler.LCNF
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.EndToEnd.ToneOf

noncomputable section

/-- The signature of `tone`: its generated callee at cost 0 and floor 0. -/
def toneSignature (runtime : Concrete.Runtime.Interface) :
    CountedSignature programCertificate checked runtime where
  callee := toneCallee runtime
  baseContext_eq := rfl
  cost := 0
  floor := fun _ => 0

/-- The signatures of the covered module: `tone`, and no other name. -/
def coveredSignatures (runtime : Concrete.Runtime.Interface) (name : Name) :
    Option (CountedSignature programCertificate checked runtime) :=
  if name = internalToneDeclaration.name then some (toneSignature runtime) else none

/-- `coveredSignatures` at `tone`. -/
theorem coveredSignatures_tone (runtime : Concrete.Runtime.Interface) :
    coveredSignatures runtime internalToneDeclaration.name = some (toneSignature runtime) :=
  ite_eq_left rfl

/-- Each alternative `let x := w; return x` of `tone`, on a `UInt32` literal `w`, is
`CoveredRunReady` on the owned locals `[c]` of the parameter `c`, for every primitive set whose
literal steps are concrete literal steps (`CoveredRunReady.scalarLiteral`, `.return`). -/
theorem tone_alternatives_coveredRunReady
    (runtime : Concrete.Runtime.Interface)
    {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives CertiLean.RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers) (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature programCertificate checked runtime))
    (frame : List CertiLean.Runtime.Value) {headroom finalHeadroom : Nat}
    (le : finalHeadroom ≤ headroom) :
    ∀ alternative ∈ internalAlternatives,
      CoveredRunReady programCertificate checked runtime projectionIds primitives toneContext
        internalToneDeclaration.type caller signatures frame finalHeadroom headroom
        [internalToneParameter.fvarId] alternative.getCode := by
  intro alternative member
  simp only [internalAlternatives, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;>
    exact .scalarLiteral (functionDeclaration := internalToneDeclaration) rfl
      literalRefinement rfl (.uint32 _)
      (fun other member => by
        rw [List.mem_singleton] at member
        subst member
        decide)
      (scalarLocal_sound (by kernel_rfl))
      (.return _ ⟨ImpureType.uint32, .uint32, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩ le
        (List.Mem.head _))

/-- The body of `tone` is `CoveredRunReady` on its owned parameter `c`: the switch on `c`
(`CoveredRunReady.scalarSwitch`) whose alternatives are `tone_alternatives_coveredRunReady`. -/
theorem tone_coveredRunReady
    (runtime : Concrete.Runtime.Interface)
    {primitives : CertiLean.Runtime.Primitives}
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives CertiLean.RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers) (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature programCertificate checked runtime))
    (frame : List CertiLean.Runtime.Value) {headroom finalHeadroom : Nat}
    (le : finalHeadroom ≤ headroom) :
    CoveredRunReady programCertificate checked runtime projectionIds primitives toneContext
      internalToneDeclaration.type caller signatures frame finalHeadroom headroom
      [internalToneParameter.fvarId] toneCode :=
  .scalarSwitch (alternatives := internalAlternatives) (by decide +kernel)
    toneContext_localType (by kernel_rfl)
    (fun alternative member => by
      simp only [internalAlternatives, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> kernel_rfl)
    (tone_alternatives_coveredRunReady runtime literalRefinement projectionIds caller signatures
      frame le)

/-- **The module `[internalToneDeclaration]` with the signature of `tone` is a covered module.**
For every runtime interface and projection identifiers, over the primitives of the module (the
concrete literal steps, with the partial applications at the arities of the module), the body of
`tone` is covered at its owned parameter for every caller frame and room
(`tone_coveredRunReady`). -/
theorem tone_coveredModule (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CoveredModule (certified := programCertificate) (program := checked) (runtime := runtime)
      projectionIds
      (CertiLean.Source.Model.prims.withPartialApply
        (CertiLean.GlobalInfo.ofDecls [internalToneDeclaration]))
      [internalToneDeclaration] (coveredSignatures runtime) where
  input_eq := checked_input
  declaration_eq := by
    intro name signature signature_eq declaration member _
    unfold coveredSignatures at signature_eq
    split at signature_eq
    · cases signature_eq
      rw [List.mem_singleton] at member
      exact member
    · cases signature_eq
  primitive := by
    intro name _ _ _ _ primitive
    have unmapped :=
      CertiLean.Source.Model.Prim.eq_none
        (lookup := fun name => if name = internalToneDeclaration.name then some () else none)
        (by decide +kernel) primitive
    unfold coveredSignatures
    split
    · rename_i named
      simp [named] at unmapped
    · rfl
  distinct := by
    intro name signature signature_eq
    unfold coveredSignatures at signature_eq
    split at signature_eq
    · cases signature_eq
      show ([internalToneParameter].map (·.fvarId.name)).Nodup
      simp
    · cases signature_eq
  ready := by
    intro name signature signature_eq frame headroom
    unfold coveredSignatures at signature_eq
    split at signature_eq
    · cases signature_eq
      exact tone_coveredRunReady runtime (fun _ _ _ _ literal => literal) projectionIds _ _ frame
        (Nat.le_add_right _ _)
    · cases signature_eq

/-- **The closed calls of `tone` are covered call runs.** For every runtime interface and
projection identifiers, the closed calls of `[internalToneDeclaration]` (`Primitives.closeCalls`)
are `CoveredCallRuns` of `coveredSignatures` (`CoveredModule.coveredCallRuns` of
`tone_coveredModule`). -/
theorem tone_coveredCallRuns (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) :
    CoveredCallRuns checked runtime projectionIds
      (CertiLean.Source.Model.prims.closeCalls [internalToneDeclaration])
      (coveredSignatures runtime) :=
  (tone_coveredModule runtime projectionIds).coveredCallRuns

/-- The call `let` of `toneOf` at the functions of the covered signatures: `toneCall` with its
function looked up in `CountedSignature.functions (coveredSignatures runtime)`. -/
def coveredToneCall (runtime : Concrete.Runtime.Interface) :
    CallLet checked toneOfContext toneOfLowered.function
      (CountedSignature.functions (coveredSignatures runtime)) internalCallLet :=
  { toneCall with
    functionLookup := by
      show Option.map _ (coveredSignatures runtime internalToneDeclaration.name) = _
      rw [coveredSignatures_tone]
      rfl }

/-- The body of `toneOf`, `let _x.6 := tone c; return _x.6`, is `CoveredRunReady` on its owned
parameter `c` at the covered signatures, for every primitive set, caller frame and headroom: the
call of `tone` consumes `c` (`CoveredRunReady.call` at `toneSignature`), and the result `_x.6` is
the owned local of the return. -/
theorem toneOf_coveredRunReady
    (runtime : Concrete.Runtime.Interface)
    {primitives : CertiLean.Runtime.Primitives}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (frame : List CertiLean.Runtime.Value) {headroom finalHeadroom : Nat}
    (le : finalHeadroom ≤ headroom) :
    CoveredRunReady programCertificate checked runtime projectionIds primitives toneOfContext
      internalToneOfDeclaration.type toneOfLowered.function (coveredSignatures runtime) frame
      finalHeadroom (headroom + 0) [internalToneOfParameter.fvarId]
      (.let internalCallLet (.return internalCallLet.fvarId)) :=
  .call (coveredToneCall runtime) (consumed := [internalToneOfParameter.fvarId]) (kept := [])
    (signature := toneSignature runtime) (ids := [internalToneOfParameter.fvarId])
    (isTailCall_let_fap toneCall.value_eq (by kernel_rfl))
    (coveredSignatures_tone runtime)
    rfl (toneCall_parameterTypes _ (List.mem_singleton_self _) rfl) (fun _ typed => typed) rfl
    (fun _ member => member) (CertiLean.Runtime.consumeOwned_perm (by kernel_rfl))
    (fun _ member => nomatch member) (fun _ => scalarLocal_sound (by kernel_rfl))
    (.return internalCallLet.fvarId
      ⟨ImpureType.uint32, .uint32, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩ le
      (List.Mem.head _))

/-- The emitted function of `toneOf`, with the emission and placement data from which its
separation from runtime helper names is derived. -/
def toneOfFunctionNames (runtime : Concrete.Runtime.Interface)
    (continuation : ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime) (clightContext := LP64ClightContext.context)
      toneOfContext toneOfLowered.function where
  code := code
  lowered := toneOfLowered
  continuation := continuation
  placement := placement runtime continuation
  function_eq := rfl
  baseContext := resolved.context CertiLean.EndToEnd.ToneOf.runtime
  declaration := internalToneOfDeclaration
  info := toneOfInformation
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := requireFunction_eq
  active := by decide +kernel
  value_eq := value_eq
  emission := toneOfDefinition_eq

/-- **The target half for `toneOf` over the closed calls of the module.** For every runtime
interface, projection identifiers, continuations, locals, root world, reserved blocks, root
memory, caller frame and `finalHeadroom ≤ headroom` with `headroom` below the largest count, the
body of `toneOf` has a counted simulation from `headroom` to `finalHeadroom` at the covered fact
for its owned parameter `c` and the frame (`CoveredRunReady.countedReturnRecursive` of
`toneOf_coveredRunReady`), over the closed calls of `[internalToneDeclaration]`, whose calls of
`tone` are covered call runs (`tone_coveredCallRuns`). -/
theorem toneOf_countedReturnRecursive (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : CertiLean.JoinEnv}
    {sourceResult :
      CertiLean.ExecResult
        (CertiLean.Runtime.model
          (CertiLean.Source.Model.prims.closeCalls [internalToneDeclaration]))}
    (frame : List CertiLean.Runtime.Value) {headroom finalHeadroom : Nat}
    (le : finalHeadroom ≤ headroom) (bounded : 1 + (headroom + 0) < 2 ^ 31) :
    CountedReturnRecursive checked runtime
      (CertiLean.Source.Model.prims.closeCalls [internalToneDeclaration]) projectionIds
      toneOfContext toneOfLowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory internalToneOfDeclaration.type sourceJoins sourceResult
      (headroom + 0) finalHeadroom (CoveredFact frame [internalToneOfParameter.fvarId]) code :=
  CoveredRunReady.countedReturnRecursive checked_input rfl
    (toneOfFunctionNames runtime functionContinuation)
    (programNatLiteralTargetCompatibilityAtDeclaration programCertificate rfl rfl)
    (tone_coveredCallRuns runtime projectionIds)
    (toneOf_coveredRunReady runtime projectionIds frame le) bounded

/-- **The source half for `toneOf` over the closed calls of the module.** Every run of the body
of `toneOf` over the closed calls of `[internalToneDeclaration]`, from a state at the covered fact
for its owned parameter `c` and a frame, with room for `headroom` below the largest count, returns
at `Entry` for the result and the frame, in the heap scope, with room for every
`finalHeadroom ≤ headroom` (`CoveredRunReady.returns` of `toneOf_coveredRunReady`, with the call
contract of `tone_coveredCallRuns`; `c` has the type `UInt8`, so it holds no unboxed scalar at an
object type). -/
theorem toneOf_returns (runtime : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {frame : List CertiLean.Runtime.Value} {headroom finalHeadroom : Nat}
    (le : finalHeadroom ≤ headroom) {joins : CertiLean.JoinEnv}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (fact : CoveredFact frame [internalToneOfParameter.fvarId] state)
    (fits : CountsFit (headroom + 0) state) (bounded : 1 + (headroom + 0) < 2 ^ 31)
    (execution :
      CertiLean.Exec
        (CertiLean.Runtime.model
          (CertiLean.Source.Model.prims.closeCalls [internalToneDeclaration]))
        joins state code (.returned result finalState)) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.CascadeHeap ∧ CountsFit finalHeadroom finalState :=
  let ⟨entry, children, cascade, room, _⟩ :=
    CoveredRunReady.returns (tone_coveredCallRuns runtime projectionIds).contract
      (toneOf_coveredRunReady runtime projectionIds frame le) fact
      (fun _ _ type member _ lookup => by
        obtain rfl := List.mem_singleton.mp member
        exact scalarLocal_sound (by kernel_rfl) type lookup)
      fits bounded execution
  ⟨entry, children, cascade, room⟩

/-- The body of `tone` passes `checkCoveredBody` on its owned parameter `[c]` in the direct context
of `tone` within the budget 0 (evaluated by the kernel): `c` has the type `UInt8` there, the
alternatives take the `switch` route and emit no join points, and each binds a `UInt32` literal
and returns it. -/
theorem tone_checked :
    checkCoveredBody toneContext (fun _ _ => none) 3 0 [internalToneParameter.fvarId] toneCode =
      true := by
  kernel_rfl

end

#print axioms tone_coveredCallRuns
#print axioms toneOf_coveredRunReady
#print axioms toneOf_countedReturnRecursive
#print axioms toneOf_returns
#print axioms tone_checked

end CertiLeanTest.Heap.ToneOfCovered

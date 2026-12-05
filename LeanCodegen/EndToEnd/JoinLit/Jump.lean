/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.HeaderHelpers
import LeanCodegen.EndToEnd.JoinLit.Placement
import LeanCodegen.Simulation.Concrete.Cases.If
import LeanCodegen.Simulation.Concrete.Jump.Recursive

/-!
# The jumps of `joinLit`

`joinLit`'s body declares one join point `_jp.3`, and both alternatives of the
`cases` that follows jump to it. Under lexical entries anchored at
`lexicalRoot`, the parameters and body of `joinLit`, every join selected at a
jump is `_jp.3`, captured with the history of the two parameters, so
`jumpSetup` is the structural setup of every jump: `jumpEnvironment` is
`joinLit`'s instance of `JumpStructuralEnvironment`.

`programEnvironment` is `joinLit`'s instance of the complete-program
environment, and `lp64BoxHeader` the LP64 `lean_box` header certificate, that
`JumpStructuralEnvironment.toJumpEdgeLaw` and
`JumpStructuralEnvironment.jumpRecursive` read: `jumpEdgeLaw`
is the recursive jump edge law of `joinLit`'s generated function, and
`jumpRecursive` the `jmp` step of its located recursion.
-/

namespace LeanCodegen.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

noncomputable section

/-! ## The lexical root -/

/-- The parameters and body of `joinLit` after internalization. -/
def lexicalRoot : LexicalRoot where
  parameters := internalParameters.toList
  body := code

/--
The continuation of the join declaration that heads `code`: a `cases` on `b`
that jumps with `x` or with the literal `3`.
-/
abbrev continuation : Code .impure :=
  .cases (.mk ``UInt8 uint8 (uniqFVarId 1) #[
    .ctorAlt (constructor ``Bool.false 0) (.jmp (uniqFVarId 7) #[.fvar (uniqFVarId 2)]),
    .ctorAlt (constructor ``Bool.true 1)
      (.let (literalLet 8 (.num `_x 8) 3)
        (.jmp (uniqFVarId 7) #[.fvar (uniqFVarId 8)]))])

/-- The body of `lexicalRoot` is the join declaration `joinTarget` before
`continuation`. -/
theorem lexicalRoot_body :
    lexicalRoot.body = .jp joinTarget continuation :=
  rfl

/-- The continuation of `joinLit`'s join declaration declares no join. -/
theorem joinFree_continuation : CodeJoinFree continuation := by
  refine .cases ?_
  intro alt member
  rcases List.mem_cons.mp member with rfl | member
  · exact .jump
  rcases List.mem_cons.mp member with rfl | member
  · exact .letDecl .jump
  cases member

/-- The body of `joinLit`'s join point declares no join. -/
theorem joinFree_joinTarget_value : CodeJoinFree joinTarget.value := by
  refine .letDecl (.letDecl (.cases ?_))
  intro alt member
  rcases List.mem_cons.mp member with rfl | member
  · exact .returnValue
  rcases List.mem_cons.mp member with rfl | member
  · exact .letDecl .returnValue
  cases member

/-! ## The jump environment -/

/--
`joinLit`'s structural jump environment under lexical entries anchored at
`lexicalRoot`: the join selected at every anchored jump is `_jp.3`, captured
with the history `captureHistory` of the parameters, and `jumpSetup` is its
structural setup.
-/
theorem jumpEnvironment
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)) :
    JumpStructuralEnvironment program runtime projectionIds
      directContext lowered functionContinuation (some lexicalRoot) where
  setup := by
    intro initialLoweringState executionContinuation _ _ _ _ _ _ fvarId _
      declaration _ _ _ lexicalEntry selected
    obtain ⟨rfl, capture_eq⟩ :=
      LexicalSpine.declares_eq_of_singleJoin lexicalRoot_body
        joinFree_continuation joinFree_joinTarget_value lexicalEntry.spine
        selected.declared
    obtain rfl : uniqFVarId 7 = fvarId := selected.selection.declarationId
    have setup :
        ∀ capture :
            Σ scope joins,
              JoinHistory lexicalEntry.globals lexicalEntry.limits
                scope joins,
          capture =
              ⟨_, _,
                JoinHistory.empty.addParams
                  lexicalRoot.parameters⟩ →
            Nonempty
              (AllocationJumpStructuralSetup directContext lowered
                (fvarId := uniqFVarId 7) (declaration := joinTarget)
                initialLoweringState executionContinuation capture.2.2) := by
      rintro _ rfl
      exact
        ⟨jumpSetup functionContinuation initialLoweringState
          executionContinuation⟩
    exact setup _ capture_eq

/-! ## The complete-program premises of the jump law -/

/--
The emitted names of `joinLit`'s generated function: its start placement in
`lowered`, emitted from `internalDeclaration` in the context of `resolved`.
-/
def functionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      directContext lowered.function where
  code := code
  lowered := lowered
  continuation := continuation
  placement := placement continuation
  function_eq := rfl
  baseContext := resolved.context JoinLit.runtime
  declaration := internalDeclaration
  info := information
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := by kernel_rfl
  active := by decide
  value_eq := value_eq
  emission := definition_eq

/--
The complete-program environment of `joinLit`'s generated function: `checked`
is the program of `programCertificate`, the emitter context is the one of
`internalDeclaration`, and `functionNames`.
-/
def programEnvironment
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    ErasedLetProgramEnvironment programCertificate checked
      runtime internalDeclaration directContext lowered.function :=
  ⟨checked_input, rfl, functionNames runtime continuation⟩

/-! ## The jump edge law -/

/--
The recursive jump edge of `joinLit`'s generated function under lexical
entries anchored at `lexicalRoot`: `toJumpEdgeLaw` at `programEnvironment`,
`lp64BoxHeader` and `jumpEnvironment`, for every runtime interface and every
jump whose join is bound, whose arguments evaluate and whose parameters bind.
-/
theorem jumpEdgeLaw
    {runtime : Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {functionLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceState boundState : LeanCodegen.Runtime.State}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {declaration : FunDecl .impure}
    {sourceArguments : List LeanCodegen.Runtime.Value}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceTyped :
      SourceStateTyped directContext sourceState)
    (sourceJoin : sourceJoins fvarId = some declaration)
    (argumentsEvaluated :
      EvalArgs (LeanCodegen.Runtime.model primitives) sourceState
        arguments.toList sourceArguments)
    (binding :
      bindParams (LeanCodegen.Runtime.model primitives)
          declaration.params.toList sourceArguments sourceState =
        some boundState) :
    JumpEdgeLaw
      (fun returnContinuation =>
        ResultRelation checked runtime primitives projectionIds
          returnContinuation functionLocals rootAllocation)
      directContext LP64ClightContext.context
      (Laws.Clight1FunctionEntry checked runtime) lowered.function
      (AllocationRecursiveEntryRelation checked runtime primitives
        projectionIds directContext lowered functionContinuation
        functionLocals rootAllocation (some lexicalRoot))
      (sourceJoins := sourceJoins)
      (sourceState := sourceState)
      (boundState := boundState)
      (fvarId := fvarId)
      (arguments := arguments)
      (declaration := declaration)
      (sourceArguments := sourceArguments)
      (sourceResult := sourceResult) := by
  obtain ⟨header⟩ := lp64BoxHeader
  exact
    (jumpEnvironment projectionIds functionContinuation).toJumpEdgeLaw
      (programEnvironment runtime functionContinuation) header sourceTyped
      sourceJoin argumentsEvaluated binding

/--
The `jmp` step of `joinLit`'s located recursion under lexical entries anchored
at `lexicalRoot`: `JumpStructuralEnvironment.jumpRecursive` at
`programEnvironment`, `lp64BoxHeader` and `jumpEnvironment`. For a join body
that emits no nested join point, a recursive simulation of it from unanchored
located entries, under every continuation with the call continuation of
`executionContinuation`, gives one of every jump of `joinLit`'s generated
function.
-/
theorem jumpRecursive
    {runtime : Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {fvarId : FVarId}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    (bodyJoins :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          Direct.emitJoinPoints directContext declaration.value = .ok [])
    (bodyRecursive :
      ∀ {declaration : FunDecl .impure},
        sourceJoins fvarId = some declaration →
          ∀ {bodyContinuation :
              ClightSemantics.Continuation (clightModel checked runtime)},
            bodyContinuation.callContinuation =
                executionContinuation.callContinuation →
              LocatedRecursive checked runtime primitives projectionIds
                directContext lowered functionContinuation bodyContinuation
                targetLocals rootAllocation sourceJoins sourceResult
                declaration.value) :
    LocatedRecursive checked runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.jmp fvarId arguments) clightTail
      (some lexicalRoot) := by
  obtain ⟨header⟩ := lp64BoxHeader
  exact
    (jumpEnvironment projectionIds functionContinuation).jumpRecursive
      (programEnvironment runtime functionContinuation) header
      fun {_} lookup {_} continuation_eq {_ _ _ _} bodyLowering => by
        rw [bodyLowering.lowering.clightJoins_eq_nil (bodyJoins lookup)]
        exact
          LocatedRecursive.anchor (bodyRecursive lookup continuation_eq) _

end

end LeanCodegen.EndToEnd.JoinLit

/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Once.Read
public import CertiLean.Simulation.Concrete.Body.Validate
public import CertiLean.Simulation.Concrete.Jump.Steps

/-!
# Call `let`s in bodies with join points

`JoinCallStep program primitives directContext caller functions P declaration` holds of a `let`
of the full application of a function other than the current one, with variable arguments of the
parameter types of the declarations of `P` with its name, that is either an ordinary call of a
module function (`CallLet`, with the result type of those declarations) or a call of a modeled
standard extern (`ExternCallLet`, whose call steps under `primitives` are steps of the source
model and whose result type is that of the extern).

`JoinCallStep.fap`: such a `let` is a full application of a function other than the current
one. `JoinCallStep.check profile module P directContext caller` is its Boolean check, which the kernel
evaluates: the `let` calls a name other than the current function, and
`BodyModule.checkCallAt` accepts it at the first target of the call table `module` with that
name. `JoinCallStep.check_sound` proves the check sound (`BodyModule.checkCallAt_elim`).
`JoinCallStep.withWarmCells`: a call `let` stays one when the calls of names with stored values
are warm reads, if no such name is called as a standard extern.

`JoinCallStep.stepRecursive` is the `stepRecursive` premise of `JoinBodyReady.framedUnder` for
these `let`s: for every call relation `R` contained in the closed calls of `P` whose typed calls
refine (`CallsRefine P functions R`), each such `let` has the framed simulation at the primitives
`{ primitives with call := R }` under every source join environment that extends the join
environment, at every execution continuation and Clight tail, from that of its continuation
(`LocatedRecursiveWith.callLet`, `LocatedRecursiveWith.externCallLet`).

Compiler IR → C refinement, for every program, body and call relation whose calls refine.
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
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
The call `let`s of bodies with join points whose steps need the calls of the module to refine:
the full application of a function other than the current one, with variable arguments of the
parameter types of the declarations of `P` with its name, that is an ordinary call of a module
function (`ordinary`, with the result type of those declarations) or a call of a standard extern
whose steps under `primitives` are steps of the source model (`extern`, with the result type of
the extern).
-/
inductive JoinCallStep (program : CheckedProgram) (primitives : Runtime.Primitives)
    (directContext : Direct.Context) (caller : Clight.Function)
    (functions : Name → Option Clight.Function) (P : List (Decl .impure)) :
    LetDecl .impure → Prop where
  | ordinary {declaration : LetDecl .impure}
      (call : CallLet program directContext caller functions declaration)
      (notCurrent : (directContext.currentFunction == call.name) = false)
      (parameterTypes :
        CallParameterTypes.checkModule directContext P call.name call.arguments.toList = true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (resultType : CallResultType.checkModule P call.name declaration.type = true) :
      JoinCallStep program primitives directContext caller functions P declaration
  | extern {declaration : LetDecl .impure}
      (call : ExternCallLet program directContext caller functions declaration)
      (notCurrent : (directContext.currentFunction == call.name) = false)
      (parameterTypes :
        CallParameterTypes.checkModule directContext P call.name call.arguments.toList = true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (externCalls :
        ∀ arguments state finalState result,
          primitives.call call.name arguments state finalState result →
            Source.Model.Prim call.name arguments state finalState result)
      (resultType : CallResultType.checkExtern P call.name declaration.type = true) :
      JoinCallStep program primitives directContext caller functions P declaration

namespace JoinCallStep

variable {invariant : Runtime.State → Prop} {program : CheckedProgram}
  {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
  {lowered : ToClight.LoweredFunction}
  {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
  {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
  {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
  {returnType : Expr} {root : Option LexicalRoot}
  {functions : Name → Option Clight.Function} {P : List (Decl .impure)}

/--
**The step of every call `let` in a body with join points**, in the form of the
`stepRecursive` premise of `JoinBodyReady.framedUnder`: for every call relation `R` contained in
the closed calls of `P` (`closed`) whose typed calls refine (`calls`), a `let` with
`JoinCallStep` whose evaluation at `{ primitives with call := R }` keeps `invariant` has the
framed simulation under every join environment, execution continuation and Clight tail, from
that of its continuation. An ordinary call is `LocatedRecursiveWith.callLet`, an extern call
`LocatedRecursiveWith.externCallLet`; neither is a self tail call, since the callee is not the
current function (`isTailCall_let_fap`). Compiler IR → C refinement, for every program and body.
-/
theorem stepRecursive {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (calls : CallsRefine program runtime projectionIds P functions R) :
    ∀ ⦃declaration : LetDecl .impure⦄,
      JoinCallStep program primitives directContext lowered.function functions P declaration →
      LetPreserves invariant { primitives with call := R } declaration →
      ∀ ⦃env : JoinEnv⦄ ⦃next : Code .impure⦄
        ⦃executionContinuation : ClightSemantics.Continuation (clightModel program runtime)⦄
        ⦃clightTail : List Clight.Statement⦄,
        FramedLocatedRecursiveUnder invariant program runtime { primitives with call := R }
          projectionIds directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation reserved rootMemory returnType env next clightTail root →
        FramedLocatedRecursiveUnder invariant program runtime { primitives with call := R }
          projectionIds directContext lowered functionContinuation executionContinuation
          targetLocals rootAllocation reserved rootMemory returnType env (.let declaration next)
          clightTail root := by
  intro declaration step preserves env next executionContinuation clightTail nextRecursive
    _ sourceExtends sourceResult
  cases step with
  | ordinary call notCurrent parameterTypes variables resultType =>
      exact LocatedRecursiveWith.callLet calls call (isTailCall_let_fap call.value_eq notCurrent)
        (CallParameterTypes.of_checkModule parameterTypes)
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
          variables)
        (fun _ _ _ result _ => CallResultType.of_checkModule resultType result) preserves
        (nextRecursive sourceExtends sourceResult)
  | extern call notCurrent parameterTypes variables externCalls resultType =>
      exact LocatedRecursiveWith.externCallLet calls call
        (isTailCall_let_fap call.value_eq notCurrent)
        (CallParameterTypes.of_checkModule parameterTypes)
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
          variables)
        (fun _ _ _ _ called _ =>
          CallResultType.of_checkExtern resultType externCalls (closed _ _ _ _ _ called))
        preserves (nextRecursive sourceExtends sourceResult)

/-- A call `let` is a full application of a function other than the current one. -/
theorem fap {caller : Clight.Function} {declaration : LetDecl .impure}
    (step : JoinCallStep program primitives directContext caller functions P declaration) :
    ∃ name arguments, declaration.value = .fap name arguments ∧
      name ≠ directContext.currentFunction := by
  cases step with
  | ordinary call notCurrent =>
      exact ⟨_, _, call.value_eq, fun same => beq_eq_false_iff_ne.mp notCurrent same.symm⟩
  | extern call notCurrent =>
      exact ⟨_, _, call.value_eq, fun same => beq_eq_false_iff_ne.mp notCurrent same.symm⟩

/-- A call `let` at `primitives` is a call `let` at `primitives.withWarmCells cells` when the
emitter context calls no name with a stored value in `cells` as a standard extern
(`notExtern`): an ordinary call does not depend on the primitives, and the callee of an extern
call has no stored value, so its calls are those of `primitives`
(`Primitives.withWarmCells_call_other`). -/
theorem withWarmCells {caller : Clight.Function} {declaration : LetDecl .impure}
    {cells : Name → Option CertiLean.Runtime.Value}
    (notExtern :
      ∀ name, (cells name).isSome = true → ∀ info cName,
        Direct.requireFunction directContext name = .ok info →
          info.callMode ≠ .standardExtern cName)
    (step : JoinCallStep program primitives directContext caller functions P declaration) :
    JoinCallStep program (primitives.withWarmCells cells) directContext caller functions P
      declaration := by
  cases step with
  | ordinary call notCurrent parameterTypes variables resultType =>
      exact .ordinary call notCurrent parameterTypes variables resultType
  | extern call notCurrent parameterTypes variables externCalls resultType =>
      have unstored : cells call.name = none := by
        cases stored : cells call.name with
        | none => rfl
        | some _ =>
            exact absurd call.callMode
              (notExtern _ (by rw [stored]; rfl) _ _ call.infoRequired)
      refine .extern call notCurrent parameterTypes variables (fun arguments state finalState
        result called => externCalls arguments state finalState result ?_) resultType
      rwa [CertiLean.Runtime.Primitives.withWarmCells_call_other unstored] at called

end JoinCallStep

section ByteComparisons

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {runtimeHeader : Program.HeaderBoundary}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}

/-- The check of a call `let` in the function `caller` under the emitter context `directContext`:
the value is the full application of a name other than the current function, and
`BodyModule.checkCallAt` accepts the `let` at the first target of `module` with that name. The
names are compared by their UTF-8 bytes (`Utf8.Name.bytesEq`). -/
def JoinCallStep.check
    (profile : BodyProfile program runtime projectionIds runtimeHeader primitives)
    (module : BodyModule program functions) (P : List (Decl .impure))
    (directContext : Direct.Context) (caller : Clight.Function) (declaration : LetDecl .impure) :
    Bool :=
  match declaration.value with
  | .fap name _ =>
      !Utf8.Name.bytesEq directContext.currentFunction name &&
        match module.targets.findIdx? fun target => Utf8.Name.bytesEq target.name name with
        | some index =>
            module.checkCallAt profile P directContext caller index declaration
              (.return declaration.fvarId)
        | none => false
  | _ => false

/-- `JoinCallStep.check` is sound: a `let` that it accepts is a `JoinCallStep` at the primitives
of the profile and the function map of the call table. -/
theorem JoinCallStep.check_sound
    {profile : BodyProfile program runtime projectionIds runtimeHeader primitives}
    {module : BodyModule program functions} {P : List (Decl .impure)}
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    (checked : JoinCallStep.check profile module P directContext caller declaration = true) :
    JoinCallStep program primitives directContext caller functions P declaration := by
  unfold JoinCallStep.check at checked
  split at checked
  · rename_i name arguments valueShape
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at checked
    obtain ⟨different, found⟩ := checked
    have notCurrent :
        ∀ {callName : Name} {callArguments : Array (Arg .impure)},
          declaration.value = .fap callName callArguments →
            (directContext.currentFunction == callName) = false := by
      intro callName callArguments callShape
      obtain ⟨rfl, -⟩ := LetValue.fap.inj (callShape.symm.trans valueShape)
      exact beq_eq_false_iff_ne.mpr fun same =>
        Bool.false_ne_true (different.symm.trans (Utf8.Name.bytesEq_iff.mpr same))
    split at found
    · exact BodyModule.checkCallAt_elim found
        (fun call parameterTypes variables resultType =>
          .ordinary call (notCurrent call.value_eq) parameterTypes variables resultType)
        (fun call parameterTypes variables externCalls resultType =>
          .extern call (notCurrent call.value_eq) parameterTypes variables externCalls
            resultType)
    · cases found
  · cases checked

end ByteComparisons

end CertiLean.CompCert.V318.Concrete.Runtime
